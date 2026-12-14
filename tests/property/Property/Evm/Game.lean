import Property.Evm.Call
import Hedgehog

/-!
# What a key has signed: a model, and commands on it

A verifier takes a signature, and nothing else: it keeps no state.

What a set of keys has signed is a state, though, and it says which bytes a verifier must take.

A one-time key signs at any counter whose digits sum to the target, so a key holder can sign the same value in the
same place more than once, and each of those one-time signatures fits any signature that passes through the place.

The model here is that state: the signatures made, and for each place the one-time signatures made there.

Its answer for any bytes is that they are a signature made, with each one-time signature any of its place.

The commands sign, sign a layer again at another counter, put a signature together from the parts of two, and flip a
bit; after each, the specification, `sphincs.py` and the EVM verifier are all asked, and must answer as the model.

The commands are types with a `Command` instance each, and `scenarioFrom` runs them: once, in the order of the
script, or in random sequences when the environment has `MADHOUSE=1`, the madhouse mode of lean-hedgehog.
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-- A signature that a key made. -/
structure Base where
  key : Key
  pk : List UInt8
  m : List UInt8
  sig : List UInt8
  deriving Inhabited

/-- A place of a one-time key, named by the key and the first one-time signature made there. -/
abbrev Place := List UInt8 × Nat × List UInt8

/-- The model: what the keys have signed. -/
structure World where
  /-- The signatures that the commands generated so far will have made: a command is generated before any runs. -/
  count : Nat := 0
  /-- The signatures a layer of which those commands will have signed again. -/
  planned : List Nat := []
  made : Array Base := #[]
  /-- The one-time signatures made at a place after the first. -/
  again : List (Place × List (List UInt8)) := []
  /-- The signatures that a layer signed again gave, whole. -/
  returned : List (List UInt8) := []
  deriving Inhabited

/-- What the commands are given. -/
structure Context where
  oracle : Oracle
  selector : List UInt8

/-- The one-time signature of a layer. -/
def wotsPart (sig : List UInt8) (layer : Nat) : List UInt8 := (sig.drop (layerStart layer)).take wotsBytes

def withWotsPart (sig : List UInt8) (layer : Nat) (part : List UInt8) : List UInt8 :=
  sig.take (layerStart layer) ++ part ++ sig.drop (layerStart layer + wotsBytes)

/-- The one-time signatures made at the place of `first`, itself among them. -/
def World.madeAt (world : World) (pk : List UInt8) (layer : Nat) (first : List UInt8) : List (List UInt8) :=
  first :: (world.again.lookup (pk, layer, first)).getD []

/-- The model's answer: the bytes are a signature made, each one-time signature any that was made in its place. -/
def World.accepts (world : World) (pk m sig : List UInt8) : Bool :=
  world.made.any fun base =>
    base.pk == pk && base.m == m && sig.length == base.sig.length &&
      ((List.range 3).all fun layer =>
        (world.madeAt pk layer (wotsPart base.sig layer)).contains (wotsPart sig layer)) &&
      (List.range 3).foldl (fun bytes layer => withWotsPart bytes layer (wotsPart base.sig layer)) sig == base.sig

/-- Ask the three verifiers, and hold each to the model. -/
def judge (ctx : Context) (world : World) (pk m sig : List UInt8) : TestT IO Bool := do
  let expected := world.accepts pk m sig
  run (verify pk m sig) === expected
  let python ← ctx.oracle.ask ["verify", hex pk, hex m, hex sig]
  (python.splitOn "\t").head? === some (toString expected)
  let result ← callVerifier ctx.oracle (encode ctx.selector ⟨pk, m, sig⟩ .canonical)
  result.status === "ok"
  result.output === word (if expected then 1 else 0)
  pure expected

/-- The key that signs before the first command: it keeps one top leaf, so its signatures share their top place. -/
def firstKey : Key := ⟨0, 0, some 0⟩

/-- That key, most often, or another with one top leaf or two. -/
def genSmallKey : Gen Key :=
  Gen.frequency [
    (2, pure firstKey),
    (1, do
      let seed ← Gen.integral (.constant 0 1)
      let b ← Gen.nat (.constant 0 1)
      let offset ← Gen.element [0, 1, 2 ^ (topHeight - 1) - 1, 2 ^ (topHeight - b) - 1]
      pure ⟨seed, b, some offset⟩)]

/-! ### The commands -/

/-- A key signs a message. -/
structure SignCmd where
  key : Key
  m : List UInt8

instance : Command SignCmd World Context IO where
  label c := s!"sign {hex c.m} with the key {c.key.name}"
  build _ := SignCmd.mk <$> genSmallKey <*> genMessage
  next _ _ world := { world with count := world.count + 1 }
  apply ctx c world := do
    let (pk, sig) ← askTriple ctx.oracle ["sign", c.key.name, hex c.m]
    let world := { world with made := world.made.push ⟨c.key, pk, c.m, sig⟩ }
    (← judge ctx world pk c.m sig) === true
    pure world

/-- A layer, the top one most often: it is the place that the signatures of a key share. -/
def genLayer : Gen Nat := Gen.element [0, 1, 2, 2]

/-- The key of a signature signs one of its layers again, at another counter. -/
structure AgainCmd where
  i : Nat
  layer : Nat
  skip : Nat

instance : Command AgainCmd World Context IO where
  label c := s!"sign layer {c.layer} of signature {c.i} again, at counter {c.skip + 2} of those that fit"
  build _ := AgainCmd.mk 0 <$> genLayer <*> Gen.nat (.constant 0 1)
  buildIn _ world := AgainCmd.mk <$> Gen.nat (.constant 0 (world.count - 1)) <*> genLayer <*> Gen.nat (.constant 0 1)
  next _ c world := { world with planned := c.i :: world.planned }
  check _ c world := c.i < world.made.size
  apply ctx c world := do
    let base := world.made[c.i]!
    let other ← ctx.oracle.askBytes ["resign", base.key.name, hex base.m, hex base.sig, toString c.layer,
      toString T, toString c.skip, "0"]
    let place : Place := (base.pk, c.layer, wotsPart base.sig c.layer)
    let part := wotsPart other c.layer
    let had := (world.again.lookup place).getD []
    let world := { world with returned := other :: world.returned }
    let world := if had.contains part then world
      else { world with again := (place, part :: had) :: world.again.filter (·.1 != place) }
    ensure (other != base.sig) "the layer signed again is the same bytes"
    (← judge ctx world base.pk base.m other) === true
    pure world

/-- What a signature takes from another. -/
inductive Piece where
  | key
  | message
  | randomizer
  | fors
  | oneTime (layer : Nat)
  | siblings (layer : Nat)
  /-- Everything from a layer up. -/
  | above (layer : Nat)
  deriving Repr

def genPiece : Gen Piece := do
  let layer ← Gen.nat (.constant 0 2)
  Gen.frequency [(1, pure .key), (1, pure .message), (1, pure .randomizer), (1, pure .fors),
    (4, pure (.oneTime layer)), (2, pure (.siblings layer)), (2, pure (.above layer))]

/-- Which of the one-time signatures of a place: the one made last, most often. -/
def genPicks : Gen (List Nat) := Gen.list (.singleton 3) (Gen.element [0, 0, 0, 1, 2])

/-- A signature put together: signature `i`, with pieces of signature `j`, and at each layer the one-time
signature number `picks[layer]`, from the last, of those made at its place. -/
structure AssembleCmd where
  i : Nat
  j : Nat
  pieces : List Piece
  picks : List Nat

instance : Command AssembleCmd World Context IO where
  label c := s!"signature {c.i} with {repr c.pieces} of signature {c.j}, and the one-time signatures {c.picks}"
  build _ := AssembleCmd.mk 0 0 <$> Gen.list (.constant 0 2) genPiece <*> genPicks
  buildIn _ world := do
    -- A signature with a layer signed again, as often as any.
    let any := Gen.nat (.constant 0 (world.count - 1))
    let i ← Gen.choice (any :: world.planned.map pure)
    -- Another signature, when there are two.
    let step ← Gen.nat (.constant 1 (max 1 (world.count - 1)))
    AssembleCmd.mk i ((i + step) % world.count) <$> Gen.list (.constant 0 2) genPiece <*> genPicks
  check _ c world := c.i < world.made.size && c.j < world.made.size
  apply ctx c world := do
    let base := world.made[c.i]!
    let other := world.made[c.j]!
    let between (bytes from_ : List UInt8) (start stop : Nat) : List UInt8 :=
      bytes.take start ++ (from_.drop start).take (stop - start) ++ bytes.drop stop
    let (pk, m, sig) := c.pieces.foldl (fun (pk, m, sig) piece =>
      match piece with
      | .key => (other.pk, m, sig)
      | .message => (pk, other.m, sig)
      | .randomizer => (pk, m, between sig other.sig 0 N)
      | .fors => (pk, m, between sig other.sig N forsEnd)
      | .oneTime layer => (pk, m, between sig other.sig (layerStart layer) (layerStart layer + wotsBytes))
      | .siblings layer => (pk, m, between sig other.sig (layerStart layer + wotsBytes) (layerStart (layer + 1)))
      | .above layer => (pk, m, between sig other.sig (layerStart layer) SIG)) (base.pk, base.m, base.sig)
    -- At each layer, one of the one-time signatures made at the place of the one that is there.
    -- The last ones are at the front, and the first one is at the end.
    let sig := (c.picks.zipIdx).foldl (fun sig (pick, layer) =>
      let first := wotsPart sig layer
      let made := (world.again.lookup (pk, layer, first)).getD [] ++ [first]
      withWotsPart sig layer (made.getD pick first)) sig
    let accepted ← judge ctx world pk m sig
    cover 10 "a signature put together is taken" accepted
    cover 10 "a signature put together is refused" (!accepted)
    cover 3 "taken, with a one-time signature made again" (accepted && !world.made.any (·.sig == sig))
    cover 1 "taken, and no command gave these bytes"
      (accepted && !world.made.any (·.sig == sig) && !world.returned.contains sig)
    pure world

/-- A bit of a signature made is flipped. -/
structure FlipCmd where
  i : Nat
  position : Nat
  bit : Nat

instance : Command FlipCmd World Context IO where
  label c := s!"signature {c.i} with bit {c.bit} of byte {c.position} flipped: {fieldOf c.position}"
  build _ := FlipCmd.mk 0 <$> genPosition <*> Gen.nat (.constant 0 7)
  buildIn _ world :=
    FlipCmd.mk <$> Gen.nat (.constant 0 (world.count - 1)) <*> genPosition <*> Gen.nat (.constant 0 7)
  check _ c world := c.i < world.made.size
  apply ctx c world := do
    let base := world.made[c.i]!
    (← judge ctx world base.pk base.m (flipBit base.sig c.position c.bit)) === false
    pure world

/-- The script: two more signatures, layers signed again, signatures put together, a bit flipped.

A random sequence draws each of its commands from these, so a kind is as common as it is here. -/
def script : List (Context → World → Gen (CommandWrapper World IO)) :=
  [Command.gen SignCmd, Command.gen SignCmd, Command.gen AgainCmd, Command.gen AgainCmd, Command.gen AgainCmd,
   Command.gen AssembleCmd, Command.gen AssembleCmd, Command.gen AssembleCmd, Command.gen AssembleCmd,
   Command.gen FlipCmd]

/-- Before the first command a key signs two messages, so that every command has signatures to start from, and
two of them share a place. -/
def firstSignatures (ctx : Context) (world : World) : TestT IO World :=
  ([0, 1] : List UInt8).foldlM (init := world) fun world i => do
    let m := (List.range MSG_LEN).map (i + ·.toUInt8)
    let (pk, sig) ← askTriple ctx.oracle ["sign", firstKey.name, hex m]
    let world := { world with made := world.made.push ⟨firstKey, pk, m, sig⟩ }
    (← judge ctx world pk m sig) === true
    pure world

/-- What the keys have signed is what the three verifiers take, after every command. -/
def signed (mode : Mode) (ctx : Context) (sequences : Nat) : Property IO :=
  let run := scenarioFrom (pure { count := 2 }) mode ctx script (range := .constant 1 12) (setup := firstSignatures ctx)
  match mode with
  -- One run of the script is asked no share of anything.
  | .deterministic => run.withCoverFrom 2
  | .madhouse => (run.withTests sequences).withCoverFrom 100

end EvmProperty
