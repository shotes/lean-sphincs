import Support
import Hedgehog

/-!
# Keys, signatures and call data

What the EVM driver verifies: a key and a message, a signature that the oracle made and a change to it, and the
call data that carries them to the verifier, in the encoding of `abi.encodeCall` or in another.
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-! ### Keys and signatures, made by the oracle -/

/-- The height of the top tree. -/
def topHeight : Nat := LAYERS.getD 2 0

/-- The bytes of a message in the word `m1`, after the 32 of `m0`. -/
def mTail : Nat := MSG_LEN - 32

/-- The zero bytes after a signature, to a whole word. -/
def sigPadding : Nat := (32 - SIG % 32) % 32

/-- The bytes of the call data of `abi.encodeCall`: the selector, five words of head, the length, the signature and its
padding. -/
def calldataBytes : Nat := 4 + 6 * 32 + SIG + sigPadding

/-- A key of the oracle (`oracle/signer.py`): its seed is 32 bytes of one value, so that few keys are made. -/
structure Key where
  seed : UInt8
  b : Nat
  /-- The kept leaves start at `offset * 2^b`; without one, the key is that of `sphincs.keygen`. -/
  offset : Option Nat
  deriving Repr, Inhabited

def Key.name (key : Key) : String :=
  let offset := match key.offset with
    | some offset => toString offset
    | none => "-"
  s!"{hex (List.replicate 32 key.seed)}:{key.b}:{offset}"

def genKey : Gen Key :=
  Gen.frequency [
    (1, do
      let seed ← Gen.integral (.constant 0 3)
      let b ← Gen.nat (.constant 4 7)
      pure ⟨seed, b, none⟩),
    (3, do
      let seed ← Gen.integral (.constant 0 3)
      let b ← Gen.nat (.constant 2 5)
      let offset ← genNatBits (topHeight - b)
      pure ⟨seed, b, some offset⟩)]

/-- A message: one of a few, so that the oracle signs it once, or any `MSG_LEN` bytes. -/
def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$> Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

/-- What is done to a signature of the key before it is verified. -/
inductive Change where
  | none
  /-- A layer signed again at another counter whose digits sum to the target: still a signature. -/
  | counter (layer skip : Nat)
  /-- A layer signed again at a digit sum next to the target. -/
  | sum (layer total : Nat)
  /-- The counter of a layer replaced by another whose digits sum to the target, the chain values kept. -/
  | counterOnly (layer skip : Nat)
  /-- Signed as the key whose root differs in one bit. -/
  | rootBit (bit : Nat)
  | flip (position bit : Nat)
  /-- Two parts of the same size exchanged. -/
  | swap (first second size : Nat)
  | flipMessage (position bit : Nat)
  | flipKey (position bit : Nat)
  | cut (count : Nat)
  | extend (bytes : List UInt8)
  deriving Repr

/-- A byte of a signature, its field drawn first: a counter is as common as a chain value. -/
def genPosition : Gen Nat := do
  let within ← Gen.nat (.constant 0 (N - 1))
  let layer ← Gen.nat (.constant 0 2)
  Gen.choice [
    pure within,
    (fun c => N + (A + 1) * N * c + within) <$> Gen.nat (.constant 0 (K - 1)),
    (fun c z => N + (A + 1) * N * c + N * (z + 1) + within) <$> Gen.nat (.constant 0 (K - 1))
      <*> Gen.nat (.constant 0 (A - 1)),
    (fun k => layerStart layer + k) <$> Gen.nat (.constant 0 3),
    (fun i => layerStart layer + 4 + N * i + within) <$> Gen.nat (.constant 0 (V - 1)),
    (fun z => layerStart layer + wotsBytes + N * z + within) <$>
      Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1))]

/-- Two parts of one kind: FORS openings, chain values of a layer, siblings of a layer, or the two lower layers. -/
def genSwap : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  Gen.choice [
    (fun a b => .swap (N + (A + 1) * N * a) (N + (A + 1) * N * b) ((A + 1) * N)) <$>
      Gen.nat (.constant 0 (K - 1)) <*> Gen.nat (.constant 0 (K - 1)),
    (fun a b => .swap (layerStart layer + 4 + N * a) (layerStart layer + 4 + N * b) N) <$>
      Gen.nat (.constant 0 (V - 1)) <*> Gen.nat (.constant 0 (V - 1)),
    (fun a b => .swap (layerStart layer + wotsBytes + N * a) (layerStart layer + wotsBytes + N * b) N) <$>
      Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1)) <*> Gen.nat (.constant 0 (LAYERS.getD layer 0 - 1)),
    pure (.swap (layerStart 0) (layerStart 1) (wotsBytes + 5 * N))]

def genChange : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  let bit ← Gen.nat (.constant 0 7)
  Gen.frequency [
    (5, pure .none),
    (2, .counter layer <$> Gen.nat (.constant 0 1)),
    (4, .sum layer <$> Gen.element [T - 1, T + 1]),
    (2, .counterOnly layer <$> Gen.nat (.constant 0 1)),
    (1, .rootBit <$> Gen.nat (.constant 0 (8 * N - 1))),
    (6, (.flip · bit) <$> genPosition),
    (2, genSwap),
    (1, (.flipMessage · bit) <$> Gen.nat (.constant 0 (MSG_LEN - 1))),
    (1, (.flipKey · bit) <$> Gen.nat (.constant 0 (2 * N - 1))),
    (1, .cut <$> Gen.nat (.linear 1 40)),
    (1, .extend <$> genBytes (.linear 1 40))]

/-- A change that leaves a signature of the key. -/
def genKept : Gen Change := do
  let layer ← Gen.nat (.constant 0 2)
  Gen.frequency [(3, pure .none), (1, .counter layer <$> Gen.nat (.constant 0 1))]

def flipBit (bytes : List UInt8) (position bit : Nat) : List UInt8 :=
  bytes.modify position (· ^^^ (1 <<< bit.toUInt8))

def swapParts (bytes : List UInt8) (first second size : Nat) : List UInt8 :=
  let (low, high) := (min first second, max first second)
  if low = high then bytes
  else
    bytes.take low ++ (bytes.drop high).take size ++ (bytes.drop (low + size)).take (high - low - size) ++
      (bytes.drop low).take size ++ bytes.drop (high + size)

/-- A public key, a message and a signature to verify. -/
structure Triple where
  pk : List UInt8
  m : List UInt8
  sig : List UInt8

def askTriple (oracle : Oracle) (words : List String) : TestT IO (List UInt8 × List UInt8) := do
  let answer ← oracle.ask words
  match (answer.splitOn "\t").map unhex? with
  | [some first, some second] => pure (first, second)
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The triple of a change, and whether it is a signature of the key on the message. -/
def materialize (oracle : Oracle) (key : Key) (m : List UInt8) (change : Change) : TestT IO (Triple × Bool) := do
  let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
  let resign (layer total skip : Nat) (counterOnly : Bool) : TestT IO (List UInt8) :=
    oracle.askBytes ["resign", key.name, hex m, hex sig, toString layer, toString total, toString skip,
      if counterOnly then "1" else "0"]
  match change with
  | .none => pure (⟨pk, m, sig⟩, true)
  | .counter layer skip => do pure (⟨pk, m, ← resign layer T skip false⟩, true)
  | .sum layer total => do pure (⟨pk, m, ← resign layer total 0 false⟩, false)
  | .counterOnly layer skip => do pure (⟨pk, m, ← resign layer T skip true⟩, false)
  | .rootBit bit => do
    let (pk, sig) ← askTriple oracle ["rootbit", key.name, hex m, toString bit]
    pure (⟨pk, m, sig⟩, false)
  | .flip position bit => pure (⟨pk, m, flipBit sig position bit⟩, false)
  | .swap first second size =>
    let swapped := swapParts sig first second size
    pure (⟨pk, m, swapped⟩, swapped == sig)
  | .flipMessage position bit => pure (⟨pk, flipBit m position bit, sig⟩, false)
  | .flipKey position bit => pure (⟨flipBit pk position bit, m, sig⟩, false)
  | .cut count => pure (⟨pk, m, sig.take (sig.length - count)⟩, false)
  | .extend bytes => pure (⟨pk, m, sig ++ bytes⟩, false)

/-! ### Call data -/

/-- A 32-byte word of a number. -/
def word (n : Nat) : List UInt8 := be 32 n

/-- Bytes at the start of a word, the rest zero. -/
def leftAligned (bytes : List UInt8) : List UInt8 := bytes ++ List.replicate (32 - bytes.length) 0

/-- How the arguments are written as call data. -/
inductive Encoding where
  /-- The encoding of `abi.encodeCall`. -/
  | canonical
  /-- A byte that must be zero is not: after `P` (field 0), after the root (1), after the end of `m` (2). -/
  | dirty (field position : Nat) (value : UInt8)
  /-- Bytes between the head and the signature, the offset pointing past them. -/
  | gap (junk : List UInt8)
  /-- Bytes after the padded signature. -/
  | trailing (junk : List UInt8)
  /-- Only some of the bytes of padding. -/
  | unpadded (kept : Nat)
  /-- A byte of the padding is not zero. -/
  | paddingByte (position : Nat) (value : UInt8)
  /-- Another length word, the bytes as they are. -/
  | declared (length : Nat)
  /-- Another offset word, the bytes as they are. -/
  | offset (value : Nat)
  /-- The call data cut short. -/
  | truncated (length : Nat)
  /-- The offset points into the head: the word `at` (2 is `m0`, 3 is `m1`) is the length, and the bytes after it
  the signature. -/
  | alias (word : Nat)
  | selector (bytes : List UInt8)
  deriving Repr

/-- An encoding other than the canonical one. -/
def genOdd : Gen Encoding := do
  let value ← Gen.integral (.constant 1 255)
  Gen.frequency [
    (3, do
      let field ← Gen.nat (.constant 0 2)
      let position ← Gen.nat (.constant (if field = 2 then mTail else N) 31)
      pure (.dirty field position value)),
    (1, .gap <$> genBytes (.linear 1 80)),
    (1, .trailing <$> genBytes (.linear 1 80)),
    (1, .unpadded <$> Gen.nat (.constant 0 (sigPadding - 1))),
    (1, (.paddingByte · value) <$> Gen.nat (.constant 0 (sigPadding - 1))),
    (1, .declared <$> Gen.choice [Gen.nat (.constant (SIG - 46) (SIG + 54)), genNatBits 256, pure SIG]),
    (1, .offset <$> Gen.choice [Gen.nat (.constant 0 400), genNatBits 256, genNatBits 64]),
    (1, .truncated <$> Gen.choice [Gen.nat (.constant 0 200),
      Gen.nat (.constant (calldataBytes - 60) (calldataBytes + 10))]),
    (1, .alias <$> Gen.nat (.constant 0 4)),
    (1, .selector <$> genBytes (.constant 0 4))]

def genEncoding : Gen Encoding := Gen.frequency [(2, pure .canonical), (3, genOdd)]

/-- A change and an encoding.  Most often one of the two is plain: a change shows on call data that the decoder
reads as it was written, and an encoding shows on a signature that would be accepted. -/
def genCase : Gen (Change × Encoding) :=
  Gen.frequency [
    (3, (·, Encoding.canonical) <$> genChange),
    (5, Prod.mk <$> genKept <*> genOdd),
    (2, Prod.mk <$> genChange <*> genEncoding)]

/-- The call data of `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig)`. -/
def encode (selector : List UInt8) (t : Triple) : Encoding → List UInt8
  | .canonical => plain
  | .dirty field position value =>
    plain.modify (4 + 32 * (if field = 2 then 3 else field) + position) (fun _ => value)
  | .gap junk => head ++ word (0xa0 + junk.length) ++ junk ++ tail
  | .trailing junk => plain ++ junk
  | .unpadded kept => head ++ word 0xa0 ++ word t.sig.length ++ t.sig ++ padding.take kept
  | .paddingByte position value =>
    head ++ word 0xa0 ++ word t.sig.length ++ t.sig ++ padding.modify position (fun _ => value)
  | .declared length => head ++ word 0xa0 ++ word length ++ t.sig ++ padding
  | .offset value => head ++ word value ++ tail
  | .truncated length => plain.take length
  | .alias at_ =>
    let words := [leftAligned (t.pk.take N), leftAligned (t.pk.drop N), t.m.take 32, leftAligned (t.m.drop 32),
      word (32 * at_)]
    selector ++ (words.modify at_ fun _ => word t.sig.length).flatten ++ tail
  | .selector bytes => bytes ++ plain.drop 4
where
  head : List UInt8 :=
    selector ++ leftAligned (t.pk.take N) ++ leftAligned (t.pk.drop N) ++ t.m.take 32 ++ leftAligned (t.m.drop 32)
  padding : List UInt8 := List.replicate ((32 - t.sig.length % 32) % 32) 0
  tail : List UInt8 := word t.sig.length ++ t.sig ++ padding
  plain : List UInt8 := head ++ word 0xa0 ++ tail

/-- The arguments that the ABI decoder of Solidity reads from call data, or none when it reverts.

The head is five words.  The fifth is the offset of the signature from the start of the head: it is at most
`2^64 - 1`, the word of the length is inside the call data, the length is at most `2^64 - 1`, and the bytes end
inside the call data.  Padding is not looked at. -/
def decode (selector calldata : List UInt8) :
    Option (List UInt8 × List UInt8 × List UInt8 × List UInt8 × List UInt8) :=
  let body := calldata.drop 4
  if calldata.length < 4 ∨ calldata.take 4 ≠ selector ∨ body.length < 160 then none
  else
    let offset := toNat ((body.drop 128).take 32)
    if offset ≥ 2 ^ 64 ∨ offset + 31 ≥ body.length then none
    else
      let length := toNat ((body.drop offset).take 32)
      if length ≥ 2 ^ 64 ∨ offset + 32 + length > body.length then none
      else
        some (body.take 32, (body.drop 32).take 32, (body.drop 64).take 32, (body.drop 96).take 32,
          (body.drop (offset + 32)).take length)

/-! ### A call of the verifier -/

structure Result where
  status : String
  output : List UInt8
  gas : Nat
  /-- The inputs of the KECCAK256 instructions, in order. -/
  inputs : List (List UInt8)

def parseInputs (text : String) : Option (List (List UInt8)) :=
  if text = "-" then some [] else (text.splitOn ",").mapM unhex?

def callVerifier (oracle : Oracle) (calldata : List UInt8) : TestT IO Result := do
  let answer ← oracle.ask ["call", hex calldata]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- The Keccak-256 inputs of a run of the specification, in order. -/
def hashInputs (calls : Calls) : TestT IO (List (List UInt8)) :=
  match (paddedInputs calls).mapM unpadKeccak with
  | some inputs => pure inputs
  | none => failWith "a call of the permutation is not part of a Keccak-256 hash"

/-- What Foundry's measure adds to the gas of the verifier's frame: the call from its test contract. -/
def callOverhead : Nat := 136

end EvmProperty
