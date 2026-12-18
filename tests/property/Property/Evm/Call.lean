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

/-- The zero bytes after an argument of `n` bytes, to a whole word. -/
def padTo (n : Nat) : Nat := (32 - n % 32) % 32

/-- The zero bytes after a signature, to a whole word. -/
def sigPadding : Nat := padTo SIG

/-- The bytes of an argument in call data: the word of its length, its bytes and their padding. -/
def tailBytes (n : Nat) : Nat := 32 + n + padTo n

/-- The bytes of the call data of `abi.encodeCall`: the selector, three words of head, and the key, the message and
the signature, each after its length and padded. -/
def calldataBytes : Nat := 4 + 3 * 32 + tailBytes (2 * N) + tailBytes MSG_LEN + tailBytes SIG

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
  /-- The key or the message at another length: the verifier of pull request #120 takes each as `bytes`. -/
  | cutKey (count : Nat)
  | extendKey (bytes : List UInt8)
  | cutMessage (count : Nat)
  | extendMessage (bytes : List UInt8)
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
    (1, .extend <$> genBytes (.linear 1 40)),
    (1, Gen.choice [.cutKey <$> Gen.nat (.linear 1 (2 * N)), .extendKey <$> genBytes (.linear 1 40)]),
    (1, Gen.choice [.cutMessage <$> Gen.nat (.linear 1 MSG_LEN), .extendMessage <$> genBytes (.linear 1 40)])]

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
  | .cutKey count => pure (⟨pk.take (pk.length - count), m, sig⟩, false)
  | .extendKey bytes => pure (⟨pk ++ bytes, m, sig⟩, false)
  | .cutMessage count => pure (⟨pk, m.take (m.length - count), sig⟩, false)
  | .extendMessage bytes => pure (⟨pk, m ++ bytes, sig⟩, false)

/-! ### Call data -/

/-- A 32-byte word of a number. -/
def word (n : Nat) : List UInt8 := be 32 n

/-- An argument in call data: the word of its length, its bytes, and zero bytes to a whole word. -/
def tailOf (bytes : List UInt8) : List UInt8 := word bytes.length ++ bytes ++ List.replicate (padTo bytes.length) 0

/-- The offsets of three arguments whose tails follow the head in order, from the start of the head. -/
def offsetsOf (lengths : List Nat) : List Nat :=
  (List.range lengths.length).map fun i => 96 + ((lengths.take i).map tailBytes).sum

/-- The orders of three tails other than the first, second, third. -/
def orders : List (List Nat) := [[0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

/-- How the arguments are written as call data.  An argument is named by its number: 0 the key, 1 the message, 2 the
signature. -/
inductive Encoding where
  /-- The encoding of `abi.encodeCall`. -/
  | canonical
  /-- A byte of the padding of an argument is not zero. -/
  | dirty (field position : Nat) (value : UInt8)
  /-- Bytes before the tail of an argument, the offsets pointing past them: a valid encoding with other offsets. -/
  | gap (field : Nat) (junk : List UInt8)
  /-- The tails in another order, the offsets pointing at them. -/
  | reordered (order : Nat)
  /-- The offset of an argument is that of another: the two share a tail. -/
  | alias (field other : Nat)
  /-- Bytes after the padded signature. -/
  | trailing (junk : List UInt8)
  /-- Only some of the bytes of padding of the signature. -/
  | unpadded (kept : Nat)
  /-- Only some of them, the last one not zero. -/
  | unpaddedDirty (kept : Nat) (value : UInt8)
  /-- Another length word of an argument, the bytes as they are. -/
  | declared (field length : Nat)
  /-- Another offset word of an argument, the bytes as they are. -/
  | offset (field value : Nat)
  /-- The call data cut short. -/
  | truncated (length : Nat)
  | selector (bytes : List UInt8)
  deriving Repr

/-- An encoding other than the canonical one. -/
def genOdd : Gen Encoding := do
  let value ← Gen.integral (.constant 1 255)
  let field ← Gen.nat (.constant 0 2)
  let length := [2 * N, MSG_LEN, SIG].getD field 0
  Gen.frequency [
    (3, (.dirty field · value) <$> Gen.nat (.constant 0 (padTo length - 1))),
    (2, .gap field <$> Gen.choice [genBytes (.linear 1 80), (List.replicate · 0) <$> Gen.element [32, 64]]),
    (1, .reordered <$> Gen.nat (.constant 0 (orders.length - 1))),
    (1, (fun step => .alias field ((field + step) % 3)) <$> Gen.nat (.constant 1 2)),
    (3, .trailing <$> genBytes (.linear 1 80)),
    (3, .unpadded <$> Gen.nat (.constant 0 (sigPadding - 1))),
    (1, (.unpaddedDirty · value) <$> Gen.nat (.constant 1 (sigPadding - 1))),
    (2, .declared field <$> Gen.choice [Gen.nat (.constant (length - 34) (length + 46)), genNatBits 256,
      Gen.nat (.constant 0 64)]),
    (1, .offset field <$> Gen.choice [Gen.nat (.constant 0 400), genNatBits 256, genNatBits 64,
      Gen.nat (.constant (calldataBytes - 80) (calldataBytes + 8))]),
    (1, .truncated <$> Gen.choice [Gen.nat (.constant 0 400),
      Gen.nat (.constant (calldataBytes - 60) (calldataBytes - 1))]),
    (1, .selector <$> genBytes (.constant 0 4))]

def genEncoding : Gen Encoding := Gen.frequency [(2, pure .canonical), (3, genOdd)]

/-- A change and an encoding.  Most often one of the two is plain: a change shows on call data that the decoder
reads as it was written, and an encoding shows on a signature that would be accepted. -/
def genCase : Gen (Change × Encoding) :=
  Gen.frequency [
    (5, (·, Encoding.canonical) <$> genChange),
    (5, Prod.mk <$> genKept <*> genOdd),
    (2, Prod.mk <$> genChange <*> genEncoding)]

/-- The call data of `verify(bytes pk, bytes message, bytes sig)`. -/
def encode (selector : List UInt8) (t : Triple) : Encoding → List UInt8
  | .canonical => plain
  | .dirty field position value =>
    let length := lengths.getD field 0
    if position < padTo length then
      plain.modify (4 + (offsetsOf lengths).getD field 0 + 32 + length + position) (fun _ => value)
    else plain
  | .gap field junk =>
    let offsets := (offsetsOf lengths).zipIdx.map fun (offset, i) => if i ≥ field then offset + junk.length else offset
    selector ++ (offsets.map word).flatten ++
      ((tails.zipIdx.map fun (tail, i) => if i = field then junk ++ tail else tail).flatten)
  | .reordered order =>
    let order := orders.getD order [0, 1, 2]
    -- The tail of argument `i` is after those that the order puts before it.
    let offsets := (List.range 3).map fun i =>
      96 + (((order.takeWhile (· ≠ i)).map fun j => (tails.getD j []).length).sum)
    selector ++ (offsets.map word).flatten ++ (order.map fun j => tails.getD j []).flatten
  | .alias field other =>
    let offsets := offsetsOf lengths
    selector ++ ((offsets.modify field fun _ => offsets.getD other 0).map word).flatten ++ tails.flatten
  | .trailing junk => plain ++ junk
  | .unpadded kept => plain.take (plain.length - padTo t.sig.length + min kept (padTo t.sig.length))
  | .unpaddedDirty kept value =>
    let kept := min kept (padTo t.sig.length)
    let cut := plain.take (plain.length - padTo t.sig.length + kept)
    if kept = 0 then cut else cut.modify (cut.length - 1) (fun _ => value)
  | .declared field length => plain.take (4 + (offsetsOf lengths).getD field 0) ++ word length ++
      plain.drop (4 + (offsetsOf lengths).getD field 0 + 32)
  | .offset field value => plain.take (4 + 32 * field) ++ word value ++ plain.drop (4 + 32 * field + 32)
  | .truncated length => plain.take length
  | .selector bytes => bytes ++ plain.drop 4
where
  lengths : List Nat := [t.pk.length, t.m.length, t.sig.length]
  tails : List (List UInt8) := [tailOf t.pk, tailOf t.m, tailOf t.sig]
  plain : List UInt8 := selector ++ ((offsetsOf lengths).map word).flatten ++ tails.flatten

/-- An argument that the ABI decoder of Solidity reads from call data, with its offset, or none when it reverts.

The offset is from the start of the head.  The word of the length is inside the call data, and so are the bytes it
counts.  Padding is not looked at. -/
def decodeArgument (calldata : List UInt8) (field : Nat) : Option (Nat × List UInt8) :=
  let offset := toNat ((calldata.drop (4 + 32 * field)).take 32)
  if 4 + offset + 32 > calldata.length then none
  else
    let length := toNat ((calldata.drop (4 + offset)).take 32)
    if 4 + offset + 32 + length > calldata.length then none
    else some (offset, (calldata.drop (4 + offset + 32)).take length)

/-- The three arguments that the ABI decoder of Solidity reads, each with its offset, or none when it reverts: the
selector is that of `verify`, and the head of three words is inside the call data. -/
def decode (selector calldata : List UInt8) : Option (List (Nat × List UInt8)) :=
  if calldata.length < 4 + 3 * 32 ∨ calldata.take 4 ≠ selector then none
  else (List.range 3).mapM (decodeArgument calldata)

/-- What evm/README.md says the verifier does with call data. -/
inductive Verdict where
  /-- Call data that the ABI decoder of Solidity does not read: the call reverts. -/
  | malformed
  /-- An argument of another length than a key, a message or a signature: the call reverts (since pull request
  #138; it returned false before). -/
  | wrongLength
  /-- The three lengths are right and an offset is not the one of `abi.encodeCall`: the call reverts. -/
  | otherOffsets
  /-- The lengths and the offsets are right and the call data is not the size of `abi.encodeCall`'s, cut in the
  padding of the signature or followed by more: the call reverts (since pull request #128). -/
  | otherSize
  /-- The lengths, the offsets and the size are right and a byte of padding is not zero: the call reverts. -/
  | dirtyPadding
  /-- The call returns what the specification answers on these three. -/
  | verifies (pk m sig : List UInt8)

/-- The verdict of evm/README.md on call data sent without value.

A key, a message and a signature are verified in the call data of `abi.encodeCall` alone: its lengths, its
offsets, its size and its zero padding.  Every other call data reverts. -/
def verdictOf (selector calldata : List UInt8) : Verdict :=
  match decode selector calldata with
  | some [(pkAt, pk), (mAt, m), (sigAt, sig)] =>
    if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then .wrongLength
    else if [pkAt, mAt, sigAt] ≠ offsetsOf [2 * N, MSG_LEN, SIG] then .otherOffsets
    else if calldata.length ≠ calldataBytes then .otherSize
    else
      let padding (offset length : Nat) : List UInt8 := (calldata.drop (4 + offset + 32 + length)).take (padTo length)
      if (padding pkAt pk.length ++ padding mAt m.length ++ padding sigAt sig.length).all (· == 0) then
        .verifies pk m sig
      else .dirtyPadding
  | _ => .malformed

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

/-- What Foundry's measure adds to the gas of the verifier's frame: the `staticcall` of `run` in the test contract.
Each of the ten vectors of the test is logged by `forge test -vv` at 145 more than its frame uses here. -/
def callOverhead : Nat := 145

end EvmProperty
