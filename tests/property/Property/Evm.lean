import Property.Evm.Game

/-!
# The EVM verifier against the specification

`evm/asm/main.eas` is written in Geas and assembled to `evm/bytecode/leansphincs.hex` (pull request #120), and its
tests are vectors that `evm/sphincs.py` made.

Here that bytecode runs in the Python execution specs (`oracle/evm.py`), and its answer is held to `Spec.verify`,
run over Keccak-f[1600], on generated calls:

* signatures of keys that reach every top leaf, at the least counter and at others;
* signatures changed in one field, signed at a digit sum next to the target, or made for another root;
* keys, messages and signatures of other lengths, which the verifier takes as three `bytes`;
* call data in the encoding of `abi.encodeCall`, cut anywhere in the padding of the signature, or followed by more;
* call data that the ABI decodes to the same arguments from other offsets, and call data with padding that is not
  zero: evm/README.md says that the verifier reverts on both;
* calls that no signer and no encoder makes: a counter of `2^16` or more, a selector one bit away, a call with
  value, and a code in the place of a hash.

The inputs of every KECCAK256 that the verifier runs are compared with the Keccak-256 inputs of `Spec.verify`,
so a byte that the verifier hashes and the specification does not is seen even when both refuse.

`evm/gas.json` and its model are gone with `evm/gen.py`.  What the repository still states of the gas is held: the
bound of the Foundry test, 76,800, on every call, and the range that README.md gives as measured on the vectors.
The driver prints the range of the calls that returned true.

`Property/Evm/Game.lean` keeps what the keys have signed, and holds the three verifiers to it after each command.

```
(cd ../../evm && make check)      # Once: the bytecode is that of the assembly.
lake exe evm-property             # 100 cases of each.
lake exe evm-property 2000
MADHOUSE=1 lake exe evm-property  # The scenario of `Property/Evm/Game.lean` in random sequences.
```
-/

open Hedgehog Support

namespace EvmProperty

open leanSphincs leanSphincs.Spec

/-- The hashes of a verification that stops at the digit sum of a layer, and of one that reaches the root. -/
def hashesToLayer : Nat → Nat
  | 0 => 1 + K * (A + 1) + 1 + 1
  | layer + 1 => hashesToLayer layer + (V * (W - 1) - T) + 1 + LAYERS.getD layer 0 + 1

def hashesToRoot : Nat := hashesToLayer 2 + (V * (W - 1) - T) + 1 + LAYERS.getD 2 0

/-- Name where a verification of the specification stopped, from the number of its hashes. -/
def classifyStop (accepted : Bool) (hashes : Nat) : TestT IO Unit := do
  cover 15 "accepted" accepted
  cover 4 "refused at the digit sum of layer 0" (hashes = hashesToLayer 0)
  cover 2 "refused at the digit sum of layer 1" (hashes = hashesToLayer 1)
  cover 2 "refused at the digit sum of layer 2" (hashes = hashesToLayer 2)
  cover 1 "refused at the root alone" (!accepted && hashes = hashesToRoot)
  classify "refused before any hash" (hashes = 0)

/-- A call that the verifier must not answer: it reverts, and runs no hash before it does. -/
def reverts (result : Result) : TestT IO Unit := do
  result.status === "revert"
  result.output === []
  result.inputs.length === 0

/-- The gas of a call, as Foundry measures it, is within the bound of the Foundry test. -/
def withinBound (result : Result) (bound : Option Nat) : TestT IO Unit := do
  if let some bound := bound then
    ensure (result.gas + callOverhead ≤ bound)
      s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"

/-- The verifier on any signature in any encoding: what evm/README.md says of the call data, and the answer of the
specification on what it holds. -/
def answersAsSpec (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  pure do
    let (triple, signed) ← materialize oracle key m change
    -- The specification and the Python on the triple itself.
    let (lean, calls) := runLogged (verify triple.pk triple.m triple.sig)
    let leanInputs ← hashInputs calls
    annotate s!"pk {hex triple.pk}, m {hex triple.m}"
    lean === signed
    classifyStop lean leanInputs.length
    match change with
    | .flip position _ => label s!"changed: {fieldOf position}"
    | _ => pure ()
    let total := match change with
      | .sum _ total => total
      | _ => T
    cover 1 "signed at a digit sum above the target" (total > T)
    cover 1 "signed at a digit sum below the target" (total < T)
    let python ← oracle.ask ["verify", hex triple.pk, hex triple.m, hex triple.sig]
    match python.splitOn "\t" with
    | [answer, inputs] =>
      answer === toString lean
      ensure (parseInputs inputs == some leanInputs) "sphincs.py hashes other inputs than the specification"
    | _ => failWith s!"the oracle answered {python.take 200}"
    let sized := triple.pk.length = 2 * N && triple.m.length = MSG_LEN && triple.sig.length = SIG
    if sized then
      let (index, _) := run (digest (triple.sig.take N) (triple.pk.take N) (triple.pk.drop N) triple.m)
      let top := (position index 2).2
      cover 20 "the top leaf is 2^10 or more" (top ≥ 2 ^ 10)
      cover 8 s!"the top leaf is 2^{topHeight - 1} or more" (top ≥ 2 ^ (topHeight - 1))
      classify "the top leaf has a low bit set" (top % 2 = 1)
    -- The verifier on the call data.
    let calldata := encode selector triple encoding
    let result ← callVerifier oracle calldata
    -- The bound is held on any input: a call that reverts, and one refused before the root, are under it too.
    withinBound result bound
    let verdict := verdictOf selector calldata
    let plain := match encoding with
      | .canonical => true
      | _ => false
    let same := match verdict with
      | .verifies pk m sig => pk == triple.pk && m == triple.m && sig == triple.sig
      | _ => false
    cover 30 "the call holds the triple" same
    cover 8 "a signature, in another encoding that holds it" (signed && same && !plain)
    cover 3 "the decoder reverts" (match verdict with | .malformed => true | _ => false)
    cover 5 "an argument of another length" (match verdict with | .wrongLength => true | _ => false)
    cover 3 "another length, in the encoding of abi.encodeCall" (!sized && plain)
    cover 5 "the lengths of a signature at other offsets" (match verdict with | .otherOffsets => true | _ => false)
    cover 5 "a byte of padding is not zero" (match verdict with | .dirtyPadding => true | _ => false)
    for field in List.range 3 do
      cover 1 s!"a signature, with a byte of the padding of argument {field} set"
        (signed && match verdict, encoding with
          | .dirtyPadding, .dirty f _ _ => f = field
          | .dirtyPadding, .unpaddedDirty .. => field = 2
          | _, _ => false)
    cover 2 "a signature, cut in its padding" (signed && same && calldata.length < calldataBytes)
    cover 2 "a signature, with bytes after its padding" (signed && same && calldata.length > calldataBytes)
    match verdict with
    | .malformed | .otherOffsets | .dirtyPadding => reverts result
    | .wrongLength =>
      result.status === "ok"
      result.output === word 0
      result.inputs.length === 0
    | .verifies pk m sig =>
      let (lean, calls) := runLogged (verify pk m sig)
      let leanInputs ← hashInputs calls
      classify "the call holds another triple" (!same)
      cover 10 "the verifier accepts" lean
      result.status === "ok"
      result.output === word (if lean then 1 else 0)
      -- The hashes: those of the specification, in order, and no other.
      ensure (result.inputs == leanInputs)
        s!"the verifier hashes other inputs than the specification: its {result.inputs.length} against \
          {leanInputs.length}"

/-- A signature made for the key whose root differs in one bit reaches the root of the key, so nothing refuses it
but the comparison of the two roots: each of its `8 N` bits is compared. -/
def rootCompared (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 (8 * N - 1)))
  pure do
    let (triple, _) ← materialize oracle key m (.rootBit bit)
    annotate s!"pk {hex triple.pk}, m {hex triple.m}"
    cover 1 "the first byte of the root" (bit / 8 = 0)
    cover 1 "the last byte of the root" (bit / 8 = N - 1)
    let (lean, calls) := runLogged (verify triple.pk triple.m triple.sig)
    lean === false
    (← hashInputs calls).length === hashesToRoot
    let python ← oracle.ask ["verify", hex triple.pk, hex triple.m, hex triple.sig]
    (python.splitOn "\t").head? === some "false"
    let result ← callVerifier oracle (encode selector triple .canonical)
    result.status === "ok"
    result.output === word 0
    result.inputs.length === hashesToRoot

/-- A signature of the key with one bit of the counter of its top layer flipped: the digits of that layer are
others, and their sum is the target once in some thirty. -/
def lastCounterBit (oracle : Oracle) (selector : List UInt8) (key : Key) (m : List UInt8) (bit : Nat) :
    TestT IO Result := do
  let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
  let other := flipBit sig (layerStart 2 + bit / 8) (bit % 8)
  annotate s!"pk {hex pk}, m {hex m}, the counter of layer 2 is {hex ((other.drop (layerStart 2)).take 4)}"
  let (lean, calls) := runCounted (verify pk m other)
  lean === false
  annotate s!"the specification refuses it after {calls.count} calls of the permutation"
  let result ← callVerifier oracle (encode selector ⟨pk, m, other⟩ .canonical)
  result.status === "ok"
  result.output === word 0
  pure result

/-- A call refused at the counter of its top layer uses no more gas than the bound that the Foundry test holds its
vectors to.  At `1758c48` it used more than the bound of that day: finding 1 of findings/evm.md, fixed upstream by
pull request #67. -/
def refusedWithinGasBound (oracle : Oracle) (selector : List UInt8) (bound : Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 31))
  pure do
    let result ← lastCounterBit oracle selector key m bit
    ensure (result.gas + callOverhead ≤ bound)
      s!"the call uses {result.gas + callOverhead} gas, and the bound is {bound}"

/-- Such a call runs no more hashes than the 900 of a verification.  At `1758c48` it ran more: the same finding. -/
def refusedWithinHashCount (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let bit ← forAll (Gen.nat (.constant 0 31))
  pure do
    let result ← lastCounterBit oracle selector key m bit
    ensure (result.inputs.length ≤ hashesToRoot)
      s!"the call runs {result.inputs.length} hashes, and a verification is {hashesToRoot}"

/-- The vectors of the Foundry test.  With a range, the gas of those it accepts is within it, and its two ends are
met: README.md gives the range as measured. -/
def vectors (oracle : Oracle) (selector : List UInt8) (range : Option (Nat × Nat)) : Property IO := propertyM do
  pure do
    let counts ← oracle.ask ["counts"]
    let (accepted, refused) ← match (counts.splitOn "\t").map String.toNat? with
      | [some accepted, some refused] => pure (accepted, refused)
      | _ => failWith s!"the oracle answered {counts}"
    ensure (accepted ≥ 9 && refused ≥ 25) s!"the test has {accepted} and {refused} vectors"
    let mut used : List Nat := []
    for (kind, count) in [("vector", accepted), ("rejected", refused)] do
      for i in List.range count do
        let answer ← oracle.ask [kind, toString i]
        match answer.splitOn "\t" with
        | [name, pk, m, sig, _] =>
          match unhex? pk, unhex? m, unhex? sig with
          | some pk, some m, some sig =>
            annotate name
            let result ← callVerifier oracle (encode selector ⟨pk, m, sig⟩ .canonical)
            result.status === "ok"
            result.output === word (if kind = "vector" then 1 else 0)
            run (verify pk m sig) === (kind == "vector")
            if kind = "vector" then
              used := (result.gas + callOverhead) :: used
              result.inputs.length === hashesToRoot
          | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
        | _ => failWith s!"the oracle answered {answer.take 200}"
    if let some (least, most) := range then
      annotate s!"the vectors use {used.reverse} gas, and README.md says {least} to {most}"
      used.foldl min most === least
      used.foldl max least === most

/-- What the repository states of the verifier in more than one place, or beside a file that gives it: the oracle
reads both. -/
def claims (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["claims"]
    let pairs := (answer.splitOn "\t").filterMap fun pair =>
      match pair.splitOn "=" with
      | [name, value] => some (name, value)
      | _ => none
    let read (name : String) : TestT IO String :=
      match pairs.lookup name with
      | some value => pure value
      | none => failWith s!"the oracle gave no {name}: {answer}"
    annotate answer
    (← read "selector_readme") === (← read "selector")
    (← read "runtime_bytes_readme") === (← read "runtime_bytes")
    (← read "initcode_bytes_readme") === (← read "initcode_bytes")
    (← read "initcode_ends_with_runtime") === "1"
    ((← read "constructor_bytes_readme").toNat?.map (· + (← read "runtime_bytes").toNat?.getD 0)) ===
      (← read "initcode_bytes").toNat?
    (← read "codehash_library") === (← read "codehash")
    (← read "hash_calls_readme") === toString hashesToRoot
    (← read "hash_calls") === toString hashesToRoot
    (← read "calldata_scheme") === toString calldataBytes
    (← read "calldata_readme") === toString calldataBytes
    (← read "unpadded_readme") === toString (calldataBytes - sigPadding)

/-- The creation code returns the runtime, and reverts when it is sent value. -/
def creation (oracle : Oracle) : Property IO := propertyM do
  let wei ← forAll (Gen.choice [pure 1, pure (10 ^ 18), Gen.nat (.exponential 2 (2 ^ 64 - 1))])
  pure do
    (← oracle.ask ["create", "0"]) === "ok\truntime"
    (← oracle.ask ["create", toString wei]) === "revert\t-"

/-- Digits moved, the first ones first, until they sum to `target`. -/
def toSum (digits : List Nat) (target : Nat) : List Nat :=
  let sum := digits.sum
  if sum ≤ target then
    (digits.foldl (fun (out, need) d => let up := min need (15 - d); (out ++ [d + up], need - up))
      ([], target - sum)).1
  else
    (digits.foldl (fun (out, need) d => let down := min need d; (out ++ [d - down], need - down))
      ([], sum - target)).1

/-- A call that is not static and carries `value` wei. -/
def callWithValue (oracle : Oracle) (calldata : List UInt8) (value : Nat) : TestT IO Result := do
  let answer ← oracle.ask ["callvalue", hex calldata, toString value]
  match answer.splitOn "\t" with
  | [status, output, gas, inputs] =>
    match unhex? output, gas.toNat?, parseInputs inputs with
    | some output, some gas, some inputs => pure ⟨status, output, gas, inputs⟩
    | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
  | _ => failWith s!"the oracle answered {answer.take 200}"

/-- Where the padding of an argument starts in the call data of `abi.encodeCall`, and its bytes. -/
def paddingOf (field : Nat) : Nat × Nat :=
  let lengths := [2 * N, MSG_LEN, SIG]
  let length := lengths.getD field 0
  (4 + (offsetsOf lengths).getD field 0 + 32 + length, padTo length)

/-- Bytes of padding, set in more than one place.  An edit is a distance from the first byte of the padding of an
argument, and a value that is not zero. -/
inductive Dirty where
  /-- The same bytes after the key and after the message, at the same distances.  The verifier shifts the word of
  each padding and takes the `or` of the three: with an exclusive or in the place of an `or`, these cancel. -/
  | paired (edits : List (Nat × UInt8))
  | afterKey (edits : List (Nat × UInt8))
  | afterMessage (edits : List (Nat × UInt8))
  | afterSignature (edits : List (Nat × UInt8))
  /-- One byte after each of the three. -/
  | each (key message signature : Nat × UInt8)
  deriving Repr

def genDirty : Gen Dirty := do
  let value := Gen.integral (.constant 1 255)
  let after (field : Nat) := Prod.mk <$> Gen.nat (.constant 0 ((paddingOf field).2 - 1)) <*> value
  Gen.frequency [
    (3, .paired <$> Gen.list (.constant 1 4) (after 0)),
    (2, .afterKey <$> Gen.list (.constant 1 4) (after 0)),
    (2, .afterMessage <$> Gen.list (.constant 1 4) (after 1)),
    (2, .afterSignature <$> Gen.list (.constant 1 4) (after 2)),
    (2, .each <$> after 0 <*> after 1 <*> after 2)]

/-- The call data with those bytes set. -/
def setDirty (calldata : List UInt8) : Dirty → List UInt8
  | .paired edits => put 0 edits (put 1 edits calldata)
  | .afterKey edits => put 0 edits calldata
  | .afterMessage edits => put 1 edits calldata
  | .afterSignature edits => put 2 edits calldata
  | .each key message signature => put 0 [key] (put 1 [message] (put 2 [signature] calldata))
where
  put (field : Nat) (edits : List (Nat × UInt8)) (bytes : List UInt8) : List UInt8 :=
    edits.foldl (fun bytes (k, value) => bytes.modify ((paddingOf field).1 + k) fun _ => value) bytes

/-- A signature of the key, with bytes of padding set in more than one place, reverts, and no hash is run.  The
fourth property sets one such byte in one argument. -/
def dirtyBytes (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let dirty ← forAll genDirty
  pure do
    cover 8 "the same bytes after the key and after the message" (match dirty with | .paired _ => true | _ => false)
    cover 4 "bytes after the key" (match dirty with | .afterKey _ => true | _ => false)
    cover 4 "bytes after the message" (match dirty with | .afterMessage _ => true | _ => false)
    cover 4 "bytes after the signature" (match dirty with | .afterSignature _ => true | _ => false)
    cover 4 "a byte after each of the three" (match dirty with | .each .. => true | _ => false)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let result ← callVerifier oracle (setDirty (encode selector ⟨pk, m, sig⟩ .canonical) dirty)
    reverts result
    withinBound result bound

/-- The bits of padding, each set alone in a signature of the key: in each of the three arguments, the first after
the argument, the last of its word, and one drawn at random.  Each call reverts.

The verifier reads the padding of an argument in one word and shifts the bytes after it away: `shr(64, ·)` for the
24 bytes after a key or a message, `shr(160, ·)` for the 12 after a signature.  A shift one bit too long leaves out
the last bit of the padding, and a word read one byte late its first byte; only a call that sets that bit alone
shows either.  The Foundry test sets the first and the last byte of each padding to 1. -/
def oneBitAfter (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let drawn ← forAll ((List.range 3).mapM fun field => Gen.nat (.constant 0 (8 * (paddingOf field).2 - 1)))
  pure do
    -- A bit is counted from the high bit of the first byte of the padding.
    let names := ["the key", "the message", "the signature"]
    let edge (bytes bit : Nat) : Bool := bit < 8 || bit ≥ 8 * (bytes - 1)
    cover 20 "a bit drawn in the first or the last byte of its padding"
      ((List.range 3).any fun field => edge (paddingOf field).2 (drawn.getD field 0))
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let calldata := encode selector ⟨pk, m, sig⟩ .canonical
    (← callVerifier oracle calldata).output === word 1
    for field in List.range 3 do
      let (first, bytes) := paddingOf field
      for bit in [0, 7, 8 * bytes - 8, 8 * bytes - 1, drawn.getD field 0] do
        let set := calldata.modify (first + bit / 8) (· ^^^ ((128 : Nat) >>> (bit % 8)).toUInt8)
        let result ← callVerifier oracle set
        ensure (result.status == "revert" && result.inputs.isEmpty)
          s!"with bit {bit} after {names.getD field ""} set the verifier gives {result.status} \
            {hex result.output} after {result.inputs.length} hashes"
        withinBound result bound

/-- Where the search of a counter starts: at `2^16` or more, and far enough below `2^32` to find one. -/
def genHighStart : Gen Nat :=
  Gen.choice [
    pure 0xfedcba98,
    (0x01000000 + ·) <$> Gen.nat (.constant 0 0x00ff0000),
    (0x00010000 + ·) <$> Gen.nat (.constant 0 0x00fe0000),
    (0xffff0000 + ·) <$> Gen.nat (.constant 0 0xe000),
    Gen.nat (.constant 0x00010000 0xffffe000)]

/-- Whether the four bytes of a counter are distinct and not 0, as those of the vector of pull request #73. -/
def distinctBytes : List UInt8 → Bool
  | [a, b, c, d] => a != 0 && b != 0 && c != 0 && d != 0 && a != b && a != c && a != d && b != c && b != d && c != d
  | _ => false

/-- A layer of a signature signed again at the first counter from `2^16` on whose digits sum to the target: the
verifier accepts it, at the hashes of the specification.  A signer's counter is a few hundred, so no other
signature that is accepted has a high byte of a counter set. -/
def highCounter (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let layer ← forAll (Gen.nat (.constant 0 2))
  let start ← forAll genHighStart
  pure do
    let (pk, signed) ← askTriple oracle ["sign", key.name, hex m]
    let sig ← oracle.askBytes ["resignfrom", key.name, hex m, hex signed, toString layer, toString start]
    let counter := (sig.drop (layerStart layer)).take 4
    annotate s!"the counter of layer {layer} is {hex counter}"
    for l in List.range 3 do
      cover 12 s!"the counter of layer {l}" (layer = l)
    cover 20 "the top bit of the counter is set" ((counter.getD 0 0).toNat ≥ 0x80)
    cover 15 "the four bytes of the counter are distinct and not 0" (distinctBytes counter)
    ensure (toNat counter ≥ 2 ^ 16) s!"the counter {hex counter} is below 2^16"
    let (lean, calls) := runLogged (verify pk m sig)
    let leanInputs ← hashInputs calls
    lean === true
    ((← oracle.ask ["verify", hex pk, hex m, hex sig]).splitOn "\t").head? === some "true"
    let result ← callVerifier oracle (encode selector ⟨pk, m, sig⟩ .canonical)
    result.status === "ok"
    result.output === word 1
    ensure (result.inputs == leanInputs)
      s!"the verifier hashes other inputs than the specification: its {result.inputs.length} against \
        {leanInputs.length}"
    withinBound result bound

/-- A signature of the key whose tails are not where `abi.encodeCall` puts them: behind 1 to 2,079 bytes before one
of the three, or in another order, with the padding of the last tail or without.  The ABI decoder of Solidity reads
the same three arguments, and evm/README.md says the verifier reverts.  The fourth property puts at most 80 bytes
there. -/
def movedTails (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let field ← forAll (Gen.nat (.constant 0 2))
  let bytes ← forAll (Gen.frequency [(1, (32 * ·) <$> Gen.nat (.constant 1 64)), (1, Gen.nat (.constant 1 2079))])
  let fill ← forAll genByte
  let order ← forAll (Gen.frequency [(3, pure none), (1, some <$> Gen.nat (.constant 0 (orders.length - 1)))])
  let padded ← forAll Gen.bool
  pure do
    for f in List.range 3 do
      cover 10 s!"bytes before argument {f}" (order.isNone && field = f)
    cover 15 "the gap is a multiple of 32" (order.isNone && bytes % 32 = 0)
    cover 15 "the gap is not a multiple of 32" (order.isNone && bytes % 32 ≠ 0)
    cover 10 "the tails in another order" order.isSome
    cover 25 "no padding after the last tail" (!padded)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    run (verify pk m sig) === true
    let encoding := match order with
      | some order => Encoding.reordered order
      | none => .gap field (List.replicate bytes fill)
    let whole := encode selector ⟨pk, m, sig⟩ encoding
    -- The last tail is the signature, but in the orders that end with the key or the message.
    let last := match order.map (orders.getD · []) with
      | some [_, _, 0] => 2 * N
      | some [_, _, 1] => MSG_LEN
      | _ => SIG
    let calldata := if padded then whole else whole.take (whole.length - padTo last)
    -- The decoder of Solidity reads the triple, at other offsets.
    match verdictOf selector calldata with
    | .otherOffsets => pure ()
    | _ => failWith "the call data does not hold the three lengths at other offsets"
    match decode selector calldata with
    | some [(_, pk'), (_, m'), (_, sig')] => (pk', m', sig') === (pk, m, sig)
    | _ => failWith "the decoder of Solidity does not read the call data"
    let result ← callVerifier oracle calldata
    reverts result
    withinBound result bound

/-- A length that an argument of `length` bytes must not have: none, one less, one more, the next whole words, any
near it, or the length of another argument. -/
def genOtherLength (length : Nat) : Gen Nat :=
  (fun n => if n = length then length + 1 else n) <$> Gen.frequency [
    (2, pure 0),
    (2, Gen.element [length - 1, length + 1]),
    (2, Gen.element [1, 32, 64, 2 * N, MSG_LEN, SIG, SIG - 1, SIG + 1, SIG + sigPadding, SIG + sigPadding + 1]),
    (2, Gen.nat (.constant (length - 34) (length + 46))),
    (1, Gen.nat (.linear 0 300))]

/-- A signature of the key with one argument, two or three at another length, in the encoding of `abi.encodeCall`:
the bytes of the argument cut, or followed by others.  The specification, `sphincs.py` and the verifier refuse it,
and none runs a hash.  The Foundry test has ten such calls, of lengths 0, 39, 41, 6,771 and 6,773. -/
def otherLengths (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let which ← forAll (Gen.frequency [(3, (fun f => [f]) <$> Gen.nat (.constant 0 2)),
    (1, Gen.element [[0, 1], [0, 2], [1, 2], [0, 1, 2]])])
  let lengths ← forAll ([2 * N, MSG_LEN, SIG].mapM genOtherLength)
  let fill ← forAll genByte
  pure do
    for f in List.range 3 do
      cover 15 s!"argument {f} alone at another length" (which = [f])
    cover 10 "more than one argument at another length" (which.length > 1)
    cover 5 "an argument of no byte" (which.any fun f => lengths.getD f 1 = 0)
    cover 5 "an argument one byte short or long"
      (which.any fun f => lengths.getD f 0 + 1 = [2 * N, MSG_LEN, SIG].getD f 0 ||
        lengths.getD f 0 = [2 * N, MSG_LEN, SIG].getD f 0 + 1)
    let (pk, sig) ← askTriple oracle ["sign", key.name, hex m]
    let resize (field : Nat) (bytes : List UInt8) : List UInt8 :=
      if which.contains field then
        let length := lengths.getD field 0
        bytes.take length ++ List.replicate (length - bytes.length) fill
      else bytes
    let triple : Triple := ⟨resize 0 pk, resize 1 m, resize 2 sig⟩
    let (lean, calls) := runLogged (verify triple.pk triple.m triple.sig)
    lean === false
    (← hashInputs calls).length === 0
    (← oracle.ask ["verify", hex triple.pk, hex triple.m, hex triple.sig]) === "false\t-"
    let result ← callVerifier oracle (encode selector triple .canonical)
    result.status === "ok"
    result.output === word 0
    result.inputs.length === 0
    withinBound result bound

/-- A byte of the selector whose eight bits are flipped one at a time, or wei sent with the call. -/
inductive Entry where
  | selectorByte (index : Nat)
  | value (wei : Nat)
  deriving Repr

def genEntry : Gen Entry :=
  Gen.frequency [
    (4, .selectorByte <$> Gen.nat (.constant 0 3)),
    (3, .value <$> Gen.choice [pure 1, pure (10 ^ 18), Gen.nat (.exponential 2 (2 ^ 64 - 1))])]

/-- A valid call reverts with one bit of its selector flipped, and with any value.  The fourth property draws
whole selectors, and calls statically. -/
def entry (oracle : Oracle) (calldata : List UInt8) : Property IO := propertyM do
  let entry ← forAll genEntry
  pure do
    let index := match entry with
      | .selectorByte index => some index
      | .value _ => none
    for i in List.range 4 do
      cover 5 s!"the bits of byte {i} of the selector" (index = some i)
    cover 15 "a call with value" index.isNone
    match entry with
    | .selectorByte index =>
      for bit in List.range 8 do
        annotate s!"bit {bit} of byte {index} of the selector"
        (← callVerifier oracle (flipBit calldata index bit)).status === "revert"
    | .value wei =>
      classify "a call with 1 wei" (wei = 1)
      (← callWithValue oracle calldata wei).status === "revert"

/-- A code of `V` digits whose sum the verifier must refuse or take: the target less 256 or 128, which a sum kept
in one byte would take for it; next to the target; the target; every digit 0 or every digit 15; any.  And any
bits after it, to a word. -/
def genVerifierCode : Gen (List UInt8) := do
  let any := Gen.list (.singleton V) (Gen.nat (.constant 0 15))
  let digits ← Gen.frequency [
    (2, toSum <$> any <*> pure (T - 256)),
    (1, toSum <$> any <*> pure (T - 128)),
    (2, toSum <$> any <*> Gen.element [T - 1, T + 1]),
    (2, toSum <$> any <*> pure T),
    (2, (List.replicate V ·) <$> Gen.element [0, 15]),
    (2, any)]
  let rest ← Gen.choice [genBytesN (32 - V / 2), pure (List.replicate (32 - V / 2) 0),
    pure (List.replicate (32 - V / 2) 0xFF)]
  pure (((List.range (V / 2)).map fun i => (16 * digits.getD (2 * i) 0 + digits.getD (2 * i + 1) 0).toUInt8) ++ rest)

/-- The digit sum of the verifier itself, which `evm/asm/main.eas` takes in lanes of one word.  No signature has a
sum far from the target.  Here the oracle gives the verifier a code in the place of the encoding hash of the bottom
layer: it goes on to the chains when the digits sum to the target, and else refuses there, after 190 hashes. -/
def verifierDigitSum (oracle : Oracle) (calldata : List UInt8) (bound : Option Nat) : Property IO :=
  propertyM do
  let code ← forAllWith hex genVerifierCode
  pure do
    let h := toNat code
    let plain := ((List.range V).map fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16).sum
    cover 8 "the sum is the target less 256" (plain + 256 = T)
    cover 8 "the sum is next to the target" (plain + 1 = T || plain = T + 1)
    cover 8 "the sum is the target" (plain = T)
    cover 4 "every digit is 0, or every digit is 15" (plain = 0 || plain = 15 * V)
    cover 15 "the bits after the code are set" ((code.drop (V / 2)).all (· == 0xFF))
    let answer ← oracle.ask ["codecall", hex calldata, hex code]
    match answer.splitOn "\t" with
    | [status, output, gas, hashes] =>
      match unhex? output, gas.toNat?, hashes.toNat? with
      | some output, some gas, some hashes =>
        status === "ok"
        if plain = T then
          ensure (hashes > hashesToLayer 0) s!"a code of sum {T} is refused after {hashes} hashes"
        else
          output === word 0
          hashes === hashesToLayer 0
        if let some bound := bound then
          ensure (gas + callOverhead ≤ bound) s!"the call uses {gas + callOverhead} gas, and the bound is {bound}"
      | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
    | _ => failWith s!"the oracle answered {answer.take 200}"

/-! ### Hashes that give a chosen word

A signature fixes every hash of its verification, so a digest whose indices are all the last leaf, a code whose
digits are all 0 or 15, or a root that differs from the key's after its `N` bytes, are met by no call above.

Here a hash of the run gives a chosen word in the place of its own, in the three verifiers alike: the
specification over a permutation whose answer is replaced, `sphincs.py` with its `keccak256` replaced, and the
verifier with the KECCAK256 of the execution specs replaced.  They must still agree, hash by hash. -/

open OracleComp OracleSpec leanSphincs.Model in
/-- The permutation calls of the hash number `i` of a verification, from 0: the hash of the FORS roots and the
three of the chain ends are longer than a block. -/
def blocksOfHash (i : Nat) : Nat :=
  let blocks (bytes : Nat) : Nat := bytes / 136 + 1
  if i = K * (A + 1) + 1 then blocks (N + 22 + K * N)
  else if (List.range 3).any fun layer => i = hashesToLayer layer + (V * (W - 1) - T) then blocks (N + 22 + V * N)
  else 1

/-- A run that replaces hashes: its calls, the number of the hash it is in, and the calls left of that hash. -/
structure Programmed where
  calls : Calls := {}
  hash : Nat := 0
  left : Nat := 0

open OracleComp OracleSpec leanSphincs.Model in
/-- The oracles answered by Keccak-f[1600], the first four lanes of the last call of some hashes replaced: those
are the 32 bytes of a Keccak-256 digest. -/
def programmedF (subs : List (Nat × List UInt8)) : QueryImpl RandomPermutationOracles (StateM Programmed)
  | .inl n => pure (0 : Fin (n + 1))
  | .inr (.forward x) => do
    let s ← get
    let left := if s.left = 0 then blocksOfHash s.hash else s.left
    let real := Keccak.keccakF1600 x
    let y : KeccakState := match (if left = 1 then subs.lookup s.hash else none) with
      | some word => Vector.ofFn fun i => if i.val < 4 then Keccak.littleEndianLane word i else Keccak.lane real i
      | none => real
    set ({ calls := { s.calls with count := s.calls.count + 1, forward := s.calls.forward.push (x, y) },
           hash := if left = 1 then s.hash + 1 else s.hash, left := left - 1 } : Programmed)
    pure y
  | .inr (.inverse y) => pure y

open OracleComp OracleSpec leanSphincs.Model in
/-- A run of the scheme with those hashes replaced, and its calls. -/
def runProgrammed {α : Type} (subs : List (Nat × List UInt8)) (x : Perm α) : α × Calls :=
  let (answer, state) := (simulateQ (programmedF subs) x).run {}
  (answer, state.calls)

/-- The hashes to replace in a run. -/
inductive Plan where
  /-- The digest of the message. -/
  | digest (word : List UInt8)
  /-- The digest, and the code of each layer by one whose digits sum to the target: every hash is run. -/
  | whole (word : List UInt8) (codes : List (List UInt8))
  /-- The codes of the layers up to one, by codes whose digits sum to the target but perhaps the last. -/
  | codes (codes : List (List UInt8))
  /-- Any hash of a verification. -/
  | any (index : Nat) (word : List UInt8)
  /-- A signature whose last sibling is changed, and the last hash by the root of the key, then these bytes; or
  by that root with one bit flipped. -/
  | root (rest : List UInt8) (flip : Option Nat)
  /-- No signature at all: bytes of one value, or any bytes, with the digest and the three codes replaced, so
  that every hash is run on them. -/
  | garbage (sig : List UInt8) (word : List UInt8) (codes : List (List UInt8))
  deriving Repr

/-- A word of a few shapes: any, no bit, every bit, or one byte repeated. -/
def genWord : Gen (List UInt8) :=
  Gen.choice [genBytesN 32, pure (List.replicate 32 0), pure (List.replicate 32 0xFF),
    (List.replicate 32 ·) <$> Gen.element [0x55, 0xAA, 0x0F, 0xF0, 0x01, 0x80]]

/-- A digest by its fields, as `Spec.digest` reads them: `K` indices of `A` bits, then after 13 bits the tree of
the bottom layer, and after 3 its leaf.  Each field is none of its bits, all of them, or any; so are the bits
between, which are not read. -/
def genDigest : Gen (List UInt8) := do
  let field (bits : Nat) : Gen Nat := Gen.frequency [(1, pure 0), (2, pure (2 ^ bits - 1)), (2, genNatBits bits)]
  let indices ← Gen.choice [
    Gen.list (.singleton K) (field A),
    (List.replicate K ·) <$> field A,
    pure ((List.range K).map fun c => if c % 2 = 0 then 0 else 2 ^ A - 1)]
  let tree ← field (topHeight + LAYERS.getD 1 0)
  let leaf ← field (LAYERS.getD 0 0)
  let (a, b, c) := (← field 13, ← field 3, ← field 40)
  let fors := indices.foldl (fun acc index => acc * 2 ^ A + index) 0
  pure (word (((((fors * 2 ^ 13 + a) * 2 ^ (topHeight + LAYERS.getD 1 0) + tree) * 2 ^ 3 + b) *
    2 ^ (LAYERS.getD 0 0) + leaf) * 2 ^ 40 + c))

/-- A code whose `V` digits sum to `total`: any digits, or 0 and 15 alone, moved to the sum; and any bits after. -/
def genCodeOf (total : Nat) : Gen (List UInt8) := do
  let digits ← toSum <$> Gen.choice [
    Gen.list (.singleton V) (Gen.nat (.constant 0 15)),
    Gen.list (.singleton V) (Gen.element [0, 15]),
    Gen.list (.singleton V) (Gen.element [0, 1, 14, 15]),
    (List.replicate V ·) <$> Gen.element [0, 15]] <*> pure total
  let rest ← Gen.choice [genBytesN (32 - V / 2), pure (List.replicate (32 - V / 2) 0),
    pure (List.replicate (32 - V / 2) 0xFF)]
  pure (((List.range (V / 2)).map fun i => (16 * digits.getD (2 * i) 0 + digits.getD (2 * i + 1) 0).toUInt8) ++ rest)

def genPlan : Gen Plan :=
  Gen.frequency [
    (2, .digest <$> Gen.choice [genDigest, genWord]),
    (4, .whole <$> genDigest <*> Gen.list (.singleton 3) (genCodeOf T)),
    (3, do
      let last ← Gen.nat (.constant 0 2)
      let before ← Gen.list (.singleton last) (genCodeOf T)
      let code ← Gen.frequency [(3, genCodeOf T), (1, genCodeOf (T - 1)), (1, genCodeOf (T + 1)),
        (1, genCodeOf (T - 256)), (1, genCodeOf 0), (1, genCodeOf (15 * V))]
      pure (.codes (before ++ [code]))),
    (2, .any <$> Gen.choice [Gen.nat (.constant 0 (hashesToRoot - 1)), Gen.nat (.constant 0 (hashesToLayer 0))]
      <*> genWord),
    (2, .root <$> genBytesN (32 - N) <*> Gen.frequency [(1, pure none), (1, some <$> Gen.nat (.constant 0 (8 * N - 1)))]),
    (2, .garbage <$> Gen.choice [(List.replicate SIG ·) <$> Gen.element [0x00, 0xFF, 0x80, 0x01], genBytesN SIG]
      <*> Gen.choice [genDigest, genWord] <*> Gen.list (.singleton 3) (genCodeOf T))]

/-- The number of the hash that gives the code of a layer, when the layers below it are not refused. -/
def codeHash (layer : Nat) : Nat := hashesToLayer layer - 1

/-- The digits of a code. -/
def digitsOf (code : List UInt8) : List Nat :=
  (List.range V).map fun i => ((code.getD (i / 2) 0).toNat / (if i % 2 = 0 then 16 else 1)) % 16

/-- With hashes replaced by chosen words, the specification, `sphincs.py` and the verifier still agree, hash by
hash.  `seen` keeps the digit of each chain of each layer that the verifier ran. -/
def programmed (oracle : Oracle) (selector : List UInt8) (bound : Option Nat) (seen : IO.Ref (Array Bool)) :
    Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let plan ← forAll genPlan
  pure do
    let (pk, signed) ← askTriple oracle ["sign", key.name, hex m]
    let (sig, subs) : List UInt8 × List (Nat × List UInt8) := match plan with
      | .digest w => (signed, [(0, w)])
      | .whole w codes => (signed, (0, w) :: codes.zipIdx.map fun (code, layer) => (codeHash layer, code))
      | .codes codes => (signed, codes.zipIdx.map fun (code, layer) => (codeHash layer, code))
      | .any index w => (signed, [(index, w)])
      | .root rest flip =>
        let root := match flip with
          | some bit => flipBit (pk.drop N) (bit / 8) (bit % 8)
          | none => pk.drop N
        (flipBit signed (SIG - 1) 0, [(hashesToRoot - 1, root ++ rest)])
      | .garbage sig w codes => (sig, (0, w) :: codes.zipIdx.map fun (code, layer) => (codeHash layer, code))
    let text := ",".intercalate (subs.map fun (index, w) => s!"{index}:{hex w}")
    let (lean, calls) := runProgrammed subs (verify pk m sig)
    let leanInputs ← hashInputs calls
    annotate s!"pk {hex pk}, the specification answers {lean} after {leanInputs.length} hashes"
    for (name, is) in [("the digest alone", match plan with | .digest _ => true | _ => false),
        ("the digest and the three codes", match plan with | .whole .. => true | _ => false),
        ("the codes of the layers up to one", match plan with | .codes _ => true | _ => false),
        ("any hash", match plan with | .any .. => true | _ => false),
        ("the root", match plan with | .root .. => true | _ => false),
        ("the digest and the codes, under bytes that no key signed",
          match plan with | .garbage .. => true | _ => false)] do
      cover 8 s!"replaced: {name}" is
    cover 30 "every hash of a verification is run" (leanInputs.length = hashesToRoot)
    cover 4 "accepted, with a hash replaced" lean
    cover 3 "refused at the root, the bytes after it aside" (match plan with | .root _ (some _) => true | _ => false)
    let digestOf : Option (List UInt8) := match plan with
      | .digest w | .whole w _ => some w
      | _ => none
    if let some w := digestOf then
      -- The tree of the bottom layer is the low bits of bytes 22 to 25, as `genDigest` writes it.
      let index := toNat ((w.drop 22).take 4) % 2 ^ (topHeight + LAYERS.getD 1 0)
      cover 3 "a digest whose top leaf is the last" (index / 2 ^ (LAYERS.getD 1 0) = 2 ^ topHeight - 1)
      cover 3 "a digest whose top leaf is the first" (index / 2 ^ (LAYERS.getD 1 0) = 0)
    match plan with
    | .root _ none => lean === true
    | .root _ (some _) => lean === false
    | _ => pure ()
    let python ← oracle.ask ["subverify", hex pk, hex m, hex sig, text]
    match python.splitOn "\t" with
    | [answer, inputs] =>
      answer === toString lean
      ensure (parseInputs inputs == some leanInputs) "sphincs.py hashes other inputs than the specification"
    | _ => failWith s!"the oracle answered {python.take 200}"
    let answer ← oracle.ask ["subcall", hex (encode selector ⟨pk, m, sig⟩ .canonical), text]
    let result ← match answer.splitOn "\t" with
      | [status, output, gas, inputs] =>
        match unhex? output, gas.toNat?, parseInputs inputs with
        | some output, some gas, some inputs => pure (⟨status, output, gas, inputs⟩ : Result)
        | _, _, _ => failWith s!"the oracle answered {answer.take 200}"
      | _ => failWith s!"the oracle answered {answer.take 200}"
    result.status === "ok"
    result.output === word (if lean then 1 else 0)
    ensure (result.inputs == leanInputs)
      s!"the verifier hashes other inputs than the specification: its {result.inputs.length} against \
        {leanInputs.length}"
    withinBound result bound
    -- The chains of a layer ran at the digits of its code when the run went past the code.
    for layer in List.range 3 do
      if let some code := subs.lookup (codeHash layer) then
        if result.inputs.length > hashesToLayer layer then
          let digits := digitsOf code
          evalIO (seen.modify fun taken =>
            (digits.zipIdx).foldl (fun taken (digit, chain) => taken.setIfInBounds ((layer * V + chain) * W + digit) true)
              taken)

/-- The most and the least gas of a verification that runs every hash.

The gas depends on the input in two places.  A level of a Merkle path whose node is on the left costs 3 more than
one on the right (`swap1` in `%merkle_order`), at each of the `K A` levels of FORS and the levels of the three
layers; and a chain of 15 steps costs 1 less than it would (`push 0` is PUSH0 in the first step of a ladder).  So
the most is at a digest of no bit and codes of no digit 0, and the least at a digest of every bit and codes of as
many digits 0 as can be.  No signature chooses its digest: the two are reached here by replacing hashes.

The most is within the bound of the Foundry test, which the repository states for its vectors alone; and every
call that ran every hash is between the two. -/
def gasExtremes (oracle : Oracle) (valid : List UInt8) (bound : Nat) : Property IO := propertyM do
  pure do
    let code (digits : List Nat) : List UInt8 :=
      ((List.range (V / 2)).map fun i => (16 * digits.getD (2 * i) 0 + digits.getD (2 * i + 1) 0).toUInt8) ++
        List.replicate (32 - V / 2) 0
    -- No digit 0: digits of 15 and of 1, moved to the target.  As many as can be: digits of 15, and the rest 0.
    let high := toSum ((List.range V).map fun i => if i % 2 = 0 then 15 else 1) T
    let low := toSum (List.replicate V 0) T |>.reverse
    high.sum === T
    low.sum === T
    ensure (high.all (· ≠ 0)) "the code of the most gas has a digit 0"
    let ask (digest : List UInt8) (digits : List Nat) : TestT IO Nat := do
      let subs := (0, digest) :: (List.range 3).map fun layer => (codeHash layer, code digits)
      let text := ",".intercalate (subs.map fun (index, w) => s!"{index}:{hex w}")
      let answer ← oracle.ask ["subcall", hex valid, text]
      match answer.splitOn "\t" with
      | [status, _, gas, inputs] =>
        status === "ok"
        ((parseInputs inputs).map (·.length)) === some hashesToRoot
        match gas.toNat? with
        | some gas => pure (gas + callOverhead)
        | none => failWith s!"the oracle answered {answer.take 200}"
      | _ => failWith s!"the oracle answered {answer.take 200}"
    let most ← ask (List.replicate 32 0) high
    let least ← ask (List.replicate 32 0xFF) low
    evalIO (IO.println s!"    a verification uses {least} to {most} gas as Foundry measures it, over every digest and \
      every code; the bound of the Foundry test is {bound}")
    -- The levels of the paths, and the chains that can have 15 steps.
    let levels := K * A + (LAYERS.foldl (· + ·) 0)
    let zeros := 3 * (low.filter (· = 0)).length
    most - least === 3 * levels + zeros
    ensure (most ≤ bound) s!"a verification can use {most} gas, and the bound is {bound}"
    match ((← oracle.ask ["wholerange"]).splitOn "\t").map String.toNat? with
    | [some seenLeast, some seenMost, some _] =>
      ensure (least ≤ seenLeast + callOverhead && seenMost + callOverhead ≤ most)
        s!"a call that ran every hash used {seenLeast + callOverhead} to {seenMost + callOverhead} gas"
    | _ => failWith "the oracle gave no range"

/-! ### Every bit of what the verifier reads before it hashes -/

/-- A call answered as evm/README.md says, when it is not one that verifies. -/
def heldToVerdict (selector calldata : List UInt8) (result : Result) (what : String) : TestT IO Unit := do
  annotate what
  match verdictOf selector calldata with
  | .malformed | .otherOffsets | .dirtyPadding => reverts result
  | .wrongLength =>
    result.status === "ok"
    result.output === word 0
    result.inputs.length === 0
  | .verifies .. => failWith s!"{what}: the call still holds a key, a message and a signature"

/-- A valid call with each bit flipped alone, of the selector, the three offsets, the three lengths and the three
paddings: 2,048 calls.  Each is answered as evm/README.md says: it reverts, or returns false when the bit makes a
length that the call data holds.  None runs a hash. -/
def envelopeBits (oracle : Oracle) (selector valid : List UInt8) : Property IO := propertyM do
  pure do
    let lengths := [2 * N, MSG_LEN, SIG]
    let offsets := offsetsOf lengths
    let spans : List (Nat × Nat) := [(0, 4 + 3 * 32)] ++ (offsets.map fun offset => (4 + offset, 32)) ++
      (List.range 3).map paddingOf
    let mut calls := 0
    let mut refused := 0
    for (first, bytes) in spans do
      for position in List.range bytes do
        for bit in List.range 8 do
          let calldata := flipBit valid (first + position) bit
          let result ← callVerifier oracle calldata
          heldToVerdict selector calldata result s!"bit {bit} of byte {first + position}"
          calls := calls + 1
          if result.status == "ok" then refused := refused + 1
    annotate s!"{calls} calls, {refused} of them returned false"
    calls === 8 * (4 + 6 * 32 + ((List.range 3).map fun field => (paddingOf field).2).sum)
    ensure (refused > 0 && refused < calls) "the bits either all revert or all return false"

/-- A valid call cut at each length: the first 400 bytes, and the last 80.  It reverts below the end of the
signature, and is accepted from there on, in its padding, at its end, and with up to 8 bytes after it, zero or
not. -/
def everyLength (oracle : Oracle) (selector valid : List UInt8) : Property IO := propertyM do
  pure do
    let full := valid.length
    full === calldataBytes
    let cuts := (List.range 401) ++ (List.range 81).map (full - 80 + ·)
    let longer := (List.range 8).flatMap fun k => [valid ++ List.replicate (k + 1) 0, valid ++ List.replicate (k + 1) 0xFF]
    let mut accepted := 0
    for calldata in cuts.map valid.take ++ longer do
      let result ← callVerifier oracle calldata
      annotate s!"{calldata.length} bytes"
      if calldata.length ≥ full - sigPadding then
        (match verdictOf selector calldata with | .verifies .. => true | _ => false) === true
        result.status === "ok"
        result.output === word 1
        result.inputs.length === hashesToRoot
        accepted := accepted + 1
      else
        (match verdictOf selector calldata with | .malformed => true | _ => false) === true
        reverts result
    accepted === sigPadding + 1 + 16
    -- 50,000 bytes after the call: the same answer at the same gas.
    let base ← callVerifier oracle valid
    let far ← callVerifier oracle (valid ++ List.replicate 50000 0xFF)
    (far.status, far.output, far.gas, far.inputs.length) === (base.status, base.output, base.gas, base.inputs.length)

/-- A key and a message inside the bytes of the signature: the signature is the first tail, and the offsets of
the other two point into it, at words that say 40 or another length.  The ABI decoder of Solidity reads the three,
so the call reverts for its offsets when the lengths are right, and returns false when one is not; no hash is
run.  The call data is 6,904 bytes, or padded with zeros past the 7,096 that the quick path asks for. -/
def nested (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let fill ← forAll genByte
  let at0 ← forAll (Gen.nat (.constant 0 (SIG / 2 - 200)))
  let at1 ← forAll (Gen.nat (.constant (SIG / 2) (SIG - 200)))
  let lengths ← forAll (Gen.frequency [(3, pure (2 * N, MSG_LEN)),
    (1, Prod.mk <$> Gen.nat (.constant 0 100) <*> Gen.nat (.constant 0 100))])
  let padded ← forAll Gen.bool
  let crossed ← forAll Gen.bool
  pure do
    cover 30 "the two lengths are those of a key and a message" (lengths = (2 * N, MSG_LEN))
    cover 10 "another length" (lengths ≠ (2 * N, MSG_LEN))
    cover 25 "padded past the size of a canonical call" padded
    let put (bytes : List UInt8) (position : Nat) (piece : List UInt8) : List UInt8 :=
      bytes.take position ++ piece ++ bytes.drop (position + piece.length)
    let sig := put (put (List.replicate SIG fill) at0 (word lengths.1)) at1 (word lengths.2)
    -- The signature is at offset 0x60, its bytes after the word of its length.
    let inside (position : Nat) : Nat := 96 + 32 + position
    let (pkAt, mAt) := if crossed then (inside at1, inside at0) else (inside at0, inside at1)
    let calldata := selector ++ word pkAt ++ word mAt ++ word 96 ++ word SIG ++ sig ++
      (if padded then List.replicate 300 0 else [])
    match decode selector calldata with
    | some [(_, pk), (_, m), (_, sig')] =>
      sig' === sig
      (pk.length, m.length) === (if crossed then (lengths.2, lengths.1) else lengths)
    | _ => failWith "the decoder of Solidity does not read the call data"
    let result ← callVerifier oracle calldata
    heldToVerdict selector calldata result s!"{calldata.length} bytes"

/-! ### Another machine, and every instruction -/

/-- The verifier behind a caller that measures the gas of its STATICCALL (`oracle/asm/wrapper.eas`), in the
execution specs and in revm, the machine of Foundry: the same success, return data and gas, to the unit.  And the
caller sees what the call of the frame alone gives, `around` more gas: a cold account and the caller's own
instructions. -/
def revmAgrees (oracle : Oracle) (selector : List UInt8) (around : Nat) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  pure do
    let (triple, _) ← materialize oracle key m change
    let calldata := encode selector triple encoding
    let base ← callVerifier oracle calldata
    cover 15 "a call that returns true" (base.output == word 1)
    cover 10 "a call that returns false" (base.output == word 0)
    cover 10 "a call that reverts" (base.status == "revert")
    let specs ← oracle.ask ["wrapped", hex calldata]
    let revm ← oracle.ask ["revm", hex calldata]
    revm === specs
    specs === "\t".intercalate ["ok", if base.status == "ok" then "1" else "0", toString (base.gas + around),
      hex base.output]

/-- A creation transaction of the creation code in revm leaves an account that holds the runtime, and one that
carries value fails and leaves none.  `the creation code returns the runtime` runs that code as a call in the
execution specs; here the account is made, at the price and under the limits of a creation. -/
def deployed (oracle : Oracle) : Property IO := propertyM do
  let wei ← forAll (Gen.choice [pure 1, pure (10 ^ 18), Gen.nat (.exponential 2 (2 ^ 64 - 1))])
  pure do
    let made ← oracle.ask ["deploy", "0"]
    annotate made
    (made.splitOn "\t").take 2 === ["ok", "runtime"]
    ((← oracle.ask ["deploy", toString wei]).splitOn "\t").take 2 === ["revert", "-"]

/-- A code whose digits are every value in turn, moved to the target. -/
def everyDigit (shift : Nat) : List Nat := toSum ((List.range V).map fun i => (i + shift) % W) T

/-- Every instruction of the runtime is run by one of some sixty calls: a signature; the two ends of the gas; codes
that give each chain each kind of digit; a refusal at each layer; and each way that the call data can be refused.
An instruction that none of them runs is one that no property of this driver holds to anything.

A verification that runs every hash reaches 1,792 bytes of memory, the end of the copy of the chain values that
`main.eas` documents, whatever its input. -/
def everyInstruction (oracle : Oracle) (selector : List UInt8) (valid : Triple) : Property IO := propertyM do
  pure do
    let code (digits : List Nat) : List UInt8 :=
      ((List.range (V / 2)).map fun i => (16 * digits.getD (2 * i) 0 + digits.getD (2 * i + 1) 0).toUInt8) ++
        List.replicate (32 - V / 2) 0
    let plain := encode selector valid .canonical
    let subsOf (digest : List UInt8) (codes : List (List Nat)) : String :=
      ",".intercalate (((0, digest) :: codes.zipIdx.map fun (digits, layer) => (codeHash layer, code digits)).map
        fun (index, w) => s!"{index}:{hex w}")
    let mut memory : List String := []
    let _ ← oracle.ask ["tracing", "1"]
    -- A signature, and every hash of a verification at each digest and each kind of code.
    let _ ← callVerifier oracle plain
    memory := (← oracle.ask ["last"]) :: memory
    for digest in [List.replicate 32 (0 : UInt8), List.replicate 32 0xFF] do
      for shift in List.range W do
        let digits := everyDigit shift
        digits.sum === T
        let answer ← oracle.ask ["subcall", hex plain, subsOf digest [digits, digits, digits]]
        ((answer.splitOn "\t").getD 3 "").splitOn "," |>.length |> (· === hashesToRoot)
        memory := (← oracle.ask ["last"]) :: memory
    -- A refusal at the digit sum of each layer.
    for layer in List.range 3 do
      let codes := (List.replicate layer (everyDigit 0)) ++ [toSum (everyDigit 0) (T - 1)]
      let _ ← oracle.ask ["subcall", hex plain, subsOf (List.replicate 32 0x55) codes]
    -- Each way that call data is refused.
    for field in List.range 3 do
      for encoding in [Encoding.dirty field 0 1, .gap field [0], .declared field 1, .declared field (2 ^ 255),
          .offset field (2 ^ 255), .offset field 0] do
        let _ ← callVerifier oracle (encode selector valid encoding)
    for encoding in [Encoding.truncated 3, .truncated 99, .truncated 100, .truncated 7000, .selector [0, 0, 0, 0],
        .unpadded 0, .unpaddedDirty 1 1, .trailing [1]] do
      let _ ← callVerifier oracle (encode selector valid encoding)
    let _ ← oracle.ask ["callvalue", hex plain, "1"]
    let _ ← oracle.ask ["tracing", "0"]
    match (← oracle.ask ["coverage"]).splitOn "\t" with
    | [instructions, run, missed] =>
      annotate s!"{run} of the {instructions} instructions are run; not run, at the positions {missed}"
      evalIO (IO.println s!"    {run} of the {instructions} instructions of the runtime are run")
      missed === "-"
    | answer => failWith s!"the oracle answered {answer}"
    annotate s!"memory and stack of the calls that ran every hash: {memory}"
    ensure (memory.all fun last => (last.splitOn "\t").head? == some "1792")
      "a verification reaches another size of memory than 1,792 bytes"
    ensure (memory.eraseDups.length = 1) "the depth of the stack depends on the input"
    evalIO (IO.println s!"    a verification reaches {(memory.head?.getD "").replace "\t" " bytes of memory and a stack of "}")

/-! ### What the verifier may not depend on -/

/-- The instructions that read or write nothing but the call data, the value, the memory and the stack, as they
were at Shanghai: the interface says `pure`, and the assembly `#pragma target "shanghai"`. -/
def pureInstructions : List String :=
  ["ADD", "MUL", "SUB", "DIV", "SDIV", "MOD", "SMOD", "ADDMOD", "MULMOD", "EXP", "SIGNEXTEND", "LT", "GT", "SLT",
   "SGT", "EQ", "ISZERO", "AND", "OR", "XOR", "NOT", "BYTE", "SHL", "SHR", "SAR", "KECCAK", "CALLVALUE",
   "CALLDATALOAD", "CALLDATASIZE", "CALLDATACOPY", "POP", "MLOAD", "MSTORE", "MSTORE8", "JUMP", "JUMPI", "PC",
   "MSIZE", "JUMPDEST", "PUSH0", "RETURN", "REVERT"] ++
  (List.range 32).map (fun n => s!"PUSH{n + 1}") ++ (List.range 16).map (fun n => s!"DUP{n + 1}") ++
  (List.range 16).map (fun n => s!"SWAP{n + 1}")

/-- Every instruction of the runtime, read from its first byte on, is one of those: no storage, no call, no log,
no creation, nothing of the block, of the caller or of the gas left, and none that came after Shanghai. -/
def instructions (oracle : Oracle) : Property IO := propertyM do
  pure do
    let found := (← oracle.ask ["opcodes"]).splitOn "\t"
    annotate s!"{found}"
    ensure (found.length ≥ 20) "the oracle gave few instructions"
    found.filter (!pureInstructions.contains ·) === []

/-- A call answers the same on four forks of the execution specs, static or not, and with exactly the gas it
uses; with one unit less it halts and answers nothing. -/
def sameEverywhere (oracle : Oracle) (selector : List UInt8) : Property IO := propertyM do
  let key ← forAll genKey
  let m ← forAllWith hex genMessage
  let (change, encoding) ← forAll genCase
  pure do
    let (triple, _) ← materialize oracle key m change
    let calldata := encode selector triple encoding
    let base ← callVerifier oracle calldata
    cover 15 "a call that returns true" (base.output == word 1)
    cover 10 "a call that returns false" (base.output == word 0)
    cover 10 "a call that reverts" (base.status == "revert")
    let ask (fork : String) (static : Bool) (gas : Nat) : TestT IO String :=
      oracle.ask ["callin", fork, if static then "1" else "0", toString gas, hex calldata]
    let expected := "\t".intercalate [base.status, hex base.output, toString base.gas, toString base.inputs.length]
    for fork in ["shanghai", "cancun", "prague", "osaka"] do
      for static in [true, false] do
        annotate s!"{fork}, static {static}"
        (← ask fork static 30000000) === expected
    annotate "the gas it uses"
    (← ask "prague" true base.gas) === expected
    if base.gas > 0 then
      annotate "one unit less"
      ((← ask "prague" true (base.gas - 1)).splitOn "\t").take 2 === ["halt", "-"]

end EvmProperty

open EvmProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "evm"
  let some selector := unhex? (← oracle.askIO ["selector"])
    | throw (IO.userError "the oracle gave no selector")
  -- What the repository states of the gas: the bound of the Foundry test, and the range of README.md.
  let stated := ((← oracle.askIO ["claims"]).splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => value.toNat?.map (name, ·)
    | _ => none
  let some bound := stated.lookup "gas_bound"
    | throw (IO.userError "the Foundry test states no bound of the gas")
  let some least := stated.lookup "gas_least"
    | throw (IO.userError "README.md states no range of the gas")
  let some most := stated.lookup "gas_most"
    | throw (IO.userError "README.md states no range of the gas")
  -- The digit of each chain of each layer that a replaced code gave the verifier.
  let seen ← IO.mkRef (Array.replicate (3 * leanSphincs.Spec.V * leanSphincs.Spec.W) false)
  -- A valid call: the first vector of the Foundry test.
  let some validTriple := (match (← oracle.askIO ["vector", "0"]).splitOn "\t" with
      | [_, pk, m, sig, _] => (fun pk m sig => (⟨pk, m, sig⟩ : Triple)) <$> unhex? pk <*> unhex? m <*> unhex? sig
      | _ => none)
    | throw (IO.userError "the oracle gave no vector")
  let valid := encode selector validTriple .canonical
  -- Another bytecode in the verifier's place has the same answers, and a gas of its own.
  let mode ← Mode.fromEnv
  let other := (← IO.getEnv "LEANSPHINCS_VERIFIER_RUNTIME").isSome
  -- What a caller spends around its STATICCALL of the verifier beyond the gas of the verifier's frame, read on
  -- the valid call in the execution specs.
  let frame := (((← oracle.askIO ["call", hex valid]).splitOn "\t").getD 2 "").toNat?.getD 0
  let around := (((← oracle.askIO ["wrapped", hex valid]).splitOn "\t").getD 2 "").toNat?.getD 0 - frame
  let bound := if other then none else some bound
  -- A shrink of these signs and calls again, half a second each: a hundred are enough to read a failure.
  let slow := 100
  -- The number of cases from which a run is asked the share of each kind.  `withCoverFrom` counts the tests of
  -- its own property, so one that runs a quarter of the cases is asked from the tests it runs at that number.
  let long := 300
  let quarterOf (cases : Nat) : Nat := max 25 (cases / 4)
  let quarter := quarterOf cases
  let game := ("what the keys have signed is what the three verifiers take", signed mode ⟨oracle, selector⟩ cases)
  let ok ← checkGroup (if other then "evm, another bytecode" else "evm") ([
    ("the vectors of the Foundry test, and the range of their gas",
      (vectors oracle selector (if other then none else some (least, most))).withTests 1)] ++
    (if other then [] else [
    ("what the repository states of the verifier is what its files give", (claims oracle).withTests 1),
    ("the creation code returns the runtime, and reverts with value", (creation oracle).withTests 10),
    ("the runtime has no instruction but those of a pure function at Shanghai", (instructions oracle).withTests 1),
    ("a creation transaction in revm makes the runtime, and fails with value", (deployed oracle).withTests 5),
    ("every instruction of the runtime is run, and a verification reaches the same memory",
      (everyInstruction oracle selector validTriple).withTests 1)]) ++ [
    ("each bit of the head, the lengths and the padding, flipped alone, is answered as the README says",
      (envelopeBits oracle selector valid).withTests 1),
    ("a valid call cut at each length reverts below the end of the signature",
      (everyLength oracle selector valid).withTests 1),
    ("a key and a message inside the signature are answered as the README says",
      ((nested oracle selector).withTests quarter).withCoverFrom (quarterOf long)),
    ("revm answers as the execution specs, to the unit of gas",
      (((revmAgrees oracle selector around).withTests cases).withCoverFrom long).withShrinks slow),
    ("with hashes replaced by chosen words the three verifiers still agree, hash by hash",
      (((programmed oracle selector bound seen).withTests cases).withCoverFrom long).withShrinks slow),
    ("a call answers the same on four forks, static or not, and halts one unit of gas short",
      (((sameEverywhere oracle selector).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("the digit sum of the verifier, on a code in the place of a hash",
      ((verifierDigitSum oracle valid bound).withTests cases).withCoverFrom long),
    ("a selector one bit away, and a call with value, revert",
      ((entry oracle valid).withTests cases).withCoverFrom long),
    ("the verifier answers as the specification, hash by hash",
      (((answersAsSpec oracle selector bound).withTests cases).withCoverFrom long).withShrinks slow),
    ("bytes of padding, set in more than one place, revert",
      (((dirtyBytes oracle selector bound).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("each bit of padding, set alone, reverts",
      (((oneBitAfter oracle selector bound).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a signature at a counter of 2^16 or more is accepted",
      (((highCounter oracle selector bound).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a signature whose tails are moved reverts",
      (((movedTails oracle selector bound).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("an argument of another length is refused without a hash",
      (((otherLengths oracle selector bound).withTests quarter).withCoverFrom (quarterOf long)).withShrinks slow),
    ("a root one bit from the key's is refused",
      (((rootCompared oracle selector).withTests cases).withCoverFrom long).withShrinks slow)] ++
    -- This one and the next failed at `1758c48`: finding 1 of findings/evm.md.
    (match bound with
      | some bound => [("a refused call uses no more gas than the bound of the Foundry test",
          ((refusedWithinGasBound oracle selector bound).withTests cases).withShrinks slow)]
      | none => []) ++ [
    ("a refused call runs no more hashes than a verification",
      ((refusedWithinHashCount oracle selector).withTests cases).withShrinks slow),
    game] ++
    -- Last, so that it reads the gas of every call above.
    (match bound with
      | some bound => [("the most gas of a verification, over every digest and code, is within the bound",
          (gasExtremes oracle valid bound).withTests 1)]
      | none => [])) select
  -- The gas of the frames that returned true, as Foundry would measure it.
  match ((← oracle.askIO ["gasrange"]).splitOn "\t").map String.toNat? with
  | [some low, some high, some count] =>
    if count > 0 then
      IO.println s!"the {count} calls that returned true used {low + callOverhead} to {high + callOverhead} gas; \
        README.md gives {least} to {most} as measured, and the Foundry test bounds its vectors by \
        {(stated.lookup "gas_bound").getD 0}"
  | _ => pure ()
  match ((← oracle.askIO ["wholerange"]).splitOn "\t").map String.toNat? with
  | [some low, some high, some count] =>
    if count > 0 then
      IO.println s!"the {count} calls that ran every hash, with a hash replaced or without, used \
        {low + callOverhead} to {high + callOverhead} gas"
  | _ => pure ()
  let taken : Nat := (← seen.get).foldl (fun (n : Nat) (hit : Bool) => if hit then n + 1 else n) 0
  if taken > 0 then
    IO.println s!"a replaced code gave the chains {taken} of the \
      {3 * leanSphincs.Spec.V * leanSphincs.Spec.W} digits (layer, chain, digit)"
  pure (if ok then 0 else 1)
