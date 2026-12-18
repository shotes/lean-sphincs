import Support
import Hedgehog

/-!
# The specification against the Python signer

`formal/Scheme/Spec.lean` is the scheme, and `evm/sphincs.py` says it follows it definition by definition.

The tests of `formal/` run the verifier of the specification on signatures that the Python made.

They do not run its key generation or its signer, so nothing there holds the two signers to each other.

Here every function of the specification runs over Keccak-f[1600], and its answer is held to the function of the
same name in `sphincs.py`, which runs on the hashes of `hashlib` and pycryptodome (`oracle/spec.py`):

* the helpers, at and past the widths of their fields;
* the trees, the chains and the one-time signature, at any address;
* the FORS signature, with one tree or a few;
* key generation, at any pruning height that is cheap enough to run;
* the two searches of the signer, from any start;
* one layer of a signature, and a whole signature;
* at the two profiles, what runs without a key: the first read of key generation, and the search and the top path
  of `sphincs.sign`;
* messages, keys and signatures of other lengths, which both refuse, and a message of another length with a
  signature of it.

The calls of the permutation are counted and held to `scripts/scheme.py`, the cost model.

```
lake exe spec-property            # 100 cases of the cheap properties, fewer of the dear ones.
lake exe spec-property 1000
```
-/

open Hedgehog Support

namespace SpecProperty

open leanSphincs leanSphincs.Spec

/-! ### Text forms, the oracle's -/

/-- A list of byte strings, joined by `,`; `.` is the empty list. -/
def hexList (items : List (List UInt8)) : String :=
  if items.isEmpty then "." else ",".intercalate (items.map hex)

/-- A list of numbers, joined by `,`; `.` is the empty list. -/
def nats (values : List Nat) : String :=
  if values.isEmpty then "." else ",".intercalate (values.map toString)

/-- The levels of a tree, joined by `;`. -/
def levelsText (levels : List (List (List UInt8))) : String :=
  ";".intercalate (levels.map hexList)

/-- Two texts are the same; a long one is cut in the report. -/
def sameText (name lean python : String) : TestT IO Unit :=
  ensure (lean == python)
    s!"{name}: the specification gives {lean.take 300}, sphincs.py {python.take 300}"

/-! ### Generators -/

/-- A hash value. -/
def genHash : Gen (List UInt8) := genBytesN N

/-- The height of the top tree. -/
def topHeight : Nat := LAYERS.getD 2 0

/-- The public parameter: `N` bytes, or any, since the hashes take any. -/
def genP : Gen (List UInt8) := Gen.frequency [(5, genBytesN N), (1, genBytes (.linear 0 40))]

/-- A seed: 32 bytes of one value, any 32 bytes, or any bytes. -/
def genSeed : Gen (List UInt8) :=
  Gen.frequency [
    (4, (List.replicate 32 ·) <$> Gen.integral (.constant 0 3)),
    (2, genBytesN 32),
    (1, genBytes (.linear 0 64))]

/-- A seed of key generation: 32 bytes, of one value or any.  `sphincs.keygen` refuses another length. -/
def genKeySeed : Gen (List UInt8) :=
  Gen.frequency [(2, (List.replicate 32 ·) <$> Gen.integral (.constant 0 3)), (1, genBytesN 32)]

/-- A message: one of a few, or any `MSG_LEN` bytes. -/
def genMessage : Gen (List UInt8) :=
  Gen.frequency [
    (3, (fun (i : UInt8) => (List.range MSG_LEN).map fun j => i + 7 * j.toUInt8) <$> Gen.integral (.constant 0 7)),
    (1, genBytesN MSG_LEN)]

def genLayer : Gen Nat := Gen.nat (.constant 0 2)

/-- A tree index: the 8 bytes of its field. -/
def genTree : Gen Nat := genNatBits 64

/-- A leaf, a chain or a step: the 4 bytes of its field. -/
def genWord : Gen Nat := genNatBits 32

/-- The hash of the two children of a node: of a tree of the hypertree, or of a FORS tree. -/
inductive Node where
  | ofTree (P : List UInt8) (layer index : Nat)
  | ofFors (P : List UInt8) (index leaf c : Nat)

def Node.run : Node → Nat → Nat → Bytes → Perm Bytes
  | .ofTree P layer index => treeNode P layer index
  | .ofFors P index leaf c => forsNode P index leaf c

def Node.text : Node → String
  | .ofTree P layer index => s!"tree:{hex P}:{layer}:{index}"
  | .ofFors P index leaf c => s!"fors:{hex P}:{index}:{leaf}:{c}"

def genNode : Gen Node :=
  Gen.choice [
    .ofTree <$> genP <*> genLayer <*> genTree,
    .ofFors <$> genP <*> genTree <*> genWord <*> Gen.nat (.constant 0 (K - 1))]

/-! ### The helpers -/

/-- `be` writes the number modulo `256 ^ width`, and `toNat` reads it back. -/
def bigEndian (oracle : Oracle) : Property IO := propertyM do
  let width ← forAll (Gen.nat (.linear 0 40))
  let x ← forAll (genNatBits (8 * width + 8))
  pure do
    let bytes := be width x
    classify "the number does not fit" (x ≥ 256 ^ width)
    bytes.length === width
    toNat bytes === x % 256 ^ width
    hex bytes === (← oracle.ask ["be", toString width, toString (x % 256 ^ width)])

/-- `toNat` reads any bytes, and `be` writes them back. -/
def readsBack : Property IO := propertyM do
  let bytes ← forAllWith hex (genBytes (.linear 0 40))
  pure do
    be bytes.length (toNat bytes) === bytes
    ensure (toNat bytes < 256 ^ bytes.length) "the number is past its bytes"

def chunked (oracle : Oracle) : Property IO := propertyM do
  let x ← forAllWith hex (genBytes (.linear 0 120))
  let size ← forAll (Gen.nat (.linear 1 40))
  pure do
    classify "the last chunk is short" (x.length % size ≠ 0)
    hexList (chunks x size) === (← oracle.ask ["chunks", hex x, toString size])

/-- A field of an address: within its bytes, or sometimes past them. -/
def genField (bytes : Nat) : Gen Nat :=
  Gen.frequency [(9, genNatBits (8 * bytes)), (1, (· + 2 ^ (8 * bytes)) <$> genNatBits (8 * bytes))]

/-- An address is its six fields, big-endian; a field past its width is taken modulo the width. -/
def address (oracle : Oracle) : Property IO := propertyM do
  let layer ← forAll (genField 1)
  let tree ← forAll (genField 8)
  let typ ← forAll (genField 1)
  let keypair ← forAll (genField 4)
  let word2 ← forAll (genField 4)
  let word3 ← forAll (genField 4)
  pure do
    let fits := layer < 2 ^ 8 && tree < 2 ^ 64 && typ < 2 ^ 8 && keypair < 2 ^ 32 && word2 < 2 ^ 32 && word3 < 2 ^ 32
    cover 20 "a field is past its width" (!fits)
    let reduced := [layer % 2 ^ 8, tree % 2 ^ 64, typ % 2 ^ 8, keypair % 2 ^ 32, word2 % 2 ^ 32, word3 % 2 ^ 32]
    let bytes := adrs layer tree typ keypair word2 word3
    bytes.length === 22
    hex bytes === (← oracle.ask ("adrs" :: reduced.map toString))

/-- The length of what a tweakable hash is given: any, and the ends of a block for a `P` of `N` bytes and an address
of 22. -/
def genPayload : Gen (List UInt8) :=
  let first := 136 - N - 22
  let second := 272 - N - 22
  genBytes =<< Gen.choice [
    pure (.linear 0 300),
    Range.singleton <$> Gen.element
      [0, N, 2 * N, first - 1, first, first + 1, second - 1, second, second + 1, K * N, V * N]]

def tweakableHash (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let address ← forAllWith hex (Gen.frequency [(5, genBytesN 22), (1, genBytes (.linear 0 40))])
  let x ← forAllWith hex genPayload
  pure do
    let length := P.length + address.length + x.length
    cover 5 "the input ends on a block or one byte short" (length % 136 = 0 || length % 136 = 135)
    cover 20 "the input is longer than a block" (length > 136)
    let (value, calls) := runCounted (th P address x)
    hex value === (← oracle.ask ["th", hex P, hex address, hex x])
    calls.count === length / 136 + 1

/-- The secrets of one SHAKE256 read: any count, and sometimes the 1,024 of a FORS tree. -/
def secretsOf (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let S ← forAllWith hex genSeed
  let address ← forAllWith hex (genBytesN 22)
  -- `onBlock` secrets end on a block of SHAKE256: 102 at `N = 20`, 2,040 bytes, 15 blocks of 136.
  let onBlock := 3 * (136 / Nat.gcd 136 N)
  let count ← forAll (Gen.frequency [(12, Gen.nat (.linear 0 80)), (1, pure V), (1, pure (2 ^ A)),
    (1, Gen.element [onBlock, onBlock + 1])])
  pure do
    cover 1 "nothing is read" (count = 0)
    cover 15 "more than a block is read" (count * N > 136)
    classify "the secrets of a FORS tree" (count = 2 ^ A)
    let (values, calls) := runCounted (secrets P S count address)
    values.length === count
    sameText "the secrets" (hexList values) (← oracle.ask ["secrets", hex P, hex S, toString count, hex address])
    calls.count === (P.length + 22 + S.length) / 136 + 1 + (count * N - 1) / 136

/-! ### Trees -/

def tree (oracle : Oracle) : Property IO := propertyM do
  let node ← forAllWith Node.text genNode
  let height ← forAll (Gen.nat (.linear 0 6))
  let leaves ← forAllWith hexList (Gen.list (.singleton (2 ^ height)) genHash)
  let leaf ← forAll (Gen.nat (.constant 0 (2 ^ height - 1)))
  pure do
    cover 5 "the tree is one leaf" (height = 0)
    let levels := run (merkle node.run height leaves)
    levels.length === height + 1
    sameText "the levels" (levelsText levels) (← oracle.ask ["merkle", node.text, hexList leaves])
    -- The siblings of a leaf, as the signer reads them, lead `climb` to the root.
    let path := (List.range height).map fun z => (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    let root := (levels.getD height []).getD 0 []
    run (climb node.run (leaves.getD leaf []) leaf path) === root

/-- `climb` from any value at any index, the index past the tree or not. -/
def climbs (oracle : Oracle) : Property IO := propertyM do
  let node ← forAllWith Node.text genNode
  let value ← forAllWith hex genHash
  let path ← forAllWith hexList (Gen.list (.linear 0 10) genHash)
  let index ← forAll (Gen.choice [genNatBits 24, Gen.nat (.constant 0 (2 ^ path.length - 1))])
  pure do
    cover 5 "there is no sibling" path.isEmpty
    cover 20 "the index is past the tree" (index ≥ 2 ^ path.length)
    cover 20 "the index is in the tree" (index < 2 ^ path.length)
    hex (run (climb node.run value index path)) ===
      (← oracle.ask ["climb", node.text, hex value, toString index, hexList path])

/-! ### WOTS+C -/

/-- A one-time key: its place, and what it signs. -/
structure Place where
  P : List UInt8
  S : List UInt8
  layer : Nat
  tree : Nat
  leaf : Nat
  M : List UInt8

def Place.text (p : Place) : String :=
  s!"P {hex p.P}, S {hex p.S}, layer {p.layer}, tree {p.tree}, leaf {p.leaf}, M {hex p.M}"

def Place.words (p : Place) : List String := [hex p.P, toString p.layer, toString p.tree, toString p.leaf]

def Place.secretWords (p : Place) : List String :=
  [hex p.P, hex p.S, toString p.layer, toString p.tree, toString p.leaf]

def genPlace : Gen Place :=
  Place.mk <$> genP <*> genSeed <*> genLayer <*> genTree <*> genWord <*> genHash

def chained (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let i ← forAll genWord
  let value ← forAllWith hex genHash
  let (start, stop) ← forAll (Gen.frequency [
    (1, pure (0, W - 1)),
    (1, (0, ·) <$> Gen.nat (.constant 0 (W - 1))),
    (1, (·, W - 1) <$> Gen.nat (.constant 0 (W - 1))),
    (3, Prod.mk <$> Gen.nat (.constant 0 (W + 2)) <*> Gen.nat (.constant 0 (W + 2)))])
  let middle ← forAll (Gen.nat (.constant 0 (W + 2)))
  pure do
    cover 10 "there is no step" (stop ≤ start)
    cover 3 "the whole chain" (start = 0 && stop = W - 1)
    let (end_, calls) := runCounted (chain p.P p.layer p.tree p.leaf i value start stop)
    hex end_ === (← oracle.ask (["chain"] ++ p.words ++ [toString i, hex value, toString start, toString stop]))
    calls.count === (stop - start) * ((p.P.length + 22 + N) / 136 + 1)
    -- A chain walked in two parts is the chain.
    if start ≤ middle && middle ≤ stop then
      let half := run (chain p.P p.layer p.tree p.leaf i value start middle)
      run (chain p.P p.layer p.tree p.leaf i half middle stop) === end_

def encoded (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let M ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let counter ← forAllWith hex (Gen.frequency [(4, genBytesN 4), (1, genBytes (.linear 0 8))])
  pure do
    let x := run (digits p.P p.layer p.tree p.leaf M counter)
    x.length === V
    ensure (x.all (· < W)) "a digit is past the chain"
    nats x === (← oracle.ask (["digits"] ++ p.words ++ [hex M, hex counter]))

def oneTimeKey (oracle : Oracle) (leafCost : Nat) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  pure do
    sameText "the chain starts" (hexList (run (wotsSecrets p.P p.S p.layer p.tree p.leaf)))
      (← oracle.ask ("wotssecrets" :: p.secretWords))
    let (pk, calls) := runCounted (wotsPk p.P p.S p.layer p.tree p.leaf)
    hex pk === (← oracle.ask ("wotspk" :: p.secretWords))
    if p.P.length = N && p.S.length = 32 then calls.count === leafCost

/-- The search of a counter, from any start, with any number of attempts.  From 0 it is the search of
`sphincs.wots_sign`, which is stopped at the same number. -/
def counterSearch (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let attempts ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (4, Gen.nat (.linear 0 4000))])
  let start ← forAll (Gen.choice [pure 0, Gen.nat (.exponential 0 (2 ^ 32 - 4001)),
    (2 ^ 32 - 4001 - ·) <$> Gen.nat (.exponential 0 1000)])
  pure do
    let (found, calls) := runCounted (wotsCounter p.P p.layer p.tree p.leaf p.M attempts start)
    cover 15 "a counter is found" found.isSome
    cover 15 "no counter is found" found.isNone
    classify "the search starts at 0" (start = 0)
    cover 3 "sphincs.wots_sign finds no counter" (start = 0 && found.isNone)
    let python ← oracle.ask (["counter"] ++ p.words ++ [hex p.M, toString attempts, toString start])
    if start = 0 then
      (← oracle.ask (["wotscounter"] ++ p.secretWords ++ [hex p.M, toString attempts])) === python
    match found with
    | none =>
      python === "none"
      calls.count === attempts
    | some (c, x) =>
      toString c === python
      x.sum === T
      x === run (digits p.P p.layer p.tree p.leaf p.M (be 4 c))
      calls.count === c - start + 1

/-- A one-time key whose least counter is 0, 1 or 2: the search of the specification finds it in that many attempts
and one more, and none in that many; `sphincs.wots_sign`, stopped at the same numbers, gives the same; and the two
one-time signatures are the same bytes, at the cost of the model.

The least counter of a value is 0 once in some two thousand values, so a search that starts at 1 signs as the
specification on nearly every value: `the search of a counter` from 0 meets such a value once in some six thousand
cases.  The oracle counts the last four bytes of the value up until its least counter is the one drawn. -/
def leastCounter (oracle : Oracle) (step derive encoding : Nat) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let c ← forAll (Gen.frequency [(3, pure 0), (1, pure 1), (1, pure 2)])
  pure do
    let M ← oracle.askBytes (["leastcounter"] ++ p.words ++ [hex p.M, toString c])
    annotate s!"the value is {hex M}"
    cover 40 "the least counter is 0" (c = 0)
    cover 10 "the least counter is 1" (c = 1)
    cover 10 "the least counter is 2" (c = 2)
    match run (wotsCounter p.P p.layer p.tree p.leaf M (c + 1) 0) with
    | some (found, x) =>
      found === c
      x.sum === T
    | none => failWith s!"the specification finds no counter in {c + 1} attempts"
    ensure (run (wotsCounter p.P p.layer p.tree p.leaf M c 0)).isNone
      s!"the specification finds a counter in {c} attempts"
    -- The answer of the specification on the left, of `sphincs.wots_sign` on the right.
    toString c === (← oracle.ask (["wotscounter"] ++ p.secretWords ++ [hex M, toString (c + 1)]))
    "none" === (← oracle.ask (["wotscounter"] ++ p.secretWords ++ [hex M, toString c]))
    let (signature, calls) := runCounted (wotsSign p.P p.S p.layer p.tree p.leaf M)
    let some sig := signature | failWith "the specification gave no signature"
    toNat (sig.take 4) === c
    sameText "the signature" (hex sig) (← oracle.ask (["wotssign"] ++ p.secretWords ++ [hex M]))
    if p.P.length = N && p.S.length = 32 then
      calls.count === (c + 1) * encoding + derive + T * step

/-- A one-time signature, and the key that the verifier reads from it. -/
def oneTimeSignature (oracle : Oracle) (step derive encoding : Nat) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let position ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (3, Gen.nat (.constant 4 (4 + V * N - 1)))])
  let bit ← forAll (Gen.nat (.constant 0 7))
  let cut ← forAll (Gen.nat (.linear 0 (4 + V * N)))
  pure do
    let (signature, calls) := runCounted (wotsSign p.P p.S p.layer p.tree p.leaf p.M)
    let some sig := signature | failWith "the specification gave no signature"
    sig.length === 4 + V * N
    sameText "the signature" (hex sig) (← oracle.ask (["wotssign"] ++ p.secretWords ++ [hex p.M]))
    if p.P.length = N && p.S.length = 32 then
      calls.count === (toNat (sig.take 4) + 1) * encoding + derive + T * step
    -- The verifier reaches the key, and from a changed signature what the Python reaches.
    let pk := run (wotsPk p.P p.S p.layer p.tree p.leaf)
    run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M sig) === some pk
    let text (value : Option (List UInt8)) : String := match value with
      | some bytes => hex bytes
      | none => "none"
    let flipped := sig.modify position (· ^^^ (1 <<< bit.toUInt8))
    let fromFlipped := run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M flipped)
    cover 10 "the counter changed, and there is no key" (position < 4 && fromFlipped.isNone)
    cover 30 "a chain value changed, and the key is another" (position ≥ 4 && fromFlipped.isSome)
    ensure (fromFlipped != some pk) "a changed signature reaches the key"
    text fromFlipped === (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex flipped]))
    let short := sig.take cut
    text (run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M short)) ===
      (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex short]))

/-- The key that the verifier reads from any bytes: their counter is any, or one ground to a digit sum, the
target or a sum next to it.  A sum above the target is one counter in two hundred, so it is ground too. -/
def oneTimeKeyFromAnyBytes (oracle : Oracle) : Property IO := propertyM do
  let p ← forAllWith Place.text genPlace
  let ground ← forAll (Gen.frequency [(2, pure none), (4, pure (some T)), (1, pure (some (T - 1))),
    (2, pure (some (T + 1)))])
  let counter ← forAllWith hex (genBytesN 4)
  let values ← forAllWith hex (Gen.choice [genBytesN (V * N), genBytes (.linear 0 (V * N))])
  pure do
    let counter ← match ground with
      | some total => do
        let found ← oracle.ask (["counterofsum"] ++ p.words ++ [hex p.M, toString total, "40000"])
        match found.toNat? with
        | some c => pure (be 4 c)
        | none => pure counter
      | none => pure counter
    let sig := counter ++ values
    let sum := (run (digits p.P p.layer p.tree p.leaf p.M counter)).sum
    cover 8 "the digits sum to one more than the target" (sum = T + 1)
    cover 4 "the digits sum to one less than the target" (sum + 1 = T)
    let reached := run (wotsPkFromSig p.P p.layer p.tree p.leaf p.M sig)
    reached.isSome === (sum == T)
    cover 30 "the digits sum to the target" reached.isSome
    cover 10 "there are fewer chain values than chains" (reached.isSome && values.length < V * N)
    let text := match reached with
      | some bytes => hex bytes
      | none => "none"
    text === (← oracle.ask (["wotspkfromsig"] ++ p.words ++ [hex p.M, hex sig]))

/-! ### FORS -/

/-- A FORS signature of one tree or a few, and the key that the verifier reads from it. -/
def forsSignature (oracle : Oracle) (treeCost : Nat) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let S ← forAllWith hex genSeed
  let tree ← forAll genTree
  let leaf ← forAll genWord
  let indices ← forAll (Gen.list (.constant 1 2) (Gen.choice [Gen.nat (.constant 0 (2 ^ A - 1)),
    Gen.element [0, 1, 2 ^ A - 2, 2 ^ A - 1]]))
  let position ← forAll (Gen.nat (.constant 0 ((A + 1) * N - 1)))
  pure do
    let ((key, sig), calls) := runCounted (forsSign P S tree leaf indices)
    sig.length === indices.length * (A + 1) * N
    let python ← oracle.ask ["forssign", hex P, hex S, toString tree, toString leaf, nats indices]
    sameText "the key and the signature" (hex key ++ "\t" ++ hex sig) python
    if P.length = N && S.length = 32 then
      calls.count === indices.length * treeCost + (N + 22 + indices.length * N) / 136 + 1
    run (forsPkFromSig P tree leaf indices sig) === key
    let flipped := sig.modify position (· ^^^ 1)
    let fromFlipped := run (forsPkFromSig P tree leaf indices flipped)
    ensure (fromFlipped != key) "a changed signature reaches the key"
    let asked ← oracle.ask ["forspkfromsig", hex P, toString tree, toString leaf, nats indices, hex flipped]
    hex fromFlipped === asked

/-- The FORS key that the verifier reads from any bytes, with any number of indices. -/
def forsKeyFromAnyBytes (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genP
  let tree ← forAll genTree
  let leaf ← forAll genWord
  let indices ← forAll (Gen.list (.linear 0 K) (Gen.nat (.constant 0 (2 ^ A - 1))))
  let openings ← forAll (Gen.nat (.linear 0 K))
  let tail ← forAll (Gen.frequency [(1, pure 0), (1, Gen.nat (.constant 1 ((A + 1) * N - 1)))])
  let sig ← forAllWith hex (genBytesN (openings * (A + 1) * N + tail))
  pure do
    cover 10 "there are more openings than indices" (openings > indices.length)
    cover 10 "there are fewer openings than indices" (openings < indices.length)
    cover 20 "the last opening is short" (tail > 0)
    cover 20 "every opening is whole" (tail = 0)
    hex (run (forsPkFromSig P tree leaf indices sig)) ===
      (← oracle.ask ["forspkfromsig", hex P, toString tree, toString leaf, nats indices, hex sig])

/-! ### The digest -/

def digested (oracle : Oracle) : Property IO := propertyM do
  let R ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let P ← forAllWith hex genP
  let root ← forAllWith hex (Gen.frequency [(4, genHash), (1, genBytes (.linear 0 40))])
  let m ← forAllWith hex (Gen.frequency [(4, genMessage), (1, genBytes (.linear 0 80))])
  pure do
    let (index, indices) := run (digest R P root m)
    ensure (index < 2 ^ LAYERS.sum) "the index is past the hypertree"
    indices.length === K
    ensure (indices.all (· < 2 ^ A)) "an index is past its FORS tree"
    s!"{index}\t{nats indices}" === (← oracle.ask ["digest", hex R, hex P, hex root, hex m])

def positioned (oracle : Oracle) : Property IO := propertyM do
  let index ← forAll (Gen.choice [genNatBits LAYERS.sum, genNatBits (LAYERS.sum + 12)])
  let layer ← forAll genLayer
  pure do
    let (tree, leaf) := position index layer
    s!"{tree}\t{leaf}" === (← oracle.ask ["position", toString index, toString layer])
    if index < 2 ^ LAYERS.sum && layer = 2 then tree === 0

/-! ### Key generation -/

/-- A pruning height that key generation is cheap enough at. -/
def genHeight : Gen Nat :=
  Gen.frequency [(6, Gen.nat (.constant 0 3)), (3, Gen.nat (.constant 4 5)), (1, Gen.nat (.constant 6 7))]

/-- Key generation at any pruning height: the key, the kept nodes and the surrogates, and its cost. -/
def keyGeneration (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex genKeySeed
  let b ← forAll genHeight
  pure do
    cover 5 "one leaf is kept" (b = 0)
    cover 2 "64 leaves or more are kept" (b ≥ 6)
    let ((pk, sk), calls) := runLogged (keygen S b)
    pk === sk.P ++ sk.root
    pk.length === 2 * N
    sk.S === S
    sk.b === b
    sk.prf.length === 32
    sk.surrogates.length === topHeight - b
    sk.kept.length === b + 1
    let python ← oracle.ask ["keygen", hex S, toString b]
    match python.splitOn "\t" with
    | [pythonPk, prf, kept, surrogates] =>
      hex pk === pythonPk
      hex sk.prf === prf
      sameText "the kept nodes" (levelsText sk.kept) kept
      hexList sk.surrogates === surrogates
    | _ => failWith s!"the oracle answered {python.take 200}"
    -- The root is the kept root under the surrogates, as a verifier climbs from the first leaf.
    let keptRoot := (sk.kept.getD b []).getD 0 []
    let path := (List.range b).map fun z => (sk.kept.getD z []).getD 1 []
    let first := (sk.kept.getD 0 []).getD 0 []
    run (climb (treeNode sk.P 2 0) first 0 (path ++ sk.surrogates)) === sk.root
    run (climb (treeNode sk.P 2 0) first 0 path) === keptRoot
    let cost ← oracle.ask ["keygencost", toString b]
    s!"{calls.count}\t{(paddedInputs calls).length}" === cost
    -- The nodes that the signer keeps are the bytes that the model counts.
    toString (sk.kept.flatten.flatten.length + sk.surrogates.flatten.length) ===
      (← oracle.ask ["statebytes", toString b])

/-- `sphincs.keygen` reads the height `b` that it is given, and not the names of the two profiles.

`sphincs.keygen` refuses a `b` that is no profile, so the keys of the other properties are made with the name of the
standard profile set to their `b` for the call.  A body of `keygen` that reads `STANDARD` where it should read `b`
makes the right key at every height so made, and at the standard profile; it shows at the automated profile alone,
whose key takes hours and is made nowhere.  Here each key is made twice, with the name of either profile set to `b`,
and both are the key of the specification. -/
def keygenReadsHeight (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex genKeySeed
  let b ← forAll genHeight
  pure do
    cover 5 "one leaf is kept" (b = 0)
    cover 10 "16 leaves or more are kept" (b ≥ 4)
    let (pk, sk) := run (keygen S b)
    let spec := s!"{hex pk}\t{hex sk.prf}\t{levelsText sk.kept}\t{hexList sk.surrogates}"
    for profile in ["STANDARD", "AUTOMATED"] do
      sameText s!"the key made with {profile} set to {b}" spec
        (← oracle.ask ["keygenas", hex S, toString b, profile])

/-- The two profiles: the height and the limit of each in the specification, in `sphincs.py` and in
`scripts/scheme.py`. -/
def profiles (oracle : Oracle) : Property IO := propertyM do
  pure do
    let heights := s!"{Profile.standard.b} {Profile.automated.b}"
    match (← oracle.ask ["profiles"]).splitOn "\t" with
    | [python, model, limits] =>
      annotate "the heights of sphincs.py, of scripts/scheme.py, and the limits of scripts/scheme.py"
      python === heights
      model === heights
      limits === s!"{Profile.standard.limit} {Profile.automated.limit}"
    | answer => failWith s!"the oracle answered {answer}"

/-- Every constant of the specification that `sphincs.py` defines too, held to it one by one.

The other properties see a constant only where it changes an answer.  The two searches of `sphincs.py` stop at
`sphincs.ATTEMPTS`, which the oracle sets for each call, and a search of `2^31` attempts fails to find a counter with
a chance below `e^(-10^6)`: a signer whose searches stop there makes every signature of the specification that a run
can make. -/
def parameters (oracle : Oracle) : Property IO := propertyM do
  pure do
    let spec : List (String × String) := [
      ("N", toString N), ("K", toString K), ("A", toString A), ("V", toString V), ("W", toString W),
      ("T", toString T), ("MSG_LEN", toString MSG_LEN), ("SIG", toString SIG), ("ATTEMPTS", toString ATTEMPTS),
      ("LAYERS", nats LAYERS), ("STANDARD", toString Profile.standard.b),
      ("AUTOMATED", toString Profile.automated.b), ("TAG", hex TAG), ("CONTEXT", hex CONTEXT), ("FRAME", hex FRAME),
      ("CHAIN", toString CHAIN), ("WOTS_PK", toString WOTS_PK), ("TREE", toString TREE),
      ("FORS_TREE", toString FORS_TREE), ("FORS_ROOTS", toString FORS_ROOTS), ("WOTS_PRF", toString WOTS_PRF),
      ("FORS_PRF", toString FORS_PRF), ("ENCODING", toString ENCODING), ("SURROGATE", toString SURROGATE),
      ("KEYS", toString KEYS)]
    let answer ← oracle.ask ["parameters"]
    let python := (answer.splitOn "\t").filterMap fun pair => match pair.splitOn "=" with
      | [name, value] => some (name, value)
      | _ => none
    (python.map (·.1)) === (spec.map (·.1))
    for (name, value) in spec do
      annotate s!"{name} of the specification is {value}"
      python.lookup name === some value

/-- The first read of key generation at the two profiles: the public parameter `P` and the secret `prf`.

Key generation at `b = 10` takes the specification a minute, and hours at the automated profile, so it is run here to
its first call of the permutation, which is that read.  `sphincs.keygen` is run as it stands, to its first one-time
key: it refuses a `b` that is no profile, and the keys of the other properties are made around that. -/
def keyDerivation (oracle : Oracle) : Property IO := propertyM do
  let S ← forAllWith hex (genBytesN 32)
  let b ← forAll (Gen.frequency [
    (1, pure Profile.standard.b), (1, pure Profile.automated.b), (1, Gen.nat (.constant 0 255))])
  pure do
    let profile := b = Profile.standard.b || b = Profile.automated.b
    cover 15 "the standard profile" (b = Profile.standard.b)
    cover 15 "the automated profile" (b = Profile.automated.b)
    cover 15 "no profile: sphincs.keygen refuses" (!profile)
    let python ← oracle.ask ["derive", hex S, toString b]
    if profile then
      match runToFirstCall (keygen S b) with
      | .error (_, output) =>
        let read := (rateOf output).take (N + 32)
        python === s!"{hex (read.take N)}\t{hex (read.drop N)}"
      | .ok _ => failWith "key generation made no call of the permutation"
    else
      python === "refused"

/-- A seed of another length than 32 bytes: the specification makes a key of it, and `sphincs.keygen` refuses
it.  The specification is run to its first call of the permutation, which reads the seed. -/
def keySeedLengths (oracle : Oracle) : Property IO := propertyM do
  let length ← forAll (Gen.frequency [
    (2, pure 0),
    (3, Gen.element [31, 33]),
    (3, Gen.nat (.constant 1 30)),
    (3, Gen.nat (.constant 34 80))])
  let S ← forAllWith hex (genBytesN length)
  let b ← forAll (Gen.element [Profile.standard.b, Profile.automated.b])
  pure do
    cover 8 "the seed is empty" (length = 0)
    cover 12 "one byte short or long" (length = 31 || length = 33)
    cover 12 "shorter than that" (0 < length && length < 31)
    cover 12 "longer than that" (length > 33)
    match runToFirstCall (keygen S b) with
    | .error _ => pure ()
    | .ok _ => failWith s!"the specification makes no call for a seed of {length} bytes"
    (← oracle.ask ["derive", hex S, toString b]) === "refused"

/-! ### The signer -/

/-- The search of a randomizer, from any start, across the wrap at `2^(8 N)`: `sphincs.randomizer`, stopped at the
same number of attempts. -/
def randomizerSearch (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.frequency [
    (1, pure topHeight), (1, Gen.nat (.constant 0 9)), (4, Gen.nat (.constant 10 (topHeight - 1)))])
  let m ← forAllWith hex genMessage
  let attempts ← forAll (Gen.frequency [(1, Gen.nat (.constant 0 3)), (4, Gen.nat (.linear 0 300))])
  let start ← forAll (Gen.frequency [
    (3, (2 ^ (8 * N) - ·) <$> Gen.nat (.constant 0 4)),
    (2, genNatBits (8 * N)),
    (1, (2 ^ (8 * N) + ·) <$> genNatBits 16)])
  pure do
    let sk : SecretKey := ⟨[], P, [], root, b, [], []⟩
    let (found, calls) := runCounted (randomizer sk m attempts start)
    cover 20 "a randomizer is found" found.isSome
    cover 10 "no randomizer is found" found.isNone
    let python ← oracle.ask ["randomizer", hex P, hex root, toString b, hex m, toString attempts, toString start]
    match found with
    | none =>
      python === "none"
      calls.count === attempts
    | some (R, index, indices) =>
      s!"{hex R}\t{index}\t{nats indices}" === python
      R.length === N
      ensure ((position index 2).2 < 2 ^ b) "the top leaf is not kept"
      (index, indices) === run (digest R P root m)
      let tries := (toNat R + 2 ^ (8 * N) - start % 2 ^ (8 * N)) % 2 ^ (8 * N) + 1
      calls.count === tries
      cover 3 "the search wraps" (toNat R < start % 2 ^ (8 * N))
      cover 5 "the first randomizer is taken" (tries = 1)

/-- The search of a randomizer from a start whose top leaf is at an edge of the kept leaves: the last leaf that a key
keeps, `2^b - 1`, which both searches take at once, or the first that it does not, `2^b`, which both pass.

`the search of a randomizer` draws its start at random, and a top leaf lands on such an edge once in some fifty
thousand tries, so a search that takes the leaf `2^b` too signs as the specification nearly always.  The oracle finds
a start whose top leaf is at an edge, and the specification says which edge it is. -/
def randomizerEdge (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let root ← forAllWith hex genHash
  let m ← forAllWith hex genMessage
  let inside ← forAll Gen.bool
  let from_ ← forAll (genNatBits (8 * N))
  let attempts ← forAll (Gen.frequency [(1, pure 1), (2, Gen.nat (.constant 2 300))])
  pure do
    let top := topHeight
    let answer ← oracle.ask ["edge", hex P, hex root, hex m, toString from_, if inside then "in" else "out"]
    let some start := answer.toNat? | failWith s!"the oracle answered {answer}"
    let leaf := (position (run (digest (be N start) P root m)).1 2).2
    -- The `b` of the edge: the leaf is the last that a key of height `b` keeps, or the first that it does not.
    let edge := (List.range (top + 1)).find? fun b => if inside then leaf + 1 = 2 ^ b else leaf = 2 ^ b && b < top
    let some b := edge | failWith s!"the top leaf {leaf} is at no edge"
    annotate s!"the top leaf is {leaf}, and the key keeps 2^{b} leaves"
    cover 40 "the last leaf kept" inside
    cover 40 "the first leaf not kept" (!inside)
    cover 30 "the edge is at 2^10 or above" (b ≥ Profile.standard.b)
    let sk : SecretKey := ⟨[], P, [], root, b, [], []⟩
    let (found, calls) := runCounted (randomizer sk m attempts start)
    let python ← oracle.ask ["randomizer", hex P, hex root, toString b, hex m, toString attempts, toString start]
    -- The answer of the specification on the left, of `sphincs.randomizer` on the right.
    match found with
    | none =>
      "none" === python
      calls.count === attempts
    | some (R, index, indices) =>
      s!"{hex R}\t{index}\t{nats indices}" === python
      calls.count === (toNat R + 2 ^ (8 * N) - start) % 2 ^ (8 * N) + 1
    if inside then
      (found.map fun (R, _, _) => toNat R) === some start
    else
      ensure (found.all fun (R, _, _) => toNat R != start) s!"the leaf 2^{b} is taken for a key that keeps 2^{b}"
      cover 4 "past the edge, a later randomizer is taken" found.isSome

/-- The randomizer of a signature that `sphincs.py` makes is the one that the first lines of `sign` find.

`sphincs.sign` gives its search the first randomizer, and a signature of the specification takes a minute, so
the two whole signers meet on few signatures, none of which takes the first randomizer.  Here the key keeps most
of the top leaves, and only the randomizer is compared. -/
def signedRandomizer (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.frequency [
    (2, pure topHeight), (2, pure (topHeight - 1)), (1, Gen.nat (.constant (topHeight - 5) (topHeight - 2)))])
  let m ← forAllWith hex genMessage
  pure do
    let sk : SecretKey := ⟨[], P, prf, root, b, [], []⟩
    let start := toNat ((run (keccak256 (prf ++ P ++ FRAME ++ m))).take N)
    let found := run (randomizer sk m ATTEMPTS start)
    let python ← oracle.askBytes ["signedrandomizer", hex P, hex prf, hex root, toString b, hex m]
    found.map (·.1) === some python
    cover 30 "the first randomizer is taken" (toNat python = start)
    cover 15 "a later randomizer is taken" (toNat python ≠ start)

/-- The search inside `sphincs.sign` goes on from 0 after `2^(8 N) - 1`.

`the search of a randomizer` holds the specification to `sphincs.randomizer` from any start, and the first
randomizer of a signature is never that near the wrap.  Here the hash that gives `sphincs.sign` its first
randomizer answers `2^(8 N) - k`. -/
def signedRandomizerWraps (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.nat (.constant 11 15))
  let m ← forAllWith hex genMessage
  let k ← forAll (Gen.nat (.constant 1 4))
  pure do
    let sk : SecretKey := ⟨[], P, prf, root, b, [], []⟩
    let start := 2 ^ (8 * N) - k
    let python ← oracle.askBytes
      ["signedrandomizer", hex P, hex prf, hex root, toString b, hex m, toString start]
    cover 40 "the search goes on from 0" (toNat python < start)
    (run (randomizer sk m ATTEMPTS start)).map (·.1) === some python

/-- The path of the top layer in a signature of `sphincs.py`, at the two profiles.

No key of a profile is generated here, for its time, and the key by hand of the property above has one value for
every node.  The key of this one numbers them: the node of its top tree at height `z` and index `i` is `z` in two
bytes and `i` in sixteen, and a surrogate is `ffff` and its number.  The path of a signature is then the sibling
of the leaf's ancestor at each kept height, and the surrogates after them. -/
def topPath (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.element [Profile.standard.b, Profile.automated.b])
  let m ← forAllWith hex genMessage
  pure do
    let sig ← oracle.askBytes ["signnumbered", hex P, hex prf, hex root, toString b, hex m]
    sig.length === SIG
    let leaf := (position (run (digest (sig.take N) P root m)).1 2).2
    annotate s!"the top leaf is {leaf}"
    cover 25 "the standard profile" (b = Profile.standard.b)
    cover 25 "the automated profile" (b = Profile.automated.b)
    cover 10 "a leaf of the upper half of the top tree" (leaf ≥ 2 ^ (topHeight - 1))
    ensure (leaf < 2 ^ b) s!"the top leaf {leaf} is not one of the 2^{b} kept"
    let siblings := (List.range b).map fun z => be 2 z ++ be (N - 2) ((leaf / 2 ^ z).xor 1)
    let surrogates := (List.range (topHeight - b)).map fun j => [0xFF, 0xFF] ++ be (N - 2) j
    sig.drop (layerStart 2 + 4 + V * N) === (siblings ++ surrogates).flatten

/-- A message of another length is refused by both signers: by the specification before any call of the
permutation, by `sphincs.sign` with `None`.  The key is made by hand and keeps every top leaf. -/
def signLengths (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let length ← forAll (Gen.frequency [
    (2, pure 0),
    (3, Gen.element [MSG_LEN - 1, MSG_LEN + 1]),
    (3, Gen.nat (.constant 1 (MSG_LEN - 2))),
    (3, Gen.nat (.constant (MSG_LEN + 2) 80))])
  let m ← forAllWith hex (genBytesN length)
  pure do
    cover 8 "the message is empty" (length = 0)
    cover 12 "one byte short or long" (length + 1 = MSG_LEN || length = MSG_LEN + 1)
    cover 12 "shorter than that" (0 < length && length + 1 < MSG_LEN)
    cover 12 "longer than that" (length > MSG_LEN + 1)
    let sk : SecretKey := ⟨List.replicate 32 0, P, prf, root, Profile.automated.b, [], []⟩
    match runToFirstCall (sign sk m) with
    | .ok signature => signature === none
    | .error _ => failWith s!"the specification hashes a message of {length} bytes"
    (← oracle.ask ["signlength", hex P, hex prf, hex root, hex m]) === "refused"

/-- The top layer of a signature at the two profiles, where the key's nodes are numbered.

The key is made by hand with `2^b` kept top leaves, and its top leaf is small enough that a short list of
numbered nodes holds every sibling.  This runs the specification's top layer at `b = 10` and `b = 20` and
compares the one-time signature and the path with `sphincs.sign`'s top layer. -/
def topLayer (oracle : Oracle) : Property IO := propertyM do
  let P ← forAllWith hex genHash
  let prf ← forAllWith hex (genBytesN 32)
  let root ← forAllWith hex genHash
  let b ← forAll (Gen.element [Profile.standard.b, Profile.automated.b])
  let leaf ← forAll (Gen.frequency [
    (3, Gen.element [0, 1, 2, 3]),
    (2, if b = Profile.standard.b then Gen.element [2 ^ Profile.standard.b - 1] else Gen.element [7])])
  let lower := (LAYERS.take 2).sum
  let low ← forAll (genNatBits lower)
  let M ← forAllWith hex genHash
  pure do
    let index := leaf * 2 ^ lower + low
    let count := max 8 (leaf + 1)
    let S := List.replicate 32 0
    let kept := (List.range b).map fun z => (List.range count).map fun i => be 2 z ++ be (N - 2) i
    let surrogates := (List.range (LAYERS.getD 2 0 - b)).map fun j => [0xFF, 0xFF] ++ be (N - 2) j
    let sk : SecretKey := ⟨S, P, prf, root, b, kept, surrogates⟩
    let some (sig, root2) := run (signLayer sk index 2 M) | failWith "the specification gave no signature"
    sameText "the top layer and the root" (hex sig ++ "\t" ++ hex root2)
      (← oracle.ask ["signlayernumbered", hex P, hex prf, hex root, toString b, toString index, hex M])
    sig.length === 4 + V * N + LAYERS.getD 2 0 * N
    root2 === root
    cover 25 "the standard profile" (b = Profile.standard.b)
    cover 25 "the automated profile" (b = Profile.automated.b)
    cover 5 "the top leaf is all ones of the standard profile"
      (b = Profile.standard.b && leaf + 1 = 2 ^ b)

/-- One layer of a signature: the one-time signature, the siblings, and the root that the layer above signs. -/
def layerSignature (oracle : Oracle) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 3))
  let b ← forAll (Gen.nat (.constant 0 3))
  let layer ← forAll genLayer
  let low ← forAll (genNatBits 10)
  let top ← forAll (Gen.nat (.constant 0 (2 ^ b - 1)))
  let M ← forAllWith hex genHash
  pure do
    let S := List.replicate 32 seed
    let index := top * 2 ^ 10 + low
    let (_, sk) := run (keygen S b)
    let some (sig, root) := run (signLayer sk index layer M) | failWith "the specification gave no signature"
    let python ← oracle.ask ["signlayer", hex S, toString b, toString index, toString layer, hex M]
    sameText "the signature and the root" (hex sig ++ "\t" ++ hex root) python
    sig.length === 4 + V * N + LAYERS.getD layer 0 * N
    if layer = 2 then root === sk.root
    -- The verifier of the layer reaches the root.
    run (verifyLayer sk.P index layer M sig) === some root

/-- The known answers of `formal/Tests/Spec.lean` for the standard profile are what `sphincs.py` makes today.

The Foundry vectors are generated, and `scripts/check.py` says when they are stale; these are written in a Lean
source, and nothing else reads them again. -/
def leanVectors (oracle : Oracle) : Property IO := propertyM do
  pure do
    let answer ← oracle.ask ["leanvectors"]
    let names := (answer.splitOn "\t").map (·.splitOn "=")
    names.length === 7
    for pair in names do
      match pair with
      | [name, same] =>
        annotate s!"{name} of formal/Tests/Spec.lean"
        same === "1"
      | _ => failWith s!"the oracle answered {answer.take 200}"

/-- A whole signature: the bytes of the Python signer, a signature for the verifier, at the cost of the model. -/
def wholeSignature (oracle : Oracle) (model : String → Nat) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 1))
  let b ← forAll (Gen.nat (.constant 2 5))
  let m ← forAllWith hex genMessage
  pure do
    let S := List.replicate 32 seed
    let (pk, sk) := run (keygen S b)
    let (signature, calls) := runCounted (sign sk m)
    let some sig := signature | failWith "the specification gave no signature"
    sig.length === SIG
    let python ← oracle.askBytes ["sign", hex S, toString b, hex m]
    for ((name, lean), (_, other)) in (partsOf sig).zip (partsOf python) do
      sameText name (hex lean) (hex other)
    sig === python
    run (verify pk m sig) === true
    -- The cost: the searches as they went, the rest as the model says.
    let first := toNat ((run (keccak256 (sk.prf ++ sk.P ++ FRAME ++ m))).take N)
    toString first === (← oracle.ask ["start", hex S, toString b, hex m])
    let tries := (toNat (sig.take N) + 2 ^ (8 * N) - first) % 2 ^ (8 * N) + 1
    let counters := (List.range 3).map fun layer => toNat ((sig.drop (layerStart layer)).take 4)
    annotate s!"{tries} randomizers, the counters {counters}"
    let searches := tries * model "DIGEST" + (counters.map fun c => (c + 1) * model "ENCODING").sum
    let fixed := model "RND" + model "FORS_SIGN" + model "LOWER_TREES" +
      3 * (model "WOTS_DERIVE" + model "TARGET_SUM" * model "STEP")
    calls.count === searches + fixed
    calls.other === 0

/-! ### The verifier -/

/-- What the verifier is given. -/
inductive Subject where
  /-- A signature of the Python signer. -/
  | signed
  /-- A signature with a part of another length. -/
  | lengths (pk m sig : Int)
  /-- Any bytes of the right lengths. -/
  | junk
  /-- A signature with a layer signed again at a digit sum next to the target. -/
  | offSum (layer total : Nat)
  /-- A signature with the last bit of its top path flipped: it reaches a root, and not the key's. -/
  | wrongRoot
  deriving Repr

def genSubject : Gen Subject := do
  let delta := Gen.element [(-1 : Int), 0, 0, 1]
  Gen.frequency [
    (3, pure .signed),
    (2, .lengths <$> delta <*> delta <*> delta),
    (1, pure .junk),
    (2, .offSum <$> genLayer <*> Gen.element [T - 1, T + 1]),
    (2, pure .wrongRoot)]

/-- The verifier on signatures, on parts of other lengths, on any bytes, and on signatures that it refuses at a
digit sum or at the root: the answer of the Python, in no more calls than the model says, and in as many as the
model says where the specification stops. -/
def verified (oracle : Oracle) (model : String → Nat) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 3))
  let b ← forAll (Gen.nat (.constant 0 6))
  let m ← forAllWith hex genMessage
  let subject ← forAll genSubject
  let junk ← forAllWith (fun bytes => hex (bytes.take 40)) (genBytesN SIG)
  let more ← forAllWith hex (genBytesN 3)
  pure do
    let S := List.replicate 32 seed
    let python ← oracle.ask ["keygen", hex S, toString b]
    let some pk := (python.splitOn "\t").head?.bind unhex? | failWith s!"the oracle answered {python.take 200}"
    let signed ← oracle.askBytes ["sign", hex S, toString b, hex m]
    let resize (bytes : List UInt8) (delta : Int) (byte : UInt8) : List UInt8 :=
      if delta < 0 then bytes.dropLast else if delta > 0 then bytes ++ [byte] else bytes
    let (pk, m, sig) ← match subject with
      | .signed => pure (pk, m, signed)
      | .lengths dpk dm dsig =>
        pure (resize pk dpk (more.getD 0 0), resize m dm (more.getD 1 0), resize signed dsig (more.getD 2 0))
      | .junk => pure (pk, m, junk)
      | .offSum layer total =>
        let again ← oracle.askBytes
          ["resign", hex S, toString b, hex m, hex signed, toString layer, toString total]
        pure (pk, m, again)
      | .wrongRoot => pure (pk, m, signed.modify (SIG - 1) (· ^^^ 1))
    let (accepted, calls) := runLogged (verify pk m sig)
    let rightLengths := pk.length = 2 * N && m.length = MSG_LEN && sig.length = SIG
    cover 15 "accepted" accepted
    cover 6 "a part has another length" (!rightLengths)
    cover 8 "refused at a digit sum" (match subject with | .offSum .. => true | _ => false)
    cover 8 "refused at the root alone" (match subject with | .wrongRoot => true | _ => false)
    toString accepted === (← oracle.ask ["verify", hex pk, hex m, hex sig])
    ensure (calls.count ≤ model "VERIFY") s!"the verifier made {calls.count} calls"
    if !rightLengths then
      accepted === false
      calls.count === 0
    if accepted then
      calls.count === model "VERIFY"
      (paddedInputs calls).length === model "VERIFY_CALLS"
    match subject with
    | .signed => accepted === true
    | .offSum layer _ =>
      -- The specification refuses at the digit sum of a layer, before its chains.
      accepted === false
      let passed := (List.range layer).map fun l =>
        model "ENCODING" + model "WOTS_VERIFY_STEPS" * model "STEP" + model "WOTS_PK" + LAYERS.getD l 0 * model "NODE"
      calls.count === model "DIGEST" + model "FORS_VERIFY" + passed.sum + model "ENCODING"
    | .wrongRoot =>
      accepted === false
      calls.count === model "VERIFY"
      (paddedInputs calls).length === model "VERIFY_CALLS"
    | _ => pure ()

/-- Another length for a part: none of it, a byte less, a byte more, some of it, or twice. -/
inductive Resize where
  | empty
  | shorter
  | longer
  | cut (percent : Nat)
  | twice
  deriving Repr

def Resize.of (bytes : List UInt8) : Resize → List UInt8
  | .empty => []
  | .shorter => bytes.dropLast
  | .longer => bytes ++ [0]
  | .cut percent => bytes.take (1 + (bytes.length - 3) * percent / 100)
  | .twice => bytes ++ bytes

def genResize : Gen Resize :=
  Gen.frequency [
    (2, pure .empty), (1, pure .shorter), (1, pure .longer), (1, .cut <$> Gen.nat (.constant 0 100)),
    (1, pure .twice)]

/-- A key, a message or a signature of another length is refused by both verifiers, an empty one too, before
any call: of the permutation by the specification, of Keccak-256 by `sphincs.verify`.  `the verifier, and its cost`
changes the parts of a signed triple by one byte, and one case in three of this one changes more than one part.

The parts are any bytes, and the signature one byte repeated: a failure then has little to shrink. -/
def verifyLengths (oracle : Oracle) : Property IO := propertyM do
  let pk ← forAllWith hex (genBytesN (2 * N))
  let m ← forAllWith hex genMessage
  let sig ← forAllWith (fun bytes => hex (bytes.take 4)) ((List.replicate SIG ·) <$> genByte)
  -- The parts of another length: the key is 1, the message 2, the signature 4.
  let parts ← forAll (Gen.frequency [(2, Gen.element [1, 2, 4]), (1, Gen.element [3, 5, 6, 7])])
  let resizes ← forAll (Gen.list (.singleton 3) genResize)
  pure do
    let resized (i : Nat) (bytes : List UInt8) : List UInt8 :=
      if parts / 2 ^ i % 2 = 1 then (resizes.getD i .empty).of bytes else bytes
    let (pk, m, sig) := (resized 0 pk, resized 1 m, resized 2 sig)
    annotate s!"a key of {pk.length} bytes, a message of {m.length}, a signature of {sig.length}"
    cover 10 "the key alone" (parts = 1)
    cover 10 "the message alone" (parts = 2)
    cover 10 "the signature alone" (parts = 4)
    cover 15 "more than one part" (parts != 1 && parts != 2 && parts != 4)
    cover 15 "a part is empty" (pk.isEmpty || m.isEmpty || sig.isEmpty)
    match runToFirstCall (verify pk m sig) with
    | .ok accepted =>
      accepted === false
      -- The answer of `sphincs.verify`, and its calls of Keccak-256: none, as the specification makes none.
      (← oracle.ask ["verifycalls", hex pk, hex m, hex sig]) === s!"{accepted}\t0"
    | .error _ => failWith "the specification hashes parts of these lengths"

/-- A wrong length returns before hashing, in both the specification and the
Python reference. Each single-field boundary is drawn separately. -/
def verifyLengthTraces (oracle : Oracle) : Property IO := propertyM do
  let pk ← forAllWith hex (genBytesN (2 * N))
  let m ← forAllWith hex genMessage
  let sig ← forAllWith (fun bytes => hex (bytes.take 4)) (genBytesN SIG)
  let variant ← forAll (Gen.element [0, 1, 2, 3, 4, 5])
  pure do
    let (pk, m, sig) := match variant with
      | 0 => (pk.dropLast, m, sig)
      | 1 => (pk ++ [0], m, sig)
      | 2 => (pk, m.dropLast, sig)
      | 3 => (pk, m ++ [0], sig)
      | 4 => (pk, m, sig.dropLast)
      | _ => (pk, m, sig ++ [0])
    cover 5 "a short public key" (variant = 0)
    cover 5 "a long public key" (variant = 1)
    cover 5 "a short message" (variant = 2)
    cover 5 "a long message" (variant = 3)
    cover 5 "a short signature" (variant = 4)
    cover 5 "a long signature" (variant = 5)
    match runToFirstCall (verify pk m sig) with
    | .ok accepted => accepted === false
    | .error _ => failWith "the specification hashes an invalid length"
    let answer ← oracle.ask ["verifytrace", hex pk, hex m, hex sig]
    ensure (answer == "false\t-")
      s!"sphincs.py answered or hashed an invalid length: {answer.take 160}"

/-- A message of another length, with a signature that `sphincs.sign` makes of it when `MSG_LEN` is its length for
the call, as a signer without the check would: `sphincs.verify` answers as the specification, which refuses it
before any call of the permutation.

`a part of another length is refused before any call` gives the verifiers no signature of the message, so a
`sphincs.verify` that does not check the length of the message refuses there too, at the root.  Here the oracle
checks that `sphincs.verify` takes the signature when `MSG_LEN` is the message's length: it is a signature in all
but the length.  The key keeps 16 top leaves or more, so that the search of a randomizer is short. -/
def verifyMessageLengths (oracle : Oracle) : Property IO := propertyM do
  let seed ← forAll (Gen.integral (.constant 0 3))
  let b ← forAll (Gen.nat (.constant 4 6))
  let length ← forAll (Gen.frequency [
    (2, pure 0),
    (3, Gen.element [MSG_LEN - 1, MSG_LEN + 1]),
    (3, Gen.nat (.constant 1 (MSG_LEN - 2))),
    (3, Gen.nat (.constant (MSG_LEN + 2) 80))])
  let m ← forAllWith hex (genBytesN length)
  pure do
    cover 8 "the message is empty" (length = 0)
    cover 12 "one byte short or long" (length + 1 = MSG_LEN || length = MSG_LEN + 1)
    cover 12 "shorter than that" (0 < length && length + 1 < MSG_LEN)
    cover 12 "longer than that" (length > MSG_LEN + 1)
    let answer ← oracle.ask ["signanylength", hex (List.replicate 32 seed), toString b, hex m]
    let (pk, sig, atItsLength, asItStands) ← match answer.splitOn "\t" with
      | [pk, sig, atItsLength, asItStands] =>
        match unhex? pk, unhex? sig with
        | some pk, some sig => pure (pk, sig, atItsLength, asItStands)
        | _, _ => failWith s!"the oracle answered {answer.take 200}"
      | _ => failWith s!"the oracle answered {answer.take 200}"
    annotate s!"a signature of {sig.length} bytes, which sphincs.verify at a MSG_LEN of {length} answers {atItsLength}"
    match runToFirstCall (verify pk m sig) with
    | .ok accepted =>
      accepted === false
      asItStands === toString accepted
    | .error _ => failWith s!"the specification hashes a message of {length} bytes"
    -- What makes the case: the signature is one of the message at its length.
    atItsLength === "true"

end SpecProperty

open SpecProperty in
def main (args : List String) : IO UInt32 := do
  let cases := casesOf args
  let select ← Selection.fromEnv
  let oracle ← Oracle.start "spec"
  -- The numbers of scripts/scheme.py.
  let pairs := ((← oracle.askIO ["model"]).splitOn "\t").filterMap fun pair =>
    match pair.splitOn "=" with
    | [name, value] => value.toNat?.map (name, ·)
    | _ => none
  let names := ["STEP", "NODE", "WOTS_DERIVE", "FORS_TREE_DERIVE", "WOTS_PK", "ENCODING", "DIGEST", "RND", "ROOTS",
    "LEAF", "FORS_SIGN", "FORS_VERIFY", "WOTS_VERIFY_STEPS", "LOWER_TREES", "TARGET_SUM", "VERIFY", "VERIFY_CALLS"]
  for name in names do
    if (pairs.lookup name).isNone then throw (IO.userError s!"scripts/scheme.py has no {name}")
  let model (name : String) : Nat := (pairs.lookup name).getD 0
  let treeCost := model "FORS_TREE_DERIVE" + 2 ^ leanSphincs.Spec.A * model "STEP" +
    (2 ^ leanSphincs.Spec.A - 1) * model "NODE"
  -- A slow property runs one test for every `n` cases.
  let fewOf (cases n : Nat) : Nat := max 2 (cases / n)
  let few (n : Nat) : Nat := fewOf cases n
  -- The number of cases from which a run is asked the share of each kind.  `withCoverFrom` counts the tests of
  -- its own property, so a slow one is asked from the tests it runs at that number of cases.
  let long := 200
  let lengthTrace := (verifyLengthTraces oracle).withTests cases
  let lengthTrace := lengthTrace.withCoverFrom 100
  let lengthTrace := lengthTrace.withShrinkTries 0
  let ok ← checkGroup "spec" [
    ("be writes a number modulo its width", (bigEndian oracle).withTests cases),
    ("toNat reads back what be writes", readsBack.withTests cases),
    ("chunks", (chunked oracle).withTests cases),
    ("an address, its fields at and past their widths", ((address oracle).withTests cases).withCoverFrom long),
    ("the tweakable hash at every length", ((tweakableHash oracle).withTests cases).withCoverFrom long),
    ("the secrets of one SHAKE256 read", ((secretsOf oracle).withTests cases).withCoverFrom long),
    ("a tree of any height, and the climb from each leaf", ((tree oracle).withTests cases).withCoverFrom long),
    ("the climb from any index", ((climbs oracle).withTests cases).withCoverFrom long),
    ("a chain from any step to any step", ((chained oracle).withTests cases).withCoverFrom long),
    ("the digits of what a one-time key signs", (encoded oracle).withTests cases),
    ("a one-time key", (oneTimeKey oracle (model "LEAF")).withTests cases),
    ("the search of a counter", ((counterSearch oracle).withTests cases).withCoverFrom long),
    ("a one-time key whose least counter is 0, 1 or 2",
      (((leastCounter oracle (model "STEP") (model "WOTS_DERIVE") (model "ENCODING")).withTests cases).withCoverFrom
        long).withShrinkTries 200),
    ("a one-time signature, and the key read back from it",
      ((oneTimeSignature oracle (model "STEP") (model "WOTS_DERIVE") (model "ENCODING")).withTests
        (few 2)).withCoverFrom (fewOf long 2)),
    ("the one-time key read from any bytes", ((oneTimeKeyFromAnyBytes oracle).withTests cases).withCoverFrom long),
    ("a FORS signature of one tree or two, and the key read back from it",
      ((forsSignature oracle treeCost).withTests (few 10)).withShrinks 4),
    ("the FORS key read from any bytes", ((forsKeyFromAnyBytes oracle).withTests cases).withCoverFrom long),
    ("the digest of a message", (digested oracle).withTests cases),
    ("the position of an index at a layer", (positioned oracle).withTests cases),
    ("key generation at any pruning height, and its cost",
      (((keyGeneration oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 8),
    ("sphincs.keygen reads b, not the names of the two profiles",
      (((keygenReadsHeight oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinkTries 20),
    ("the parameters of the specification are those of sphincs.py", (parameters oracle).withTests 1),
    ("the two profiles of the specification, of sphincs.py and of scripts/scheme.py",
      (profiles oracle).withTests 1),
    ("the first read of key generation at the two profiles",
      ((keyDerivation oracle).withTests cases).withCoverFrom long),
    ("a seed of another length makes a key in the specification, and sphincs.keygen refuses it",
      ((keySeedLengths oracle).withTests cases).withCoverFrom long),
    ("the search of a randomizer, across the wrap", ((randomizerSearch oracle).withTests cases).withCoverFrom long),
    ("the search of a randomizer at an edge of the kept leaves",
      (((randomizerEdge oracle).withTests cases).withCoverFrom long).withShrinkTries 200),
    ("the randomizer of a signature of sphincs.py", ((signedRandomizer oracle).withTests cases).withCoverFrom 50),
    ("the search inside sphincs.sign, across the wrap",
      (((signedRandomizerWraps oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 20),
    ("the top path of a signature of sphincs.py, at the two profiles",
      (((topPath oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 20),
    ("a message of another length is refused by both signers",
      (((signLengths oracle).withTests cases).withCoverFrom long).withShrinks 20),
    ("the top layer of a signature at the two profiles",
      ((topLayer oracle).withTests (few 10)).withCoverFrom (fewOf long 10)),
    ("one layer of a signature", ((layerSignature oracle).withTests (few 5)).withShrinks 4),
    ("the verifier, and its cost",
      (((verified oracle model).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 4),
    ("a part of another length is refused before any call",
      (((verifyLengths oracle).withTests cases).withCoverFrom long).withShrinks 100),
    ("an invalid length makes Python hash nothing", lengthTrace),
    ("a signature of a message of another length is refused by both verifiers",
      (((verifyMessageLengths oracle).withTests (few 2)).withCoverFrom (fewOf long 2)).withShrinks 20),
    ("the known answers of formal/Tests/Spec.lean are those of sphincs.py", (leanVectors oracle).withTests 1),
    ("a whole signature is the Python signer's, at the cost of the model",
      ((wholeSignature oracle model).withTests (few 50)).withShrinks 0)] select
  pure (if ok then 0 else 1)
