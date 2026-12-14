import Tests.Vectors
import Proof.Generic.OverPermutation
import Proof.Scheme.Basic

/-!
# The hash calls of the scheme, on fixed inputs

Every hash of the scheme for the standard users' key, on `P = 00 01 … 13` and `S = 80 81 … 9f`: the
four SHAKE256 derivations (74-byte inputs `P ‖ ADRS ‖ S`, `T ‖ ADRS ‖ S` for the key
derivation), the tweakable hashes of every address type, the two Keccak-256 inputs without an address
and the fields of the digest. `ADRS` is
`layer (1) ‖ tree (8) ‖ type (1) ‖ key pair (4) ‖ word2 (4) ‖ word3 (4)`, big-endian, written
`A(layer, tree, type, key pair, word2, word3)`. The expected values are computed outside Lean:
SHAKE256 by Python's `hashlib.shake_256`, Keccak-256 by a second implementation.
-/

namespace Tests.Derivations

open leanSphincs leanSphincs.Keccak

/-- The standard users' key. -/
local instance : Params := standardUsersKey

/-- `P`, bytes `00 01 … 13`. -/
def parameter : PublicParameter :=
  BitVec.ofNat _ ((ramp 20).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- `S`, bytes `80 81 … 9f`. -/
def seed : MasterSeed :=
  BitVec.ofNat 256 (((ramp 32).map (· + 0x80)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The middle layer: layer 1 in an address. -/
def middle : Layer := ⟨1, by decide⟩

def tree : TreeIndex := ⟨0x123456, by decide⟩

def keypair : LeafIndex := ⟨5, by decide⟩

/-- The instance of key pair 5 of tree `0x123456` of the bottom layer. -/
def index : Index := ⟨0x123456 * 32 + 5, by decide⟩

def forsTree : FTree := ⟨3, by decide⟩

/-! ## A WOTS+C key: `P ‖ A(1, 0x123456, 5, 5, 0, 0) ‖ S`, read to 800 bytes -/

def otsInput : HashInput := keygenHashInput parameter (.ots middle tree keypair) seed

#guard otsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121301000000000012345605000000050000000000000000808182838485" ++
    "868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .chains = 800 ∧ ShakeRead.blocks .chains = 6

def otsOutput : List UInt8 := (shake256 otsInput 800).toList

#guard otsOutput.take 40 = hex "d3f5fcb8c8a7fa209f3c78b2c8724168c3185c101eee0de36574138b599ea230f58125499fb20692"

-- The start of chain `c` is bytes `20 c … 20 c + 19`: chains 0, 3 and 39.
#guard [0, 3, 39].all fun c ↦
  bytesLE hashBytes (secretOf c (Rpm.shakeReading otsOutput)) = (otsOutput.drop (20 * c)).take 20

#guard (otsOutput.drop 60).take 20 = hex "8b1b326281f498b0b353dafdbaa297a38d6a3dbe"

#guard (otsOutput.drop 780).take 20 = hex "01f19c5c6f51321adf293bb986ed434c0adad457"

/-! ## A FORS tree: `P ‖ A(0, 0x123456, 6, 5, 0, 3 · 1024) ‖ S`, read to 20,480 bytes -/

def forsInput : HashInput := keygenHashInput parameter (.fors index forsTree) seed

#guard forsInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121300000000000012345606000000050000000000000c00808182838485" ++
    "868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .leaves = 20480 ∧ ShakeRead.blocks .leaves = 151

def forsOutput : List UInt8 := (shake256 forsInput 20480).toList

#guard forsOutput.take 40 = hex "7e15d865173028f23d8c546160c41aaf54d80e3c2778298cdc242bdeed4eee7b0140eabb9edba09b"

-- The secret of leaf `j` is bytes `20 j … 20 j + 19`: leaves 0, 7 and 1023.
#guard [0, 7, 1023].all fun j ↦
  bytesLE hashBytes (secretOf j (Rpm.shakeReading forsOutput)) = (forsOutput.drop (20 * j)).take 20

#guard (forsOutput.drop 20460).take 20 = hex "bd35b81600e453917e6f72ee7b7310a5fc99becd"

/-! ## The key derivation: `T ‖ A(0, 0, 9, 0, 0, 0) ‖ S`, read to 52 bytes -/

def keysInput : HashInput := keygenHashInput keyTag .keys seed

#guard keysInput = hex (
    "6c65616e535048494e435300000000000000000a00000000000000000009000000000000000000000000808182838485" ++
    "868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .keys = 52 ∧ ShakeRead.blocks .keys = 1

def keysOutput : List UInt8 := (shake256 keysInput 52).toList

#guard keysOutput = hex (
    "4b63438300850703518aa350eae47e8f786ec3f688f06ece5d103c156af8b2c5ad6c676de958f253ac020d1a4927b9d1" ++
    "ee5a51d8")

-- `P` is bytes 0 to 19 and `SK.prf` bytes 20 to 51.
#guard bytesLE hashBytes (keyParameter (Rpm.shakeReading keysOutput)) = keysOutput.take 20

#guard bytesLE 32 (keyPrf (Rpm.shakeReading keysOutput)) = keysOutput.drop 20

/-! ## The surrogates: `P ‖ A(2, 0, 8, 0, 0, 0) ‖ S`, read to 200 bytes -/

def surrogatesInput : HashInput := keygenHashInput parameter .surrogates seed

#guard surrogatesInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121302000000000000000008000000000000000000000000808182838485" ++
    "868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")

#guard ShakeRead.bytes .surrogates = 200 ∧ ShakeRead.blocks .surrogates = 2

def surrogatesOutput : List UInt8 := (shake256 surrogatesInput 200).toList

#guard surrogatesOutput.take 40 = hex "d5a90f605e7c3705dc273a499ec49a3600d0520ac1aa70cfad1c5194ffe779ac3ef48259a69b8200"

-- The surrogate at level `10 + j` is bytes `20 j … 20 j + 19`: levels 10 and 19.
#guard (surrogatesOutput.take 20) = hex "d5a90f605e7c3705dc273a499ec49a3600d0520a"

#guard (surrogatesOutput.drop 180).take 20 = hex "1bb4ef610c4d01110824f636e041500c34b0ffc9"

/-! ## A chain step: `Keccak256(P ‖ A(1, 0x123456, 0, 5, 3, 7) ‖ x)`, 62 bytes -/

/-- The value the step hashes, bytes `20 21 … 33`. -/
def stepValue : Digest :=
  BitVec.ofNat _ (((ramp 20).map (· + 0x20)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- Step 7 (`WOTS_HASH = 0`, `word3 = 7`) of chain 3 (`word2 = 3`) of the WOTS+C key above. -/
def stepInput : HashInput :=
  tweakableHashInput parameter (.chain middle tree keypair ⟨3, by decide⟩ ⟨7, by decide⟩)
    (bytesLE hashBytes stepValue)

#guard stepInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121301000000000012345600000000050000000300000007202122232425" ++
    "262728292a2b2c2d2e2f30313233")

#guard stepInput.length = 62

-- The step's result is the first 20 bytes of the digest.
#guard digestBytes (keccak256 stepInput) =
  hex "de3af0239c3f5258107102a35fb2ab5042e4213d93750d1f72ccef100a94720f"

#guard (digestBytes (keccak256 stepInput)).take 20 =
  hex "de3af0239c3f5258107102a35fb2ab5042e4213d"

/-! ## The message's context and the two inputs without an address -/

#guard messageContext = "leanSPHINCS:160-v1".toUTF8.toList

#guard messageContext = hex
    "6c65616e535048494e43533a3136302d7631"

#guard messageContext.length = 18 ∧ messageContext.take 11 = seedTag

/-- The root, bytes `20 21 … 33`. -/
def root : Digest :=
  BitVec.ofNat _ (((ramp 20).map (· + 0x20)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The randomizer `R`, bytes `40 41 … 53` (the most significant first). -/
def randomness : Randomness :=
  BitVec.ofNat _ (((ramp 20).map (· + 0x40)).foldl (fun acc b ↦ 256 * acc + b.toNat) 0)

/-- `SK.prf`, bytes `60 61 … 7f`. -/
def prf : HashOutput :=
  BitVec.ofNat _ (((ramp 32).map (· + 0x60)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- The message, bytes `a0 a1 … c7`. -/
def message : Message :=
  BitVec.ofNat _ (((ramp 40).map (· + 0xa0)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

-- `M′ = 00 ‖ 12 ‖ ctx ‖ m`, 60 bytes.
#guard framedMessage message = hex (
    "00126c65616e535048494e43533a3136302d7631a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babb" ++
    "bcbdbebfc0c1c2c3c4c5c6c7")

-- The digest's input `R ‖ P ‖ root ‖ M′`: 120 bytes, one block, the message from byte 80.
def digestInput : HashInput := messageDigestInput parameter root message randomness

#guard digestInput = hex (
    "404142434445464748494a4b4c4d4e4f50515253000102030405060708090a0b0c0d0e0f101112132021222324252627" ++
    "28292a2b2c2d2e2f3031323300126c65616e535048494e43533a3136302d7631a0a1a2a3a4a5a6a7a8a9aaabacadaeaf" ++
    "b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7")

#guard digestInput.length = 120 ∧ digestInput.drop 80 = bytesLE 40 message

-- The randomizer's input `SK.prf ‖ P ‖ M′`: 112 bytes, one block.
def randomizerInput : HashInput := randomizerHashInput prf parameter message

#guard randomizerInput = hex (
    "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f000102030405060708090a0b0c0d0e0f" ++
    "1011121300126c65616e535048494e43533a3136302d7631a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7" ++
    "b8b9babbbcbdbebfc0c1c2c3c4c5c6c7")

#guard randomizerInput.length = 112

-- Their Keccak-256 digests; `R0` is the first 20 bytes of the second.
#guard digestBytes (keccak256 digestInput) =
  hex "904acdeaf1d1f90929ffac9683c71399ab9d4f18dd9c19cad18669fb527bee2d"

#guard digestBytes (keccak256 randomizerInput) =
  hex "afbddefcf2ad06f8abd15fc870fd60f5ba8d09c427433cc0055095b34c3a110f"

/-! ## The other tweakable hashes

The result of each is the first 20 bytes of the Keccak-256 digest of its input. -/

/-- The result of a tweakable hash on an input. -/
def th (input : HashInput) : List UInt8 := (digestBytes (keccak256 input)).take 20

/-- The hash value whose 20 bytes all equal `i`. -/
def constant (i : ℕ) : Digest :=
  BitVec.ofNat _ ((List.replicate 20 i).foldr (fun b acc ↦ b + 256 * acc) 0)

/-- The hash value with bytes `40 41 … 53`. -/
def right : Digest :=
  BitVec.ofNat _ (((ramp 20).map (· + 0x40)).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

-- `WOTS_PK = 1`, the WOTS+C public key: `P ‖ A(1, 0x123456, 1, 5, 0, 0) ‖ 00^20 ‖ 01^20 ‖ … ‖ 27^20`,
-- 842 bytes (chain end `i` is 20 bytes equal to `i`).
def leafInput : HashInput :=
  tweakableHashInput parameter (.leaf middle tree keypair)
    (Concrete.leafPayload fun c ↦ constant c.val)

#guard leafInput =
  hex "000102030405060708090a0b0c0d0e0f1011121301000000000012345601000000050000000000000000" ++
    (List.range 40).flatMap fun i ↦ List.replicate 20 i.toUInt8

#guard leafInput.length = 842

#guard th leafInput = hex "85cbe803c27e3ffdb8b6fc3e51bbf20ac93031cc"

-- `TREE = 2`, the node of level 3 and index 5: `P ‖ A(1, 0x123456, 2, 0, 3, 5) ‖ left ‖ right`,
-- 82 bytes, with `left = 20 21 … 33` and `right = 40 41 … 53`.
def nodeInput : HashInput :=
  tweakableHashInput parameter (.node middle tree 3 5) (Concrete.nodePayload stepValue right)

#guard nodeInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121301000000000012345602000000000000000300000005202122232425" ++
    "262728292a2b2c2d2e2f30313233404142434445464748494a4b4c4d4e4f50515253")

#guard th nodeInput = hex "967449cd71ec500c6e61b6031bb9e9c0b7641d49"

-- `FORS_TREE = 3`, leaf 7 of FORS tree 3: `P ‖ A(0, 0x123456, 3, 5, 0, 1024 · 3 + 7) ‖ secret`,
-- 62 bytes, with `secret = 20 21 … 33`.
def forsLeafInput : HashInput :=
  tweakableHashInput parameter (.forsLeaf index forsTree ⟨7, by decide⟩)
    (bytesLE hashBytes stepValue)

#guard forsLeafInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121300000000000012345603000000050000000000000c07202122232425" ++
    "262728292a2b2c2d2e2f30313233")

#guard th forsLeafInput = hex "711a4195a41748f6ea55077770c48a2faed4ea0c"

-- `FORS_TREE = 3`, node 1 at height 2 of FORS tree 3:
-- `P ‖ A(0, 0x123456, 3, 5, 2, 2^8 · 3 + 1) ‖ left ‖ right`, 82 bytes.
def forsNodeInput : HashInput :=
  tweakableHashInput parameter (.forsNode index forsTree ⟨1, by decide⟩ ⟨1, by decide⟩)
    (Concrete.nodePayload stepValue right)

#guard forsNodeInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121300000000000012345603000000050000000200000301202122232425" ++
    "262728292a2b2c2d2e2f30313233404142434445464748494a4b4c4d4e4f50515253")

#guard th forsNodeInput = hex "d5ebefc044db67613202edc49f1e6d22466e60de"

-- `FORS_ROOTS = 4`, the FORS key: `P ‖ A(0, 0x123456, 4, 5, 0, 0) ‖ 00^20 ‖ 01^20 ‖ … ‖ 10^20`,
-- 382 bytes (root `i` is 20 bytes equal to `i`).
def forsKeyInput : HashInput :=
  tweakableHashInput parameter (.forsRoots index) (Concrete.rootsPayload fun κ ↦ constant κ.val)

#guard forsKeyInput =
  hex "000102030405060708090a0b0c0d0e0f1011121300000000000012345604000000050000000000000000" ++
    (List.range 17).flatMap fun i ↦ List.replicate 20 i.toUInt8

#guard forsKeyInput.length = 382

#guard th forsKeyInput = hex "605510f37474a346a7c5cb728a3542baa5cd8873"

/-! ## The WOTS+C digits -/

/-- A Keccak-256 digest as the scheme reads it. -/
def reading (input : HashInput) : HashOutput :=
  Rpm.keccakReading (Digest256.toBytes (keccak256 input))

-- `WOTS_ENC = 7`: `P ‖ A(1, 0x123456, 7, 5, 0, 0) ‖ M ‖ 01020304`, 66 bytes, with `M = 20 21 … 33`
-- and the counter `0x01020304`.
def encodingInput : HashInput :=
  tweakableHashInput parameter (.encoding middle tree keypair)
    (bytesLE hashBytes stepValue ++ bytesBE 4 (0x01020304 : Counter))

#guard encodingInput = hex (
    "000102030405060708090a0b0c0d0e0f1011121301000000000012345607000000050000000000000000202122232425" ++
    "262728292a2b2c2d2e2f3031323301020304")

#guard digestBytes (keccak256 encodingInput) =
  hex "fa797b35a6651d047c366649ecbb9bc1bf06eb2d7ba0996f65f1d0677da356cb"

-- The 40 digits are the first 40 hexadecimal digits of the digest. Their sum is 318, not the target
-- 375: this counter does not encode `M`.
def encodingDigits : List ℕ :=
  (List.ofFn (TargetSum.outputEncoding (reading encodingInput))).map (·.val)

#guard encodingDigits =
  [15, 10, 7, 9, 7, 11, 3, 5, 10, 6, 6, 5, 1, 13, 0, 4, 7, 12, 3, 6, 6, 6, 4, 9, 14, 12, 11, 11, 9, 11, 12, 1, 11, 15, 0, 6, 14, 11, 2, 13]

#guard encodingDigits.sum = 318

/-! ## The fields of the digest -/

/-- The digest of `digestInput`: the first 27 bytes of its Keccak-256 digest,
`904acdeaf1d1f90929ffac9683c71399ab9d4f18dd9c 19cad186 69`. -/
def digest : MessageDigest := truncateMessageDigest fun _ ↦ reading digestInput

-- The 17 FORS leaf indices: 10 bits each of the first 22 bytes, most significant bit first.
#guard (List.ofFn (Concrete.digestLeaves digest)).map (·.val) =
  [577, 172, 890, 753, 839, 912, 586, 511, 690, 360, 241, 787, 614, 697, 851, 792, 886]

-- The tree of the bottom layer is bytes 22 to 25, `0x19cad186 mod 2^25`; its leaf is byte 26,
-- `0x69 mod 2^5`.
#guard Concrete.digestTree digest = 0x1cad186

#guard Concrete.digestKeypair digest = 9

#guard (Concrete.digestIndex digest).val = 0x1cad186 * 32 + 9

end Tests.Derivations
