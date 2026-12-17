module

public import Proof.Quantum.Games.Public
public import Proof.Spec.Codec
public import Proof.Scheme.Bytes

@[expose] public section

/-! # The QROM answers as the scheme's bytes

`romHashes enc H X` reads the XOR registers of the two random functions as bytes: Keccak-256 is
the 32 bytes of the 256-bit answer `H`, SHAKE256 read to `l` bytes is the first `l` of the 20,480
bytes of the answer `X`. Byte `i` of either answer holds the register coordinates `8 i, …, 8 i + 7`,
least significant bit first (`testBit_keccak256`, `testBit_shake256`); in numbers it is
`⌊z / 2^(8 i)⌋ mod 256` for `z` the register read as a little-endian number
(`bytesLE_eq_ofFn_shift`). Every SHAKE256 read is a prefix of the full answer and of every longer
read (`shake256_eq_take_full`, `shake256_prefix`).

The two functions of the proofs (`romKeccak`, `romShake`: the full answers as `HashOutput` and
`ShakeOutput`) agree with these hashes in the sense of `Spec.HashesAgree` (`hashesAgree_rom`), so
the bridges of `Proof/Spec` apply to the QROM honest game. -/

namespace leanSphincs.Quantum.Codec

open leanSphincs.Spec QuantumBridge _root_.Quantum.Qrom QuantumGame

/-! ### Little-endian bytes -/

theorem bytesLE_eq_ofFn_shift (n : ℕ) (v : BitVec (8 * n)) :
    bytesLE n v = List.ofFn fun i : Fin n ↦ UInt8.ofNat (v.toNat >>> (8 * i.val)) := by
  simp only [bytesLE]
  congr 1

theorem length_bytesLE (n : ℕ) (v : BitVec (8 * n)) : (bytesLE n v).length = n := by
  simp [bytesLE]

theorem testBit_bytesLE {n : ℕ} (v : BitVec (8 * n)) {i j : ℕ} (hi : i < n) (hj : j < 8) :
    ((bytesLE n v).getD i 0).toNat.testBit j = v.getLsbD (8 * i + j) := by
  have hl : i < (bytesLE n v).length := by rw [length_bytesLE]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [bytesLE, List.getElem_ofFn]
  show (BitVec.extractLsb' (8 * i) 8 v).toNat.testBit j = _
  rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
  simp [hj]

theorem bytesLE_cast {n m : ℕ} (h : n = m) (v : BitVec (8 * n)) :
    bytesLE m (v.cast (congrArg (8 * ·) h)) = bytesLE n v := by
  subst h
  simp

/-! ### The two hashes of the QROM -/

variable {D : Type} (enc : Bytes → D) (H : D → DigestResponse) (X : D → ExpansionResponse)

theorem keccak256_romHashes (x : Bytes) :
    (romHashes enc H X).keccak256 x = bytesLE 32 ((bitsEquiv 256).symm (H (enc x))) := rfl

theorem shake256_romHashes (x : Bytes) (l : ℕ) :
    (romHashes enc H X).shake256 x l =
      (bytesLE 20480 ((bitsEquiv (8 * 20480)).symm (X (enc x)))).take l := rfl

theorem length_keccak256 (x : Bytes) : ((romHashes enc H X).keccak256 x).length = 32 :=
  length_bytesLE _ _

theorem length_shake256 (x : Bytes) (l : ℕ) :
    ((romHashes enc H X).shake256 x l).length = min l 20480 := by
  rw [shake256_romHashes, List.length_take, length_bytesLE]

/-- Bit `j` of Keccak-256 byte `i` is coordinate `8 i + j` of the digest register. -/
theorem testBit_keccak256 (x : Bytes) {i j : ℕ} (hi : i < 32) (hj : j < 8) :
    (((romHashes enc H X).keccak256 x).getD i 0).toNat.testBit j =
      decide (H (enc x) ⟨8 * i + j, by omega⟩ = 1) := by
  rw [keccak256_romHashes, testBit_bytesLE _ hi hj, getLsbD_bitsEquiv_symm]

/-- Bit `j` of SHAKE256 byte `i` (a byte that the read reaches) is coordinate `8 i + j` of the
expansion register. -/
theorem testBit_shake256 (x : Bytes) (l : ℕ) {i j : ℕ} (hil : i < l) (hi : i < 20480)
    (hj : j < 8) :
    (((romHashes enc H X).shake256 x l).getD i 0).toNat.testBit j =
      decide (X (enc x) ⟨8 * i + j, by omega⟩ = 1) := by
  rw [shake256_romHashes, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hil,
    ← List.getD_eq_getElem?_getD, testBit_bytesLE _ hi hj, getLsbD_bitsEquiv_symm]

/-- A full read is all 20,480 bytes of the answer. -/
theorem shake256_full (x : Bytes) :
    (romHashes enc H X).shake256 x 20480 =
      bytesLE 20480 ((bitsEquiv (8 * 20480)).symm (X (enc x))) := by
  rw [shake256_romHashes, List.take_of_length_le (le_of_eq (length_bytesLE _ _))]

/-- Every read is a prefix of the full answer. -/
theorem shake256_eq_take_full (x : Bytes) (l : ℕ) :
    (romHashes enc H X).shake256 x l = ((romHashes enc H X).shake256 x 20480).take l := by
  rw [shake256_full, shake256_romHashes]

/-- A shorter read is a prefix of a longer one. -/
theorem shake256_take (x : Bytes) (l l' : ℕ) :
    ((romHashes enc H X).shake256 x l').take l = (romHashes enc H X).shake256 x (min l l') := by
  simp only [shake256_romHashes, List.take_take]

theorem shake256_prefix (x : Bytes) {l l' : ℕ} (h : l ≤ l') :
    (romHashes enc H X).shake256 x l <+: (romHashes enc H X).shake256 x l' := by
  rw [← Nat.min_eq_left h, ← shake256_take]
  exact List.take_prefix _ _

/-! ### The two functions of the proofs -/

theorem shakeBytes_eq (p : Profile) : @shakeBytes p.params = 20480 := by
  cases p <;> rfl

theorem shakeOutputBits_eq (p : Profile) : @shakeOutputBits p.params = 8 * 20480 := by
  cases p <;> rfl

/-- Keccak-256 of the proofs: the digest register read as a 256-bit vector. -/
def romKeccak : QueryImpl HashSpec Id := fun x ↦ (bitsEquiv 256).symm (H (enc x))

/-- SHAKE256 of the proofs: the full expansion register read as a `ShakeOutput`. -/
def romShake (p : Profile) : HashInput → @ShakeOutput p.params := fun x ↦
  ((bitsEquiv (8 * 20480)).symm (X (enc x))).cast (shakeOutputBits_eq p).symm

theorem bytesLE_romKeccak (x : Bytes) :
    bytesLE 32 (romKeccak enc H x) = (romHashes enc H X).keccak256 x := rfl

theorem bytesLE_romShake (p : Profile) (x : Bytes) :
    bytesLE (@shakeBytes p.params) (romShake enc X p x) = (romHashes enc H X).shake256 x 20480 :=
  (bytesLE_cast (shakeBytes_eq p).symm _).trans (shake256_full enc H X x).symm

/-- The QROM hashes agree with the two functions of the proofs. -/
theorem hashesAgree_rom (p : Profile) :
    @HashesAgree p.params (romHashes enc H X) (romKeccak enc H) (romShake enc X p) :=
  ⟨fun _ ↦ rfl, fun x l _ ↦ by
    rw [bytesLE_romShake enc H, shake256_eq_take_full]⟩

end leanSphincs.Quantum.Codec

end
