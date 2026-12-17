module

public import Proof.Quantum.Compat.Oracles
public import Proof.Quantum.Sponge.Addressed
public import Proof.Spec.LiftSpec

@[expose] public section

namespace leanSphincs.QuantumBridge

open Quantum Quantum.Sponge Quantum.Qrom Model
open Keccak (littleEndianLane absorbBlockWith absorbWith padBlock padFirst wordBytes digestBytes)
open scoped ENNReal

theorem keccakStateEquiv_fst (s : KeccakState) (j : Fin 1088) :
    (keccakStateEquiv s).1 j =
      bitOf ((Keccak.lane s (j / 64)).toBitVec.getLsbD (j % 64)) :=
  rfl

theorem keccakStateEquiv_zero : keccakStateEquiv (Vector.replicate 25 0) = (0, 0) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]
  · simp [keccakStateEquiv, Keccak.lane, Vector.getElem?_replicate,
      show 17 + (j : ℕ) / 64 < 25 by omega, laneEquiv_zero]

/-- A permutation of the Keccak state, transported to `X × Z`. -/
def spongeView (π : Equiv.Perm KeccakState) : Equiv.Perm (X × Z) :=
  keccakStateEquiv.permCongr π

/-! ## Blocks -/

/-- A block of bytes as a rate: bit `j` is bit `j % 64` of the little-endian lane `j / 64`. -/
def blockOf (block : List UInt8) : X :=
  fun j ↦ laneEquiv (littleEndianLane block (j / 64)) ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩

/-- XOR of a block into the rate lanes is addition into the rate. -/
theorem keccakStateEquiv_xorBlock (s : KeccakState) (block : List UInt8) :
    keccakStateEquiv (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      ((keccakStateEquiv s).1 + blockOf block, (keccakStateEquiv s).2) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega)]
    split_ifs with h
    · rw [laneEquiv_xor]
      rfl
    · exfalso
      simp only [not_lt] at h
      omega
  · change laneEquiv (Keccak.lane (Vector.ofFn _) (17 + j / 64)) _ = _
    rw [lane_ofFn _ _ (by omega)]
    split_ifs with h
    · exfalso
      simp only at h
      omega
    · rfl

/-- One absorbed block of Keccak is one sponge step. -/
theorem keccakStateEquiv_absorbBlockWith (π : Equiv.Perm KeccakState) (s : KeccakState)
    (block : List UInt8) :
    keccakStateEquiv (absorbBlockWith (m := Id) (fun s ↦ pure (π s)) s block) =
      absorbStep (spongeView π) (keccakStateEquiv s) (blockOf block) := by
  rw [absorbStep, spongeView, Equiv.permCongr_apply, ← keccakStateEquiv_xorBlock,
    Equiv.symm_apply_apply]
  rfl

/-- The byte blocks `absorbWith n` absorbs: `n` whole blocks, then the padded rest. -/
def blockBytes : ℕ → List UInt8 → List (List UInt8)
  | 0, data => [padBlock padFirst data]
  | n + 1, data => data.take Keccak.rate ::
      blockBytes n (data.drop Keccak.rate)

/-- **The sponge blocks of a hash input**: whole blocks of 136 bytes, then the last one padded with
`0x01 … 0x80`, each as a rate. -/
def blocks (input : List UInt8) : List X :=
  (blockBytes (input.length / Keccak.rate) input).map blockOf

theorem length_blockBytes (n : ℕ) (data : List UInt8) : (blockBytes n data).length = n + 1 := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp [blockBytes, ih]

theorem length_blocks (input : List UInt8) : (blocks input).length = input.length / 136 + 1 := by
  simp [blocks, length_blockBytes, Keccak.rate]

theorem keccakStateEquiv_absorbWith (π : Equiv.Perm KeccakState) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8),
      keccakStateEquiv (absorbWith (m := Id) (fun s ↦ pure (π s)) padFirst n s data) =
        ((blockBytes n data).map blockOf).foldl (absorbStep (spongeView π)) (keccakStateEquiv s)
  | 0, s, data => keccakStateEquiv_absorbBlockWith π s (padBlock padFirst data)
  | n + 1, s, data => by
    rw [blockBytes, List.map_cons, List.foldl_cons, ← keccakStateEquiv_absorbBlockWith,
      ← keccakStateEquiv_absorbWith π n]
    rfl

/-- **The hash output of a rate**: its first 256 bits, as `Spec.hashesOf` reads its digest bytes. -/
def out256 (x : X) : BitVec 256 :=
  (bitsEquiv 256).symm fun j ↦ x (Fin.castAdd 832 j)

theorem getLsbD_out256 (x : X) (j : ℕ) (hj : j < 256) :
    (out256 x).getLsbD j = decide (x ⟨j, by omega⟩ = 1) :=
  getLsbD_bitsEquiv_symm 256 _ j hj

theorem wordBytes_foldr (w : UInt64) (acc : ℕ) :
    (wordBytes w).foldr (fun b acc ↦ b.toNat + 256 * acc) acc = w.toNat + 2 ^ 64 * acc := by
  have hw := w.toNat_lt
  rw [wordBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem digestBytes_foldr (a b c d : UInt64) :
    (digestBytes #v[a, b, c, d]).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      2 ^ 64 * (2 ^ 64 * (2 ^ 64 * d.toNat + c.toNat) + b.toNat) + a.toNat := by
  simp only [digestBytes, show (#v[a, b, c, d] : Vector UInt64 4).toList = [a, b, c, d] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_append, wordBytes_foldr]
  ring

theorem digest_output_eq (s : KeccakState) :
    BitVec.ofNat 256 ((digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
      Keccak.lane s 3]).foldr (fun b acc ↦ b.toNat + 256 * acc) 0) = out256 (keccakStateEquiv s).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [digestBytes_foldr, BitVec.getLsbD_ofNat, getLsbD_out256 _ j hj, keccakStateEquiv_fst]
  simp only [hj, decide_true, Bool.true_and, bitOf_eq_one_iff, Bool.decide_eq_true]
  have h64 : ∀ w : UInt64, w.toNat < 2 ^ 64 := fun w ↦ w.toNat_lt
  rw [Nat.testBit_two_pow_mul_add _ (h64 _)]
  split_ifs with h0
  · rw [show j / 64 = 0 by omega, show j % 64 = j by omega]
    rfl
  rw [Nat.testBit_two_pow_mul_add _ (h64 _)]
  split_ifs with h1
  · rw [show j / 64 = 1 by omega, show j % 64 = j - 64 by omega]
    rfl
  rw [Nat.testBit_two_pow_mul_add _ (h64 _)]
  split_ifs with h2
  · rw [show j / 64 = 2 by omega, show j % 64 = j - 64 - 64 by omega]
    rfl
  · rw [show j / 64 = 3 by omega, show j % 64 = j - 64 - 64 - 64 by omega]
    rfl


/-- The byte-output Keccak used by the executable signature scheme at a fixed permutation. -/
def hashBits (σ : Equiv.Perm KeccakState) (input : Spec.Bytes) : BitVec 256 :=
  BitVec.ofNat 256 ((Id.run ((Spec.hashesOf σ).keccak256 input)).foldr
    (fun b acc ↦ b.toNat + 256 * acc) 0)

theorem hashBits_eq_spongeHash (σ : Equiv.Perm KeccakState) (input : Spec.Bytes) :
    hashBits σ input = out256 (spongeHash (spongeView σ) (blocks input)) := by
  let s := absorbWith (m := Id) (fun s ↦ pure (σ s)) padFirst (input.length / Keccak.rate)
    (Vector.replicate 25 0) input
  refine (digest_output_eq s).trans ?_
  unfold s
  rw [keccakStateEquiv_absorbWith, keccakStateEquiv_zero]
  rfl

theorem truncate_out256 (x : KeccakRate) :
    bitsEquiv 160 ((out256 x).extractLsb' 0 160) = truncate160 x := by
  rw [← Equiv.eq_symm_apply]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_bitsEquiv_symm _ _ j hj, BitVec.getLsbD_extractLsb', getLsbD_out256 _ _ (by omega)]
  simp [hj, truncate160]
  rfl

universe u

/-- One addressed 20-byte input under the scheme's actual byte padding. A target is fixed
before the public permutation is sampled; the payload may depend on the entire interaction. -/
theorem addressed_bytes_preimage_le {L : LocalSig.{u, 0}} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (x : QuantumComp L (qrpmSpec (X × Z)) W A)
    {q : ℕ} (hx : x.IsTotalQueryBound q) (hq : q ≤ 2 ^ 65) (ρ : SubState A)
    (p : Vector UInt8 20) (a : Vector UInt8 22) (payload : (Σ u, W u) → Vector UInt8 20)
    (target : BitVec 160) :
    qrpmEvalDistMap I x ρ (fun φ leaf ↦ decide
      ((hashBits (keccakStateEquiv.symm.permCongr φ)
        (p.toList ++ a.toList ++ (payload leaf).toList)).extractLsb' 0 160 = target)) {true} ≤
      ENNReal.ofReal (1 / 2 ^ 777) +
        (6 * ((6 * q + 3 : ℕ) : ℝ≥0∞) ^ 2 * (2 ^ 160)⁻¹ +
          ENNReal.ofReal (2 * (1 / 2 ^ 1088 + 2 / 2 ^ 512))) := by
  let msg := fun leaf ↦ blocks (p.toList ++ a.toList ++ (payload leaf).toList)
  have len : ∀ leaf, (msg leaf).length = 1 := by
    intro leaf
    simp only [msg, length_blocks, List.length_append, Vector.length_toList]
  have eqView (φ : Equiv.Perm (X × Z)) : spongeView (keccakStateEquiv.symm.permCongr φ) = φ := by
    ext s : 1
    simp [spongeView, Equiv.permCongr_apply]
  have obs : (fun (φ : Equiv.Perm (X × Z)) (leaf : Σ u, W u) ↦ decide
      ((hashBits (keccakStateEquiv.symm.permCongr φ)
        (p.toList ++ a.toList ++ (payload leaf).toList)).extractLsb' 0 160 = target)) =
      fun φ leaf ↦ decide (truncate160 (spongeHash φ (msg leaf)) = bitsEquiv 160 target) := by
    funext φ leaf
    simp only [hashBits_eq_spongeHash, eqView, msg, ← truncate_out256, EmbeddingLike.apply_eq_iff_eq]
  rw [obs]
  have h := qrpm_sponge_preimage_le_permBadFrac I x hx ρ msg (l := 1)
    (fun leaf he ↦ by have := len leaf; rw [he] at this; contradiction)
    (fun leaf ↦ (len leaf).le) truncate160 (fun y ↦ (card_truncate160_fiber y).le)
    (bitsEquiv 160 target) 18
  rw [card_keccakRate, card_keccakCapacity, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, Nat.mul_one, mul_one] at h
  refine h.trans (add_le_add keccak256_permBadFrac_le (add_le_add ?_ le_rfl))
  gcongr
  exact preimageRateBound_truncate160_le (by omega)

end leanSphincs.QuantumBridge

end
