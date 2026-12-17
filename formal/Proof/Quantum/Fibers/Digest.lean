module

public import Proof.Scheme.LandedDigest

@[expose] public section

/-!
# The FORS view of one digest output, and its fibers

The message digest is one 256-bit Keccak-256 output `y`. The signer and the verifier read from it the
index (`h` bits) and the `k` leaves (`a` bits each): `outputView y`. They skip

* the output bits above the `DIGEST_BYTES` bytes of `Spec.digest` (`hashOutputBits - messageDigestBits`),
* the bits of those bytes that no field reads (`DigestRest`: the low bits of the leaf bytes and the
  high bits of the tree and leaf bytes).

`outputEquiv : HashOutput ≃ FullDigestView × OutputRest` splits an output into its view and the
skipped bits, so every view has exactly `2^(256 - viewBits)` preimages (`card_outputView_fiber`),
`viewBits = h + k a`. For both keys of `Statements/Security.lean`, `h = 30`, `k a = 17 · 10` and
`viewBits = 200`: the 27 digest bytes (22 FORS leaf, 4 tree, 1 bottom leaf) leave `6 + 7 + 3` bits unread,
and the output has `40` bits above them, so every view has `2^56` outputs
(`card_outputView_fiber_eq_two_pow_56`).

The kept view `outputKept y` (`localFullView`): a landed output has kept view `w` for exactly
`2^(256 - viewBits)` outputs (`card_landed_outputKept_fiber`), so landed outputs with a kept view in
any set count `2^(256 - viewBits)` times that set (`card_landed_outputKept`).

The fixed word `truncateHash y` (the first `n = 20` bytes) is a separate projection: every word has
`2^(256 - 160) = 2^96` outputs (`card_truncateHash_fiber`, `card_truncateHash_fiber_eq_two_pow_96`).
-/

open Finset

namespace leanSphincs.Quantum.Fibers

variable [Params]

open Concrete Lifetime

/-! ## Counting through fibers -/

/-- Count the points `y` with `Q y` and `P (f y)` through the fibers of `f` on `Q`, when each has `c`
points. -/
theorem card_filter_and_comp {Y W : Type*} [Fintype Y] [Fintype W] [DecidableEq W]
    (Q : Y → Prop) [DecidablePred Q] (f : Y → W) (c : ℕ)
    (hf : ∀ w, #(univ.filter fun y => Q y ∧ f y = w) = c) (P : W → Prop) [DecidablePred P] :
    #(univ.filter fun y => Q y ∧ P (f y)) = c * #(univ.filter P) := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter P) fun y hy => by simp_all]
  rw [sum_congr rfl fun w hw => ?_, sum_const, smul_eq_mul, mul_comm]
  rw [← hf w, filter_filter]
  congr 1
  refine filter_congr fun y _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [h.2]
  simpa only [mem_filter, mem_univ, true_and] using hw

/-- `card_filter_and_comp` without the side condition. -/
theorem card_filter_comp {Y W : Type*} [Fintype Y] [Fintype W] [DecidableEq W] (f : Y → W) (c : ℕ)
    (hf : ∀ w, #(univ.filter fun y => f y = w) = c) (P : W → Prop) [DecidablePred P] :
    #(univ.filter fun y => P (f y)) = c * #(univ.filter P) := by
  have h := card_filter_and_comp (fun _ => True) f c (fun w => by simpa only [true_and] using hf w) P
  simpa only [true_and] using h

/-- The points of `A × B` with a given first component. -/
theorem card_filter_fst_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] (a : A) :
    #(univ.filter fun p : A × B => p.1 = a) = Fintype.card B := by
  rw [show (univ.filter fun p : A × B => p.1 = a) = {a} ×ˢ (univ : Finset B) by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]]
  rw [card_product, card_singleton, one_mul, card_univ]

/-! ## The digest is one output -/

theorem digestCalls_eq_one : digestCalls = 1 := by
  have h32 := digestBytes_le
  have hpos : 0 < digestBytes := by
    have := forsMessageBytes_pos
    unfold digestBytes
    omega
  unfold digestCalls
  omega

theorem messageDigestBits_le_output : messageDigestBits ≤ hashOutputBits := by
  have h := messageDigestBits_le
  rwa [digestCalls_eq_one, Nat.mul_one] at h

/-- `h + k a`, the bits of a full view. -/
def viewBits : Nat := totalHeight + forsTrees * forsHeight

theorem card_fullDigestView : Fintype.card FullDigestView = 2 ^ viewBits := by
  simp only [FullDigestView, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, viewBits,
    ← pow_mul, pow_add, Nat.mul_comm forsHeight]

/-! ## The view of an output and the skipped bits -/

/-- The digest of `Spec.digest`: the first `DIGEST_BYTES` bytes of the output. -/
def outputDigest (y : HashOutput) : MessageDigest := BitVec.ofNat messageDigestBits y.toNat

/-- The index and the `k` leaves that an output selects. -/
def outputView (y : HashOutput) : FullDigestView := fullDigestView (outputDigest y)

theorem outputView_fst (y : HashOutput) : (outputView y).1 = blockIndex y := rfl

/-- The output bits above the digest's bytes. -/
abbrev OutputHigh := Fin (2 ^ (hashOutputBits - messageDigestBits))

/-- Every bit an output's view skips. -/
abbrev OutputRest := DigestRest × OutputHigh

def outputHigh (y : HashOutput) : OutputHigh :=
  ⟨y.toNat / 2 ^ messageDigestBits, by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' messageDigestBits_le_output]
    exact y.isLt⟩

/-- An output as its view and the bits the view skips. -/
def outputSplit (y : HashOutput) : FullDigestView × OutputRest :=
  (outputView y, digestRest (outputDigest y), outputHigh y)

theorem card_messageDigest_eq :
    Fintype.card MessageDigest = Fintype.card FullDigestView * Fintype.card DigestRest := by
  rw [← Fintype.card_prod FullDigestView DigestRest]
  exact Fintype.card_of_bijective digestSplit_bijective

theorem outputSplit_bijective : Function.Bijective outputSplit := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨fun left right heq => ?_, ?_⟩
  · have h1 : outputView left = outputView right := congrArg Prod.fst heq
    have h2 : digestRest (outputDigest left) = digestRest (outputDigest right) :=
      congrArg (fun s => s.2.1) heq
    have hd : outputDigest left = outputDigest right := digestSplit_injective (Prod.ext h1 h2)
    have hlow : left.toNat % 2 ^ messageDigestBits = right.toNat % 2 ^ messageDigestBits := by
      have := congrArg BitVec.toNat hd
      simpa only [outputDigest, BitVec.toNat_ofNat] using this
    have hhigh : left.toNat / 2 ^ messageDigestBits = right.toNat / 2 ^ messageDigestBits :=
      congrArg (fun s => s.2.2.val) heq
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod left.toNat (2 ^ messageDigestBits),
      ← Nat.div_add_mod right.toNat (2 ^ messageDigestBits), hlow, hhigh]
  · calc Fintype.card HashOutput
        = 2 ^ messageDigestBits * 2 ^ (hashOutputBits - messageDigestBits) := by
          rw [Fintype.card_bitVec, ← pow_add, Nat.add_sub_cancel' messageDigestBits_le_output]
      _ = Fintype.card ((FullDigestView × DigestRest) × OutputHigh) := by
          rw [Fintype.card_prod (FullDigestView × DigestRest) OutputHigh,
            ← Fintype.card_of_bijective digestSplit_bijective, Fintype.card_bitVec,
            Fintype.card_fin]
      _ = _ := Fintype.card_congr (Equiv.prodAssoc _ _ _)

/-- An output is its view and the bits the view skips. -/
noncomputable def outputEquiv : HashOutput ≃ FullDigestView × OutputRest :=
  Equiv.ofBijective outputSplit outputSplit_bijective

theorem outputEquiv_fst (y : HashOutput) : (outputEquiv y).1 = outputView y := rfl

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ hashOutputBits := Fintype.card_bitVec _

theorem card_hashOutput_eq :
    Fintype.card HashOutput = Fintype.card FullDigestView * Fintype.card OutputRest := by
  rw [← Fintype.card_prod FullDigestView OutputRest]
  exact Fintype.card_congr outputEquiv

theorem viewBits_le : viewBits ≤ hashOutputBits := by
  have h := card_hashOutput_eq
  rw [card_hashOutput, card_fullDigestView] at h
  have hpos : 0 < Fintype.card OutputRest := Fintype.card_pos
  exact (Nat.pow_le_pow_iff_right (by decide)).1
    (le_of_le_of_eq (Nat.le_mul_of_pos_right _ hpos) h.symm)

/-- The skipped bits of an output: `256 - (h + k a)`. -/
theorem card_outputRest : Fintype.card OutputRest = 2 ^ (hashOutputBits - viewBits) := by
  have h := card_hashOutput_eq
  rw [card_hashOutput, card_fullDigestView] at h
  have h2 : 2 ^ hashOutputBits = 2 ^ viewBits * 2 ^ (hashOutputBits - viewBits) := by
    rw [← pow_add, Nat.add_sub_cancel' viewBits_le]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos viewBits) (h.symm.trans h2)

/-- **Every view has `2^(256 - (h + k a))` outputs**, counting the output bits above the digest
and the digest bits no field reads. -/
theorem card_outputView_fiber (v : FullDigestView) :
    #(univ.filter fun y : HashOutput => outputView y = v) = 2 ^ (hashOutputBits - viewBits) := by
  rw [← card_outputRest, ← card_filter_fst_eq (B := OutputRest) v]
  exact card_equiv outputEquiv fun y => by
    simp only [mem_filter, mem_univ, true_and, outputEquiv_fst]

/-! ## The kept view of an output -/

/-- The local index in the kept subtree and the leaves; meaningful when the output lands. -/
def outputKept (y : HashOutput) : KeptDigestView := localFullView (outputView y)

theorem landed_local_iff (v : FullDigestView) (w : KeptDigestView) :
    Landed v.1 ∧ localFullView v = w ↔ v = (keptViewEquiv w).val := by
  constructor
  · rintro ⟨hl, rfl⟩
    exact congrArg Subtype.val ((keptViewEquiv).right_inv ⟨v, hl⟩).symm
  · rintro rfl
    exact ⟨(keptViewEquiv w).property, local_keptView w⟩

/-- **Every kept view has `2^(256 - (h + k a))` landed outputs.** -/
theorem card_landed_outputKept_fiber (w : KeptDigestView) :
    #(univ.filter fun y : HashOutput => Landed (outputView y).1 ∧ outputKept y = w) =
      2 ^ (hashOutputBits - viewBits) := by
  rw [show (univ.filter fun y : HashOutput => Landed (outputView y).1 ∧ outputKept y = w) =
      univ.filter fun y : HashOutput => outputView y = (keptViewEquiv w).val by
    ext y; simp only [mem_filter, mem_univ, true_and, outputKept, landed_local_iff]]
  exact card_outputView_fiber _

/-- Landed outputs whose kept view satisfies `P`: `2^(256 - (h + k a))` per kept view. -/
theorem card_landed_outputKept (P : KeptDigestView → Prop) [DecidablePred P] :
    #(univ.filter fun y : HashOutput => Landed (outputView y).1 ∧ P (outputKept y)) =
      2 ^ (hashOutputBits - viewBits) * #(univ.filter P) :=
  card_filter_and_comp _ outputKept _ card_landed_outputKept_fiber P

/-! ## The fixed word of an output -/

theorem truncateHash_toNat (y : HashOutput) :
    (truncateHash y).toNat = y.toNat % 2 ^ digestBits := by
  simp only [truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- An output as its word, the first `n` bytes, and the `256 - 8 n` bits above it. -/
def wordSplit (y : HashOutput) : Digest × Fin (2 ^ (hashOutputBits - digestBits)) :=
  (truncateHash y, ⟨y.toNat / 2 ^ digestBits, by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' digestBits_le_output]
    exact y.isLt⟩)

theorem wordSplit_bijective : Function.Bijective wordSplit := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨fun left right heq => ?_, ?_⟩
  · have hlow : left.toNat % 2 ^ digestBits = right.toNat % 2 ^ digestBits := by
      rw [← truncateHash_toNat, ← truncateHash_toNat]
      exact congrArg (fun s => s.1.toNat) heq
    have hhigh : left.toNat / 2 ^ digestBits = right.toNat / 2 ^ digestBits :=
      congrArg (fun s => s.2.val) heq
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod left.toNat (2 ^ digestBits),
      ← Nat.div_add_mod right.toNat (2 ^ digestBits), hlow, hhigh]
  · rw [Fintype.card_prod, Fintype.card_bitVec, Fintype.card_bitVec, Fintype.card_fin, ← pow_add,
      Nat.add_sub_cancel' digestBits_le_output]

/-- **Every word has `2^(256 - 8 n)` outputs.** -/
theorem card_truncateHash_fiber (d : Digest) :
    #(univ.filter fun y : HashOutput => truncateHash y = d) = 2 ^ (hashOutputBits - digestBits) := by
  have h := card_filter_fst_eq (B := Fin (2 ^ (hashOutputBits - digestBits))) d
  rw [Fintype.card_fin] at h
  rw [← h]
  exact card_equiv (Equiv.ofBijective wordSplit wordSplit_bijective) fun y => by
    simp only [mem_filter, mem_univ, true_and, Equiv.ofBijective_apply, wordSplit]

/-- With `n = 20`, every word has exactly `2^96` outputs. -/
theorem card_truncateHash_fiber_eq_two_pow_96 (d : Digest) :
    #(univ.filter fun y : HashOutput => truncateHash y = d) = 2 ^ 96 := by
  rw [card_truncateHash_fiber, digestBits_eq]
  rfl

/-! ## The keys of `Statements/Security.lean` -/

theorem viewBits_standard : @viewBits standardUsersKey = 200 := rfl

theorem viewBits_automated : @viewBits automatedUsersKey = 200 := rfl

/-- With `h + k a = 200` (both keys), every view has exactly `2^56` outputs. -/
theorem card_outputView_fiber_eq_two_pow_56 (hbits : viewBits = 200) (v : FullDigestView) :
    #(univ.filter fun y : HashOutput => outputView y = v) = 2 ^ 56 := by
  rw [card_outputView_fiber, hbits]
  rfl

theorem card_landed_outputKept_fiber_eq_two_pow_56 (hbits : viewBits = 200) (w : KeptDigestView) :
    #(univ.filter fun y : HashOutput => Landed (outputView y).1 ∧ outputKept y = w) = 2 ^ 56 := by
  rw [card_landed_outputKept_fiber, hbits]
  rfl

end leanSphincs.Quantum.Fibers

end
