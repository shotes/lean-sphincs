module

public import Proof.MultiUser.Reduction.CoverPotential

@[expose] public section

/-!
# The probability to land

A signature tries randomizers until the index of a digest lands in the kept subtree, the indices
below `2 ^ subtreeHeight`.

* A uniform index lands with probability `landProb = 2 ^ subtreeHeight / 2 ^ totalHeight`, and it
  is then uniform over the kept instances (`average_landed`); a uniform answer to a digest call
  lands with probability `landProb` (`average_landed_first`, `average_landed_first_rng`).
* `pullRate = 2^-160 / landProb` is what a point whose index lands can cost a signature of its
  request: the probability that the walk of the 160-bit randomizers meets it.
* `pullWeight` is what a point can cost a signature of its request, by what the walk meets there.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params]

/-- The probability that a uniform index lies in the kept subtree. -/
noncomputable def landProb : ℝ≥0∞ := 2 ^ subtreeHeight / 2 ^ totalHeight

/-- What a point whose index lands can cost a signature of its request: the probability that the
walk of the randomizers meets it. -/
noncomputable def pullRate : ℝ≥0∞ := 1 / 2 ^ 160 / landProb

/-- What a point can cost a signature of its request: a point where the walk ends is met by one
of the `1 / landProb` candidates that the walk tries on the average (`pullRate`); a point that the
walk passes costs one candidate (`2^-160`); `ajar` costs two; a point that nothing touched costs
nothing. -/
noncomputable def pullWeight : Meet → ℝ≥0∞
  | .stop => pullRate
  | .pass => 1 / 2 ^ 160
  | .ajar => 2 / 2 ^ 160
  | .free => 0

theorem landProb_ne_zero : (landProb : ℝ≥0∞) ≠ 0 := by
  unfold landProb
  exact ENNReal.div_ne_zero.mpr ⟨pow_ne_zero _ two_ne_zero, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩

theorem landProb_le_one : (landProb : ℝ≥0∞) ≤ 1 := by
  unfold landProb
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact pow_le_pow_right₀ (by norm_num) Params.subtreeHeight_le

theorem landProb_ne_top : (landProb : ℝ≥0∞) ≠ ⊤ :=
  ne_top_of_le_ne_top one_ne_top landProb_le_one

/-- A point whose index lands is met with probability `2^-160` per candidate. -/
theorem pullRate_mul_landProb : pullRate * landProb = 1 / 2 ^ 160 := by
  unfold pullRate
  exact ENNReal.div_mul_cancel landProb_ne_zero landProb_ne_top

theorem pullRate_ne_top : pullRate ≠ ⊤ := by
  unfold pullRate
  exact ENNReal.div_ne_top (ENNReal.div_ne_top one_ne_top (pow_ne_zero _ two_ne_zero))
    landProb_ne_zero

theorem pullWeight_ne_top (m : Meet) : pullWeight m ≠ ⊤ := by
  cases m with
  | stop => exact pullRate_ne_top
  | pass => exact ENNReal.div_ne_top one_ne_top (pow_ne_zero _ two_ne_zero)
  | ajar => exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (pow_ne_zero _ two_ne_zero)
  | free => exact ENNReal.zero_ne_top

variable {N : ℕ}

/-- **A uniform digest lands with probability `landProb`, and it is then uniform over the kept
instances of the user.** -/
theorem average_landed (u : Fin N) (f : Index × Sel → ℝ≥0∞) :
    average (fun d : Index × Sel => if Landed d.1 then f d else 0) =
      landProb * average fun d : Fin (2 ^ subtreeHeight) × Sel => f (placeDigest place u d) := by
  classical
  have hinj : Function.Injective
      (placeDigest place u : Fin (2 ^ subtreeHeight) × Sel → Index × Sel) := by
    intro d d' h
    have h1 : place u d.1 = place u d'.1 := congrArg (fun x : Index × Sel => x.1) h
    have h2 : d.2 = d'.2 := congrArg (fun x : Index × Sel => x.2) h
    exact Prod.ext (place_injective u h1) h2
  have hfilter : (Finset.univ.filter fun d : Index × Sel => Landed d.1) =
      Finset.univ.image (placeDigest place u) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hl⟩
      obtain ⟨i, hi⟩ := exists_place_of_landed u hl
      exact ⟨(i, d.2), Finset.mem_univ _, Prod.ext hi rfl⟩
    · rintro ⟨d', -, rfl⟩
      exact ⟨Finset.mem_univ _, landed_place u d'.1⟩
  have hsum : ∑ d : Index × Sel, (if Landed d.1 then f d else 0) =
      ∑ d : Fin (2 ^ subtreeHeight) × Sel, f (placeDigest place u d) := by
    rw [← Finset.sum_filter, hfilter, Finset.sum_image fun a _ b _ h => hinj h]
  have key : ∀ S H B s Hi Bi si : ℝ≥0∞, B * Bi = 1 →
      S * (Hi * si) = B * Hi * (S * (Bi * si)) := by
    intro S H B s Hi Bi si h
    calc S * (Hi * si) = B * Bi * (S * (Hi * si)) := by rw [h, one_mul]
      _ = B * Hi * (S * (Bi * si)) := by ring
  have hB0 : (2 : ℝ≥0∞) ^ subtreeHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have hBt : (2 : ℝ≥0∞) ^ subtreeHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hH0 : (2 : ℝ≥0∞) ^ totalHeight ≠ 0 := pow_ne_zero _ two_ne_zero
  have hHt : (2 : ℝ≥0∞) ^ totalHeight ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  unfold average landProb
  rw [hsum]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hH0) (Or.inl hHt),
    ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt)]
  exact key _ (2 ^ totalHeight) _ (Fintype.card Sel) _ _ _ (ENNReal.mul_inv_cancel hB0 hBt)

/-- A uniform index lands with probability `landProb`. -/
theorem average_landed_index :
    average (fun d : Index × Sel => if Landed d.1 then (1 : ℝ≥0∞) else 0) = landProb := by
  rw [average_landed (N := 1) 0 fun _ => 1, average_const, mul_one]

/-- **The answer to a digest call lands with probability `landProb`.** -/
theorem average_landed_first :
    average (fun y : HashOutput => if Landed (blockIndex y) then (1 : ℝ≥0∞) else 0) = landProb :=
  (average_ptD fun d : Index × Sel => if Landed d.1 then (1 : ℝ≥0∞) else 0).trans
    average_landed_index

/-- **An answer of the unified oracle to a digest call lands with probability `landProb`.** -/
theorem average_landed_first_rng :
    average (fun y : Rng => if Landed (blockIndex y.1) then (1 : ℝ≥0∞) else 0) = landProb :=
  (average_rng_fst fun y => if Landed (blockIndex y) then (1 : ℝ≥0∞) else 0).trans
    average_landed_first

end leanSphincs.MultiUser.Core

end
