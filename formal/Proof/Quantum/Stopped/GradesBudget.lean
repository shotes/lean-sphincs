module

public import Proof.Quantum.Stopped.Basic
public import Proof.Quantum.Bounds.Common

@[expose] public section

/-!
# The prior-record budget

Each fresh request draws its base against at most `T = k t` eligible labels (`Grades`), so its bad
window mass is at most `priorRate T L = T L / 2^160`, linear in the number of calls. The hybrid pays
`(4 μ)^(1/2) = 2 √μ` per request; over at most `s` fresh requests this is
`priorBudget s T L = s (4 T L / 2^160)^(1/2) = 2 s √(T L / 2^160)` (`priorBudget_eq`), not
`√(s T L / 2^160)`, and no `q²` appears.

* `tsum_sqrt_le_priorBudget`: the per-request charges, summed over the hybrid's indices.
* `sqrt_win_le_prior`, `win_le_prior`: the square-root comparison and its probability form.
* `priorBudget_lt_of_nat`: one integer inequality `1024 T L (s + 1)^2 ≤ 2^160` gives
  `priorBudget s T L < 1/16`.
* For both profiles, `s = p.limit` signatures and the scan cutoff `L = limit p`:
  `priorBudget_lt` for any `T ≤ 2^77`; `priorBudget_twelveQ` at `T = 6 · 2q`, `q = 2^64`, i.e.
  `2 s √(6 · 2q · L / 2^160) < 1/16` (`two_mul_sqrt_twelveQ_lt`); `priorBudget_ledger_lt` at
  `T = 6 (2q + 920 + K + P)` for `q ≤ 2^64` and `K + P ≤ 2^73`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Stopped

open Spec

namespace Grades

theorem priorRate_mono {T T' L L' : ℕ} (hT : T ≤ T') (hL : L ≤ L') :
    priorRate T L ≤ priorRate T' L' := by
  unfold priorRate
  gcongr

theorem priorBudget_mono {s s' T T' L L' : ℕ} (hs : s ≤ s') (hT : T ≤ T') (hL : L ≤ L') :
    priorBudget s T L ≤ priorBudget s' T' L' := by
  unfold priorBudget
  gcongr
  exact priorRate_mono hT hL

theorem rpow_inv_two_sq (x : ℝ≥0∞) : (x ^ 2) ^ (2⁻¹ : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem sq_rpow_inv_two (x : ℝ≥0∞) : (x ^ (2⁻¹ : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `(4 μ)^(1/2) = 2 μ^(1/2)`. -/
theorem four_mul_rpow_inv_two (μ : ℝ≥0∞) : (4 * μ) ^ (2⁻¹ : ℝ) = 2 * μ ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num,
    rpow_inv_two_sq]

/-- `priorBudget s T L = 2 s √(T L / 2^160)`. -/
theorem priorBudget_eq (s T L : ℕ) :
    priorBudget s T L = 2 * s * ((T * L / 2 ^ 160 : ℝ≥0∞)) ^ (2⁻¹ : ℝ) := by
  rw [priorBudget, four_mul_rpow_inv_two, priorRate, ← mul_assoc, mul_comm (s : ℝ≥0∞) 2]

/-! ## Aggregation over the fresh requests -/

/-- **The aggregate over `s` requests.** If the hybrid's index `j` carries a prior mass `μ j` at
most `c` on a set `J` of at most `s` fresh requests and zero elsewhere, the charges sum to at most
`s (4 c)^(1/2)`. -/
theorem tsum_sqrt_le (μ : ℕ → ℝ≥0∞) {J : Finset ℕ} {s : ℕ} (hJ : J.card ≤ s) {c : ℝ≥0∞}
    (hμ : ∀ j ∈ J, μ j ≤ c) (hoff : ∀ j ∉ J, μ j = 0) :
    ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) ≤ s * (4 * c) ^ (2⁻¹ : ℝ) := by
  rw [tsum_eq_sum (s := J) fun j hj ↦ by
    rw [hoff j hj, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)]]
  calc ∑ j ∈ J, (4 * μ j) ^ (2⁻¹ : ℝ)
      ≤ ∑ _j ∈ J, (4 * c) ^ (2⁻¹ : ℝ) := Finset.sum_le_sum fun j hj ↦ by
        gcongr
        exact hμ j hj
    _ = J.card * (4 * c) ^ (2⁻¹ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- The aggregate at the prior rate. -/
theorem tsum_sqrt_le_priorBudget (μ : ℕ → ℝ≥0∞) {J : Finset ℕ} {s T L : ℕ} (hJ : J.card ≤ s)
    (hμ : ∀ j ∈ J, μ j ≤ priorRate T L) (hoff : ∀ j ∉ J, μ j = 0) :
    ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) ≤ priorBudget s T L :=
  tsum_sqrt_le μ hJ hμ hoff

/-- **The square-root comparison.** A hybrid whose prior charges are bounded as above loses at most
`priorBudget s T L` in square-root win probability, besides its other terms `δ`. -/
theorem sqrt_win_le_prior {P₁ P₂ δ : ℝ≥0∞} (μ : ℕ → ℝ≥0∞) {J : Finset ℕ} {s T L : ℕ}
    (h : P₁ ^ (2⁻¹ : ℝ) ≤ P₂ ^ (2⁻¹ : ℝ) + ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) + δ) (hJ : J.card ≤ s)
    (hμ : ∀ j ∈ J, μ j ≤ priorRate T L) (hoff : ∀ j ∉ J, μ j = 0) :
    P₁ ^ (2⁻¹ : ℝ) ≤ P₂ ^ (2⁻¹ : ℝ) + priorBudget s T L + δ := by
  refine h.trans ?_
  gcongr
  exact tsum_sqrt_le_priorBudget μ hJ hμ hoff

/-- **The win bound.** -/
theorem win_le_prior {P₁ P₂ δ : ℝ≥0∞} (μ : ℕ → ℝ≥0∞) {J : Finset ℕ} {s T L : ℕ}
    (h : P₁ ^ (2⁻¹ : ℝ) ≤ P₂ ^ (2⁻¹ : ℝ) + ∑' j, (4 * μ j) ^ (2⁻¹ : ℝ) + δ) (hJ : J.card ≤ s)
    (hμ : ∀ j ∈ J, μ j ≤ priorRate T L) (hoff : ∀ j ∉ J, μ j = 0) :
    P₁ ≤ (P₂ ^ (2⁻¹ : ℝ) + priorBudget s T L + δ) ^ 2 := by
  rw [← sq_rpow_inv_two P₁]
  gcongr
  exact sqrt_win_le_prior μ h hJ hμ hoff

/-! ## Numbers -/

/-- **One integer inequality.** `1024 T L (s + 1)^2 ≤ 2^160` gives `priorBudget s T L < 1/16`. -/
theorem priorBudget_lt_of_nat {s T L : ℕ} (h : 1024 * T * L * (s + 1) ^ 2 ≤ 2 ^ 160) :
    priorBudget s T L < 16⁻¹ := by
  set y : ℝ≥0∞ := ((16 * (s + 1) : ℕ) : ℝ≥0∞)⁻¹ with hy
  have hc0 : ((16 * (s + 1) : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 16 * (s + 1) ≠ 0)
  have hct : ((16 * (s + 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsq : 4 * priorRate T L ≤ y ^ 2 := by
    rw [hy, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le, priorRate, ← mul_div_assoc, div_eq_mul_inv,
      mul_right_comm, ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    have h' : 4 * (T * L) * (16 * (s + 1)) ^ 2 ≤ 2 ^ 160 := by
      calc 4 * (T * L) * (16 * (s + 1)) ^ 2 = 1024 * T * L * (s + 1) ^ 2 := by ring
        _ ≤ _ := h
    exact_mod_cast h'
  have hroot : (4 * priorRate T L) ^ (2⁻¹ : ℝ) ≤ y :=
    (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq (rpow_inv_two_sq y)
  have hsy : (s : ℝ≥0∞) * y < 16⁻¹ := by
    rw [hy, ← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hct)]
    have h16 : (16 : ℝ≥0∞)⁻¹ * ((16 * (s + 1) : ℕ) : ℝ≥0∞) = s + 1 := by
      push_cast
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [h16]
    exact ENNReal.lt_add_right (ENNReal.natCast_ne_top s) one_ne_zero
  exact (mul_le_mul_right hroot _).trans_lt hsy

theorem limit_standard : limit .standard = 2 ^ 20 := rfl
theorem limit_automated : limit .automated = 1 := rfl

/-- **Both profiles, any `T ≤ 2^77`**: `2 s √(T L / 2^160) < 1/16` with `s = p.limit` signatures
and the scan cutoff `L = limit p` (`2^20` standard, `1` automated). The standard profile has the
binding product `s² L`; the room is about `2^19` (standard) and `2^23` (automated) in `T`. -/
theorem priorBudget_lt (p : Profile) {T : ℕ} (hT : T ≤ 2 ^ 77) :
    priorBudget p.limit T (limit p) < 16⁻¹ := by
  refine priorBudget_lt_of_nat ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 1024 hT))).trans ?_)
  cases p
  · show 1024 * 2 ^ 77 * 2 ^ 20 * (130687 + 1) ^ 2 ≤ 2 ^ 160
    norm_num
  · show 1024 * 2 ^ 77 * 1 * (33981680 + 1) ^ 2 ≤ 2 ^ 160
    norm_num

/-- **`T = 6 · 2q` at `q = 2^64`**, both profiles. -/
theorem priorBudget_twelveQ (p : Profile) :
    priorBudget p.limit (6 * (2 * 2 ^ 64)) (limit p) < 16⁻¹ :=
  priorBudget_lt p (by norm_num)

/-- **The stated form**: `2 s √(6 · 2q · L / 2^160) < 1/16` at `q = 2^64`, both profiles. -/
theorem two_mul_sqrt_twelveQ_lt (p : Profile) :
    2 * (p.limit : ℝ≥0∞) * ((6 * (2 * 2 ^ 64) : ℕ) * (limit p : ℕ) / 2 ^ 160 : ℝ≥0∞) ^ (2⁻¹ : ℝ) <
      16⁻¹ := by
  rw [← priorBudget_eq]
  exact priorBudget_twelveQ p

/-- **The full ledger** `T = 6 (2q + 920 + K + P)`: incidence or ports six, coherent choice `2q`,
the verifier's `920` calls, honest reads `K` and programmed points `P`, for `q ≤ 2^64` and
`K + P ≤ 2^73`. -/
theorem priorBudget_ledger_lt (p : Profile) {q K P : ℕ} (hq : q ≤ 2 ^ 64) (hKP : K + P ≤ 2 ^ 73) :
    priorBudget p.limit (6 * (2 * q + 920 + K + P)) (limit p) < 16⁻¹ :=
  priorBudget_lt p (by norm_num at hq hKP ⊢; omega)

end Grades

end leanSphincs.QuantumGame.Stopped
