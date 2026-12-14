module

public import Proof.Unified.CellThinning
public import Proof.Checkers.Unified
public import Proof.Base.SplitCert
public import Proof.CoverBound.MomentTable
public import Proof.Own.ClosingLarge

@[expose] public section

/-! Soundness of the unified Monotone-Poissonization + Cell-Thinning + Bellman certificate checker
(`Proof/Checkers/Unified.lean`), producing `det_small_caseUnified` for all `x ∈ [1, cert.qCut]`. -/

open OracleComp OracleSpec ENNReal NNReal

namespace leanSphincs.Security.Unified

open Concrete ForsPrice ForsPotential PotentialA EncodingCode HiddenDebt SeedModel Reduce
  leanSphincs.Base.Domination leanSphincs.Base.H0
  leanSphincs.Security.H0Avg leanSphincs.Security.H0

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option exponentiation.threshold 512
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### Definitions used throughout

 They come first: a `def` or `structure` waits for the proofs above it, so placing them before every
 theorem lets the proofs of the file elaborate in parallel. -/

/-- Scaled per-index mark functional: `2^(D - H) * (yM | yN | yZ)`. -/
noncomputable def varMark [Params] (var : ℕ) (Xs : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) *
    (if var = 0 then yM Xs else if var = 1 then yNU Xs else yZ Xs)

noncomputable def envMu (env : PoisEnvCert) : ℝ≥0 := ⟨max 0 (env.mu : ℝ), le_max_left _ _⟩

structure PoisEnvProps [Params] (env : PoisEnvCert) : Prop where
  hμ_pos : (0 : ℚ) < env.mu
  hμ_eq : (envMu env : ℝ) = (env.mu : ℝ)
  htail_pos : (0 : ℚ) < env.tail
  htail_lt1 : env.tail < 1
  hpois_tail : ∑ s ∈ Finset.range (signatureLimit + env.kMax),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * envMu env) s ≤ ENNReal.ofReal (env.tail : ℝ)
  hpW_len : env.pW.length = 45
  hpW_nn : ∀ n < 45, (0 : ℚ) ≤ env.pW.getD n 0
  hpW_ge : ∀ n < 45, poisW (envMu env) n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ)
  hpWLo_len : env.pWLo.length = 10
  hpWLo_nn : ∀ n < 10, (0 : ℚ) ≤ env.pWLo.getD n 0
  hpWLo_le : ∀ n < 10, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW (envMu env) n
  hpSmLo_pos : (0 : ℚ) < env.pSmLo
  hpSmHi_le1 : env.pSmHi ≤ 1
  hpSmHi_pos : (0 : ℝ) < env.pSmHi
  hpSmHi : pSmK (envMu env) 5 ≤ ENNReal.ofReal (env.pSmHi : ℝ)
  hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSmK (envMu env) 5
  hpSm3Lo_pos : (0 : ℚ) < env.pSm3Lo
  hpSm3Hi_le1 : env.pSm3Hi ≤ 1
  hpSm3Hi_pos : (0 : ℝ) < env.pSm3Hi
  hpSm3Hi : pSmK (envMu env) 4 ≤ ENNReal.ofReal (env.pSm3Hi : ℝ)
  hpSm3Lo : ENNReal.ofReal (env.pSm3Lo : ℝ) ≤ pSmK (envMu env) 4
  hb32 : 2 ^ subtreeHeight < 2 ^ 32
  hN38 : signatureLimit < 2 ^ 38
  hcells_nodup : env.cells.Nodup
  hcells_disj : ∀ c₁ ∈ env.cells, ∀ c₂ ∈ env.cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k)
  hcells_sum : ∀ c ∈ env.cells, cellSum c ≤ 2 ^ subtreeHeight
  hcellP_len : env.cellP.length = env.cells.length
  hcellPLo_len : env.cellPLo.length = env.cells.length
  hcellP_ge : ∀ i < env.cells.length,
    cellProb (envMu env) (env.cells.getD i defUCell) ≤ ENNReal.ofReal (env.cellP.getD i 0 : ℝ)
  hcellPLo_nn : ∀ i < env.cells.length, (0 : ℚ) ≤ env.cellPLo.getD i 0
  hcellPLo_le : ∀ i < env.cells.length,
    ENNReal.ofReal (env.cellPLo.getD i 0 : ℝ) ≤ cellProb (envMu env) (env.cells.getD i defUCell)
  hrestProb_nn : (0 : ℚ) ≤ env.restProb
  hrestProb : 1 - ∑ c ∈ env.cells.toFinset, cellProb (envMu env) c ≤ ENNReal.ofReal (env.restProb : ℝ)
  hmeanPTot : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 ≤
    ENNReal.ofReal (env.meanPTot : ℝ)
  hmeanCTot : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 ≤
    ENNReal.ofReal (env.meanCTot : ℝ)
  hrestP_nn : (0 : ℚ) ≤ env.restP
  hrestP : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 -
      ∑ c ∈ env.cells.toFinset,
        cellProb (envMu env) c * cellExpect (envMu env) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) ≤
    ENNReal.ofReal (env.restP : ℝ)
  hrestC_nn : (0 : ℚ) ≤ env.restC
  hrestC : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 -
      ∑ c ∈ env.cells.toFinset,
        cellProb (envMu env) c * cellExpect (envMu env) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) ≤
    ENNReal.ofReal (env.restC : ℝ)

/-! ### Section 1: Elementary Real & Rational Soundness Helpers -/

section Helpers

theorem powUpGo_ge (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (y : ℝ) (e : ℕ),
    0 ≤ y → y ≤ x → e < 2 ^ bits → y ^ e ≤ (powUpGo P bits x e : ℝ)
  | 0, _, _, e, _, _, he => by
      have : e = 0 := by simp at he; omega
      subst this; simp [powUpGo]
  | bits + 1, x, y, 0, _, _, _ => by simp [powUpGo]
  | bits + 1, x, y, e + 1, hy0, hyx, he => by
      have hx0 : (0 : ℝ) ≤ x := hy0.trans hyx
      have he2 : (e + 1) / 2 < 2 ^ bits := by
        have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by ring
        omega
      have hsq : y * y ≤ (rup (x * x) P : ℝ) :=
        (mul_le_mul hyx hyx hy0 hx0).trans (by exact_mod_cast le_rup (x * x) P)
      have hih := powUpGo_ge P bits (rup (x * x) P) (y * y) ((e + 1) / 2) (mul_nonneg hy0 hy0) hsq he2
      have hpow_eq : (y * y) ^ ((e + 1) / 2) = y ^ (2 * ((e + 1) / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow_eq] at hih
      simp only [powUpGo]
      split_ifs with hmod
      · have heq : 2 * ((e + 1) / 2) = e + 1 := by omega
        rwa [heq] at hih
      · have heq : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        have hr : (y ^ (e + 1) : ℝ) = y * y ^ (2 * ((e + 1) / 2)) := by
          conv_lhs => rw [heq, pow_succ']
        rw [hr]
        calc y * y ^ (2 * ((e + 1) / 2))
            ≤ (x : ℝ) * (powUpGo P bits (rup (x * x) P) ((e + 1) / 2) : ℝ) :=
              mul_le_mul hyx hih (pow_nonneg hy0 _) hx0
          _ = ((x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2) : ℚ) : ℝ) := by push_cast; rfl
          _ ≤ (rup (x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2)) P : ℝ) := by
              exact_mod_cast le_rup _ P

theorem powUpQ_ge (P : ℕ) {x : ℚ} {y : ℝ} {e : ℕ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (he : e < 2 ^ 32) :
    y ^ e ≤ (powUpQ P x e : ℝ) :=
  powUpGo_ge P 32 x y e hy0 hyx he

theorem powLoGo_nonneg (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (e : ℕ), 0 ≤ x → 0 ≤ powLoGo P bits x e
  | 0, _, _, _ => le_rfl
  | _ + 1, _, 0, _ => zero_le_one
  | bits + 1, x, e + 1, hx => by
      simp only [powLoGo]
      have hih := powLoGo_nonneg P bits (rdown (x * x) P) ((e + 1) / 2) (rdown_nonneg (mul_nonneg hx hx) P)
      split_ifs
      · exact hih
      · exact rdown_nonneg (mul_nonneg hx hih) P

theorem powLoGo_le (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (y : ℝ) (e : ℕ),
    0 ≤ x → (x : ℝ) ≤ y → e < 2 ^ bits → (powLoGo P bits x e : ℝ) ≤ y ^ e
  | 0, _, _, e, _, _, he => by
      have : e = 0 := by simp at he; omega
      subst this; simp [powLoGo]
  | bits + 1, x, y, 0, _, _, _ => by simp [powLoGo]
  | bits + 1, x, y, e + 1, hx0, hxy, he => by
      have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
      have hy0 : 0 ≤ y := hx0R.trans hxy
      have he2 : (e + 1) / 2 < 2 ^ bits := by
        have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by ring
        omega
      have hsq : (rdown (x * x) P : ℝ) ≤ y * y :=
        (by exact_mod_cast rdown_le (x * x) P : (rdown (x * x) P : ℝ) ≤ (x * x : ℚ)).trans (by
          push_cast; exact mul_le_mul hxy hxy hx0R hy0)
      have hih := powLoGo_le P bits (rdown (x * x) P) (y * y) ((e + 1) / 2)
        (rdown_nonneg (mul_nonneg hx0 hx0) P) hsq he2
      have hpow_eq : (y * y) ^ ((e + 1) / 2) = y ^ (2 * ((e + 1) / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow_eq] at hih
      simp only [powLoGo]
      split_ifs with hmod
      · have heq : 2 * ((e + 1) / 2) = e + 1 := by omega
        rwa [heq] at hih
      · have heq : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        have hr : (y ^ (e + 1) : ℝ) = y * y ^ (2 * ((e + 1) / 2)) := by
          conv_lhs => rw [heq, pow_succ']
        have hnn : (0 : ℝ) ≤ (powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℝ) := by
          exact_mod_cast powLoGo_nonneg P bits (rdown (x * x) P) ((e + 1) / 2)
            (rdown_nonneg (mul_nonneg hx0 hx0) P)
        rw [hr]
        calc (rdown (x * powLoGo P bits (rdown (x * x) P) ((e + 1) / 2)) P : ℝ)
            ≤ ((x * powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℚ) : ℝ) := by
              exact_mod_cast rdown_le _ P
          _ = (x : ℝ) * (powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℝ) := by push_cast; rfl
          _ ≤ y * y ^ (2 * ((e + 1) / 2)) := mul_le_mul hxy hih hnn hy0

theorem powLoQ_le (P : ℕ) {x : ℚ} {y : ℝ} {e : ℕ} (hx0 : 0 ≤ x) (hxy : (x : ℝ) ≤ y) (he : e < 2 ^ 32) :
    (powLoQ P x e : ℝ) ≤ y ^ e :=
  powLoGo_le P 32 x y e hx0 hxy he

/-- `log(1 + u) ≤ u - u^2 / 2 + u^3 / 3` for all `u ≥ 0`. -/
theorem log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z => z - z ^ 2 / 2 + z ^ 3 / 3 - Real.log (1 + z))
        (y ^ 3 / (1 + y)) y := fun y hy => by
    have hy1 : (1 + y : ℝ) ≠ 0 := by linarith [Set.mem_Ici.1 hy]
    have h1 : HasDerivAt (fun z : ℝ => z - z ^ 2 / 2) (1 - y) y := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      exact (hasDerivAt_id' y).sub hsq
    have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
      convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
    have h3 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id' y).const_add 1
      simpa [one_div] using hlin.log hy1
    convert (h1.add h2).sub h3 using 1
    field_simp [hy1]; ring
  have hmon : MonotoneOn (fun z => z - z ^ 2 / 2 + z ^ 3 / 3 - Real.log (1 + z)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : 0 < y := by rwa [interior_Ici] at hy
        rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]
        positivity)
  have h0 := hmon (Set.mem_Ici.2 le_rfl) hu hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.log_one] at h0
  linarith

/-- Elementary inequality `exp(-a / (1 - a)) ≤ 1 - a` for `0 ≤ a < 1`. -/
theorem exp_neg_div_le_one_sub {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.exp (-a / (1 - a)) ≤ 1 - a := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have h1 := Real.add_one_le_exp (a / (1 - a))
  have h2 : 1 / (1 - a) ≤ Real.exp (a / (1 - a)) := by
    have heq : a / (1 - a) + 1 = 1 / (1 - a) := by field_simp [h1a.ne']; ring
    linarith
  rw [neg_div, Real.exp_neg]
  calc (Real.exp (a / (1 - a)))⁻¹ ≤ (1 / (1 - a))⁻¹ :=
        inv_anti₀ (div_pos one_pos h1a) h2
    _ = 1 - a := by simp

/-- If `0 ≤ c`, `0 < uLo ≤ u`, and `(1 - uLo) * exp(uLo * c) ≤ 1`, then `1 - u ≤ exp(-u * c)`. -/
theorem one_sub_le_exp_of_le {c uLo u : ℝ} (_hc : 0 ≤ c) (huLo : 0 < uLo) (hle : uLo ≤ u)
    (hcheck : (1 - uLo) * Real.exp (uLo * c) ≤ 1) :
    1 - u ≤ Real.exp (-u * c) := by
  have hu : 0 < u := lt_of_lt_of_le huLo hle
  have hbase : 1 - uLo ≤ Real.exp (-uLo * c) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact (le_div_iff₀ (Real.exp_pos _)).2 hcheck
  set lam : ℝ := uLo / u with hlam
  have hlam_pos : 0 < lam := div_pos huLo hu
  have hlam_le1 : lam ≤ 1 := (div_le_one hu).2 hle
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-u * c))
    (sub_nonneg.2 hlam_le1) hlam_pos.le (sub_add_cancel 1 lam)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlu : lam * (-u * c) = -uLo * c := by rw [hlam]; field_simp [hu.ne']
  rw [hlu] at hconv
  have hlin : 1 - uLo = (1 - lam) + lam * (1 - u) := by
    rw [hlam]; field_simp [hu.ne']; ring
  have h1 : lam * (1 - u) ≤ lam * Real.exp (-u * c) := by linarith
  exact le_of_mul_le_mul_left h1 hlam_pos

/-- Average of an antitone sequence is antitone: `1 ≤ n₁ ≤ n₂ → (∑_{i < n₂} f i) / n₂ ≤ (∑_{i < n₁} f i) / n₁`. -/
theorem antitone_avg_le {f : ℕ → ℝ} {n₁ n₂ : ℕ} (hn1 : 1 ≤ n₁) (hle : n₁ ≤ n₂)
    (hf : ∀ i j, i ≤ j → j < n₂ → f j ≤ f i) :
    (∑ i ∈ Finset.range n₂, f i) / (n₂ : ℝ) ≤ (∑ i ∈ Finset.range n₁, f i) / (n₁ : ℝ) := by
  have h1pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have h2pos : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  rw [div_le_div_iff₀ h2pos h1pos]
  rw [← Finset.sum_range_add_sum_Ico f hle, add_mul]
  have hA : (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ) ≤
      ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) := by
    by_cases heq : n₁ = n₂
    · subst heq; simp
    · have hlt : n₁ < n₂ := lt_of_le_of_ne hle heq
      have h1 : ∑ i ∈ Finset.Ico n₁ n₂, f i ≤ ((n₂ - n₁ : ℕ) : ℝ) * f n₁ := by
        calc ∑ i ∈ Finset.Ico n₁ n₂, f i
            ≤ ∑ _i ∈ Finset.Ico n₁ n₂, f n₁ :=
              Finset.sum_le_sum fun i hi => hf n₁ i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
          _ = ((n₂ - n₁ : ℕ) : ℝ) * f n₁ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h2 : (n₁ : ℝ) * f n₁ ≤ ∑ i ∈ Finset.range n₁, f i := by
        calc (n₁ : ℝ) * f n₁
            = ∑ _i ∈ Finset.range n₁, f n₁ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range n₁, f i :=
              Finset.sum_le_sum fun i hi => hf i n₁ (Nat.le_of_lt (Finset.mem_range.1 hi)) hlt
      calc (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ)
          ≤ (((n₂ - n₁ : ℕ) : ℝ) * f n₁) * (n₁ : ℝ) := mul_le_mul_of_nonneg_right h1 h1pos.le
        _ = ((n₂ - n₁ : ℕ) : ℝ) * ((n₁ : ℝ) * f n₁) := by ring
        _ ≤ ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hcast : ((n₂ - n₁ : ℕ) : ℝ) + (n₁ : ℝ) = (n₂ : ℝ) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  calc (∑ i ∈ Finset.range n₁, f i) * (n₁ : ℝ) + (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ)
      ≤ (∑ i ∈ Finset.range n₁, f i) * (n₁ : ℝ) + ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) :=
        add_le_add le_rfl hA
    _ = (∑ i ∈ Finset.range n₁, f i) * (((n₂ - n₁ : ℕ) : ℝ) + (n₁ : ℝ)) := by ring
    _ = (∑ i ∈ Finset.range n₁, f i) * (n₂ : ℝ) := by rw [hcast]

/-- `(1 - (1 - a)^n) / n` is antitone in `n ≥ 1` for `0 ≤ a ≤ 1`. -/
theorem one_sub_pow_div_anti {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n₁ n₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    (1 - (1 - a) ^ n₂) / (n₂ : ℝ) ≤ (1 - (1 - a) ^ n₁) / (n₁ : ℝ) := by
  have htel : ∀ n : ℕ, 1 - (1 - a) ^ n = ∑ i ∈ Finset.range n, a * (1 - a) ^ i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, pow_succ]; ring
  rw [htel n₁, htel n₂]
  refine antitone_avg_le hn1 hle fun i j hij _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.2 ha1) (by linarith) hij) ha0

/-- `(1 - budget 0 x) / x` is antitone in `x ≥ 1` for `x < spaceReal`. -/
theorem one_sub_budget_div_anti [Params] {x₁ x₂ : ℕ} (hx1 : 1 ≤ x₁) (hle : x₁ ≤ x₂)
    (hx2 : (x₂ : ℝ) < spaceReal) :
    (1 - (budget 0 x₂).toReal) / (x₂ : ℝ) ≤ (1 - (budget 0 x₁).toReal) / (x₁ : ℝ) := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ x₂ := by exact_mod_cast (hx1.trans hle)
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by rw [sub_nonneg, div_le_one hsp]; exact hsp1.le
  let g : ℕ → ℝ := fun r => (spaceReal - (r : ℝ)) / spaceReal * (1 - 1 / spaceReal) ^ r
  have hg_eq : ∀ x : ℕ, (x : ℝ) < spaceReal → (budget 0 x).toReal = g x := fun x hx => by
    unfold budget
    rw [ENNReal.toReal_ofReal (by
      rw [Nat.cast_zero, sub_zero]
      exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s x))]
    simp [g]
  have htel : ∀ n : ℕ, 1 - g n = ∑ r ∈ Finset.range n, (g r - g (r + 1)) := fun n => by
    have h := Finset.sum_range_sub' g n
    have hg0 : g 0 = 1 := by simp [g, hsp.ne']
    rw [hg0] at h; exact h.symm
  have hdiff : ∀ r : ℕ, g r - g (r + 1) = (1 - 1 / spaceReal) ^ r * (2 / spaceReal - ((r : ℝ) + 1) / spaceReal ^ 2) := fun r => by
    simp only [g, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hsp.ne']; ring
  rw [hg_eq x₁ (lt_of_le_of_lt (by exact_mod_cast hle) hx2), hg_eq x₂ hx2, htel x₁, htel x₂]
  refine antitone_avg_le hx1 hle fun i j hij hj => ?_
  rw [hdiff i, hdiff j]
  have hjR : ((j : ℝ) + 1) ≤ spaceReal := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ (x₂ : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ x₂)
    push_cast at h1; linarith
  have hfac2_nn : 0 ≤ 2 / spaceReal - ((j : ℝ) + 1) / spaceReal ^ 2 := by
    have hle1 : ((j : ℝ) + 1) / spaceReal ^ 2 ≤ 1 / spaceReal := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hsp) hsp]
      have : ((j : ℝ) + 1) * spaceReal ≤ spaceReal * spaceReal := mul_le_mul_of_nonneg_right hjR hsp.le
      nlinarith
    have h2 : 2 / spaceReal = 1 / spaceReal + 1 / spaceReal := by ring
    have hpos1 : 0 ≤ 1 / spaceReal := by positivity
    linarith
  have hfac2_le : 2 / spaceReal - ((j : ℝ) + 1) / spaceReal ^ 2 ≤ 2 / spaceReal - ((i : ℝ) + 1) / spaceReal ^ 2 := by
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : ((i : ℝ) + 1) / spaceReal ^ 2 ≤ ((j : ℝ) + 1) / spaceReal ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  exact mul_le_mul (pow_le_pow_of_le_one h1s (by linarith [div_pos one_pos hsp]) hij) hfac2_le hfac2_nn (pow_nonneg h1s i)

/-- Exact floor lower bound `p1LoQ forsHeight n ≤ Ψ1R n`. -/
theorem p1LoQ_le [Params] (n : ℕ) : (p1LoQ forsHeight n : ℝ) ≤ Ψ1R n := by
  rw [Ψ1R_frac, p1LoQ]
  push_cast
  have hden : (0 : ℝ) < ((2 : ℝ) ^ forsHeight) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hdiv : (2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) / (2 ^ forsHeight) ^ n) *
      (2 ^ forsHeight) ^ n ≤ 2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) :=
    Nat.div_mul_le_self _ _
  have hdivR : (((2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) / (2 ^ forsHeight) ^ n : ℕ) : ℝ)) *
      (((2 ^ forsHeight) ^ n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 64 * ((((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ)) := by
    exact_mod_cast hdiv
  push_cast at hdivR
  linarith

theorem p1LoQ_nonneg (a n : ℕ) : 0 ≤ p1LoQ a n := by unfold p1LoQ; positivity

theorem chooseFast_eq_choose (n k : ℕ) : chooseFast n k = n.choose k := by
  rw [chooseFast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

theorem p1HiQ_nonneg (a n : ℕ) : 0 ≤ p1HiQ a n := by unfold p1HiQ; positivity

theorem p2HiQ_nonneg (a n : ℕ) : 0 ≤ p2HiQ a n := by unfold p2HiQ; positivity

theorem p1HiQ_eq (a n : ℕ) (hn : n ≤ 255) : p1HiQ a n = (P1tab a).getD n 0 := by
  unfold p1HiQ P1tab P1L
  simp [List.getD_eq_getElem?_getD, show n < 256 by omega]

theorem p2HiQ_eq (a n : ℕ) (hn : n ≤ 255) : p2HiQ a n = (P2tab a).getD n 0 := by
  unfold p2HiQ P2tab P2L
  simp [List.getD_eq_getElem?_getD, show n < 256 by omega]

theorem P1tab_nonneg (a n : ℕ) : 0 ≤ (P1tab a).getD n 0 := by
  unfold P1tab P1L
  by_cases h : n < 256
  · simp [List.getD_eq_getElem?_getD, h]; positivity
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

theorem P2tab_nonneg (a n : ℕ) : 0 ≤ (P2tab a).getD n 0 := by
  unfold P2tab P2L
  by_cases h : n < 256
  · simp [List.getD_eq_getElem?_getD, h]; positivity
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

theorem varMark_ne_top [Params] (var : ℕ) (Xs : Multiset (FTree → FLeaf)) : varMark var Xs ≠ ⊤ := by
  unfold varMark
  refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
  split_ifs
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Xs)
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Xs)
  · unfold yZ
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Xs),
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Xs)⟩

theorem sum_varMark_eq [Params] (hHD : totalHeight ≤ digestBits) (var : ℕ) (d : Multiset View) :
    ∑ l : Idx, varMark var (marksAt l d) =
      ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
        (if var = 0 then price d else if var = 1 then priceNear d else price d + priceNear d) := by
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  have hsc : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * κE := by
    rw [hκ_eq]
    have h0 : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnt : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.mul_left_inj h0 hnt, mul_assoc, ENNReal.inv_mul_cancel h0 hnt, mul_one]
    norm_cast; rw [← pow_add, Nat.sub_add_cancel hHD]
  have hκ : landing * ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞))⁻¹ = κE := rfl
  unfold varMark; simp_rw [hsc]
  split_ifs with h0 h1
  · rw [price_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hκ]; ring
  · unfold priceNear; rw [priceNearU_decomp, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · unfold priceNear yZ
    rw [price_decomp, priceNearU_decomp, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hκ]; ring

theorem avgN_varMark_le [Params] (var n : ℕ) (hn : n ≤ 255) :
    avgN (varMark var) n 0 ≤ ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  unfold varMark varM1Hi
  rw [avgN_const_mul]
  have h1 : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ1R_le_tab n hn
  have h1nn : 0 ≤ Ψ1R n := (by exact_mod_cast p1LoQ_nonneg forsHeight n : (0 : ℝ) ≤ p1LoQ forsHeight n).trans (p1LoQ_le n)
  split_ifs with h0 h1'
  · rw [avgN_yM, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees
        ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (digestBits - totalHeight) := by
          rw [mul_comm]; push_cast
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1nn h1 _) (by positivity)
      _ = ((((P1tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yM1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1))
        ≤ (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (digestBits - totalHeight) := by
          push_cast
          have := pow_le_pow_left₀ h1nn h1 (forsTrees - 1)
          nlinarith [show (0 : ℝ) ≤ (forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight) by positivity]
      _ = (((forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yN1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yZ, mul_add, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h1nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold yZ1Hi; push_cast
    have hM : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees ≤
        (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees
          ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (digestBits - totalHeight) := by
            rw [mul_comm]; push_cast
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1nn h1 _) (by positivity)
        _ = ((((P1tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by unfold yM1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hN : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1)) ≤
        (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1))
          ≤ (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (digestBits - totalHeight) := by
            push_cast
            have := pow_le_pow_left₀ h1nn h1 (forsTrees - 1)
            nlinarith [show (0 : ℝ) ≤ (forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight) by positivity]
        _ = (((forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by unfold yN1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    push_cast at hM hN ⊢; linarith

theorem varM1Lo_le_avgN [Params] (var n : ℕ) :
    ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) ≤ avgN (varMark var) n 0 := by
  unfold varMark varM1Lo
  rw [avgN_const_mul]
  have h1 : (p1LoQ forsHeight n : ℝ) ≤ Ψ1R n := p1LoQ_le n
  have h0nn : (0 : ℝ) ≤ p1LoQ forsHeight n := by exact_mod_cast p1LoQ_nonneg forsHeight n
  have h1nn : 0 ≤ Ψ1R n := h0nn.trans h1
  split_ifs with h0 h1'
  · rw [avgN_yM, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
        ≤ (((p1LoQ forsHeight n) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
          unfold yM1Lo; exact_mod_cast rdown_le _ 64
      _ = (p1LoQ forsHeight n : ℝ) ^ forsTrees * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)
  · rw [avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
        ≤ (((forsTrees : ℚ) * (p1LoQ forsHeight n) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
          unfold yN1Lo; exact_mod_cast rdown_le _ 64
      _ = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * (p1LoQ forsHeight n : ℝ) ^ (forsTrees - 1)) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [avgN_yZ, mul_add, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h1nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold yZ1Lo; push_cast
    have hM : (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ) ≤
        ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees := by
      calc (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
          ≤ (((p1LoQ forsHeight n) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
            unfold yM1Lo; exact_mod_cast rdown_le _ 64
        _ = (p1LoQ forsHeight n : ℝ) ^ forsTrees * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)
    have hN : (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ) ≤
        ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1)) := by
      calc (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
          ≤ (((forsTrees : ℚ) * (p1LoQ forsHeight n) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
            unfold yN1Lo; exact_mod_cast rdown_le _ 64
        _ = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * (p1LoQ forsHeight n : ℝ) ^ (forsTrees - 1)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    push_cast at hM hN ⊢; linarith

theorem avgN_varMark_sq_le [Params] (hk2 : 2 ≤ forsTrees) (var n : ℕ) (hn : n ≤ 255) :
    avgN (fun Ms => varMark var Ms ^ 2) n 0 ≤
      ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  have h1 : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ1R_le_tab n hn
  have h2 : Ψ2R n ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ2R_le_tab n hn
  have h1nn : 0 ≤ Ψ1R n := (by exact_mod_cast p1LoQ_nonneg forsHeight n : (0 : ℝ) ≤ p1LoQ forsHeight n).trans (p1LoQ_le n)
  have h2nn : 0 ≤ Ψ2R n := by
    have hpos : (0 : ℝ) < leavesR := leavesR_pos
    rw [Ψ2R_eq]
    by_cases ha : forsHeight = 0
    · have hL1 : leavesR = 1 := by unfold leavesR; simp [ha]
      rw [hL1]; simp only [div_one, sub_self, mul_zero, add_zero]
      cases n with
      | zero => simp; norm_num
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    · have h2L : (2 : ℝ) ≤ leavesR := by
        unfold leavesR
        have : 2 ≤ 2 ^ forsHeight := Nat.le_self_pow ha 2
        exact_mod_cast this
      have h02 : 0 ≤ 1 - 2 / leavesR := by rw [sub_nonneg, div_le_one hpos]; exact h2L
      have hconv := (convexOn_pow n).2 (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ 1))
        (Set.mem_Ici.2 h02) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, one_pow] at hconv
      have hmid : 1 / 2 * 1 + 1 / 2 * (1 - 2 / leavesR) = 1 - 1 / leavesR := by ring
      rw [hmid] at hconv
      have hsub : 0 ≤ 1 - 2 * (1 - 1 / leavesR) ^ n + (1 - 2 / leavesR) ^ n := by linarith
      have hsub2 : 0 ≤ ((1 - 1 / leavesR) ^ n - (1 - 2 / leavesR) ^ n) / leavesR :=
        div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h02 (by linarith [div_pos one_pos hpos]) n)) hpos.le
      have hrew : ((1 - 1 / leavesR) ^ n + (leavesR - 1) * (1 - 2 / leavesR) ^ n) / leavesR =
          (1 - 2 / leavesR) ^ n + ((1 - 1 / leavesR) ^ n - (1 - 2 / leavesR) ^ n) / leavesR := by
        field_simp [hpos.ne']; ring
      rw [hrew]; linarith
  have hsc2 : (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    congr 1; push_cast; rw [← pow_mul, mul_comm]
  have hmul_sq : (fun Ms => varMark var Ms ^ 2) =
      fun Ms => ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) ^ 2 *
        (if var = 0 then yM Ms ^ 2 else if var = 1 then yNU Ms ^ 2 else yZ Ms ^ 2) := by
    funext Ms; unfold varMark; split_ifs <;> ring
  rw [hmul_sq, avgN_const_mul, hsc2]
  unfold varM2Hi
  split_ifs with h0 h1'
  · rw [avgN_yM_sq, ← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) * Ψ2R n ^ forsTrees
        ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2nn h2 _) (by positivity)
      _ = ((((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yM2Hi; rw [p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yN_sq n hk2, ← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h2nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) *
            ((forsTrees : ℝ) * Ψ2R n ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℝ) * Ψ1R n ^ 2 * Ψ2R n ^ (forsTrees - 2))
        ≤ (((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
              ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
          push_cast; rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2nn h2 _) (Nat.cast_nonneg _)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1nn h1 2) (by positivity))
              (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by positivity)
      _ ≤ (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yZ_sq n hk2]
    have hM2 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) * ENNReal.ofReal (Ψ2R n) ^ forsTrees ≤
        ENNReal.ofReal (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      rw [← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) * Ψ2R n ^ forsTrees
          ≤ (((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
            push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2nn h2 _) (by positivity)
        _ ≤ _ := by unfold yM2Hi; rw [p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hN2 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
              ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) ≤
        ENNReal.ofReal (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      rw [← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h2nn,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) *
              ((forsTrees : ℝ) * Ψ2R n ^ (forsTrees - 1) +
                ((forsTrees * (forsTrees - 1) : ℕ) : ℝ) * Ψ1R n ^ 2 * Ψ2R n ^ (forsTrees - 2))
          ≤ (((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
                ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) *
              (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
            push_cast; rw [mul_comm]
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2nn h2 _) (Nat.cast_nonneg _)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1nn h1 2) (by positivity))
                (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by positivity)
        _ ≤ _ := by unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hMN : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          (2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1)) ≤
        ENNReal.ofReal (2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
          (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight))) := by
      rw [← ENNReal.ofReal_pow h2nn, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h12 : Ψ1R n * Ψ2R n ^ (forsTrees - 1) ≤
          (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) * (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) :=
        mul_le_mul h1 (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by exact_mod_cast P1tab_nonneg forsHeight n)
      have hfac : 0 ≤ 2 * (forsTrees : ℝ) * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) := by positivity
      nlinarith
    have hsplit : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          (ENNReal.ofReal (Ψ2R n) ^ forsTrees +
            2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
              ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) * ENNReal.ofReal (Ψ2R n) ^ forsTrees +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
            (2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1)) +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
            ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
                ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) := by ring
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) +
          ENNReal.ofReal (2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
            (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight))) +
          ENNReal.ofReal (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
        add_le_add (add_le_add hM2 hMN) hN2
      _ ≤ ENNReal.ofReal (yZ2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
        have hM2_nn : (0 : ℝ) ≤ (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
          unfold yM2Hi; rw [p2HiQ_eq _ _ hn]
          have h00 : (0 : ℚ) ≤ ((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) :=
            mul_nonneg (pow_nonneg (P2tab_nonneg forsHeight n) _) (by positivity)
          exact_mod_cast h00.trans (le_rup _ 64)
        have hN2_nn : (0 : ℝ) ≤ (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
          unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]
          have h00 : (0 : ℚ) ≤ ((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
                ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) :=
            mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (P2tab_nonneg forsHeight n) _))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (P2tab_nonneg forsHeight n) _)))
              (by positivity)
          exact_mod_cast h00.trans (le_rup _ 64)
        have hMN_nn : 0 ≤ 2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
            (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (by exact_mod_cast P1tab_nonneg forsHeight n))
            (pow_nonneg (by exact_mod_cast P2tab_nonneg forsHeight n) _)) (by positivity)
        rw [← ENNReal.ofReal_add hM2_nn hMN_nn, ← ENNReal.ofReal_add (add_nonneg hM2_nn hMN_nn) hN2_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold yZ2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]
        have hq := le_rup (yM2Hi digestBits totalHeight forsTrees forsHeight n +
          2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
          yN2Hi digestBits totalHeight forsTrees forsHeight n) 64
        have hR : ((yM2Hi digestBits totalHeight forsTrees forsHeight n +
          2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
          yN2Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) ≤
          (rup (yM2Hi digestBits totalHeight forsTrees forsHeight n +
            2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
              (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
            yN2Hi digestBits totalHeight forsTrees forsHeight n) 64 : ℝ) := by exact_mod_cast hq
        push_cast at hR; exact hR

theorem varMark_toReal_le_varMax [Params] (var : ℕ) (Ms : Multiset (FTree → FLeaf)) :
    (varMark var Ms).toReal ≤ (varMax digestBits totalHeight forsTrees forsHeight var Ms.card : ℝ) := by
  unfold varMark varMax
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hL : leavesR = (2 : ℝ) ^ forsHeight := rfl
  split_ifs with h0 h1
  · calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal
        ≤ (((Ms.card : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
          push_cast; rw [mul_comm, ← hL]
          exact mul_le_mul_of_nonneg_right (yM_toReal_le_card Ms) (by positivity)
      _ ≤ (yMMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by unfold yMMax; exact_mod_cast le_rup _ 64
  · calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal
        ≤ ((forsTrees : ℚ) * ((Ms.card : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
          push_cast; rw [mul_comm, ← hL]
          exact mul_le_mul_of_nonneg_right (yN_toReal_le_card Ms) (by positivity)
      _ ≤ (yNMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by unfold yNMax; exact_mod_cast le_rup _ 64
  · unfold yZMax; push_cast
    have hM : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal ≤
        (yMMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal
          ≤ (((Ms.card : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
            push_cast; rw [mul_comm, ← hL]
            exact mul_le_mul_of_nonneg_right (yM_toReal_le_card Ms) (by positivity)
        _ ≤ _ := by unfold yMMax; exact_mod_cast le_rup _ 64
    have hN : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal ≤
        (yNMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal
          ≤ ((forsTrees : ℚ) * ((Ms.card : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
            push_cast; rw [mul_comm, ← hL]
            exact mul_le_mul_of_nonneg_right (yN_toReal_le_card Ms) (by positivity)
        _ ≤ _ := by unfold yNMax; exact_mod_cast le_rup _ 64
    have hZ := yZ_toReal_le_card Ms
    unfold yZ at hZ ⊢
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Ms))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Ms)), mul_add]
    push_cast at hM hN ⊢; linarith

theorem varMark_zero_eq [Params] (hk2 : 2 ≤ forsTrees) (var : ℕ) :
    varMark var (0 : Multiset (FTree → FLeaf)) = 0 := by
  unfold varMark
  have hM0 : yM (0 : Multiset (FTree → FLeaf)) = 0 := by
    have h := yM_toReal_le_card (0 : Multiset (FTree → FLeaf))
    simp only [Multiset.card_zero, Nat.cast_zero, zero_div, zero_pow Params.forsTrees_pos.ne'] at h
    have hnt : yM (0 : Multiset (FTree → FLeaf)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one _)
    rw [← ENNReal.ofReal_toReal hnt, ENNReal.ofReal_eq_zero]; exact h
  have hN0 : yNU (0 : Multiset (FTree → FLeaf)) = 0 := by
    have hk1 : forsTrees - 1 ≠ 0 := by omega
    have h := yN_toReal_le_card (0 : Multiset (FTree → FLeaf))
    simp only [Multiset.card_zero, Nat.cast_zero, zero_div, zero_pow hk1, mul_zero] at h
    have hnt : yNU (0 : Multiset (FTree → FLeaf)) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le _)
    rw [← ENNReal.ofReal_toReal hnt, ENNReal.ofReal_eq_zero]; exact h
  split_ifs
  · rw [hM0, mul_zero]
  · rw [hN0, mul_zero]
  · unfold yZ; rw [hM0, hN0, add_zero, mul_zero]

theorem varMax_pos [Params] (var n : ℕ) (hn : 1 ≤ n) :
    0 < (varMax digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  have hM : (0 : ℚ) < yMMax digestBits totalHeight forsTrees forsHeight n := by
    unfold yMMax
    have hpos : (0 : ℚ) < ((n : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) := by
      have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    exact hpos.trans_le (le_rup _ 64)
  have hN : (0 : ℚ) < yNMax digestBits totalHeight forsTrees forsHeight n := by
    unfold yNMax
    have hpos : (0 : ℚ) < (forsTrees : ℚ) * ((n : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) *
        (2 : ℚ) ^ (digestBits - totalHeight) := by
      have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      have hk' : (0 : ℚ) < forsTrees := by exact_mod_cast Params.forsTrees_pos
      positivity
    exact hpos.trans_le (le_rup _ 64)
  unfold varMax
  split_ifs
  · exact_mod_cast hM
  · exact_mod_cast hN
  · unfold yZMax; push_cast; linarith [show (0 : ℝ) < yMMax digestBits totalHeight forsTrees forsHeight n by exact_mod_cast hM,
      show (0 : ℝ) < yNMax digestBits totalHeight forsTrees forsHeight n by exact_mod_cast hN]

theorem lawY_le_zero (k n w v : ℕ) (hwk : w ≤ k) (hvw : v ≤ w) :
    lawY k n w v ≤ lawY k n 0 0 := by
  unfold lawY
  simp only [Nat.sub_zero, pow_zero, mul_one]
  calc n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v
      ≤ n ^ (k - w) * n ^ (w - v) * n ^ v := by
        gcongr <;> omega
    _ = n ^ (k - w + (w - v) + v) := by rw [← pow_add, ← pow_add]
    _ = n ^ k := by congr 1; omega

theorem list_sum_range_eq_finset {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem list_all_range_iff {p : ℕ → Bool} {n : ℕ} :
    (List.range n).all p = true ↔ ∀ i < n, p i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem list_sum_getD_eq_finset {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
      simp [add_comm]

theorem list_map_zip_eq_finset {α β M : Type*} [AddCommMonoid M] (l1 : List α) (l2 : List β)
    (hlen : l1.length = l2.length) (a0 : α) (b0 : β) (f : α → β → M) :
    ((l1.zip l2).map fun p => f p.1 p.2).sum =
      ∑ i ∈ Finset.range l1.length, f (l1.getD i a0) (l2.getD i b0) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at hlen ⊢
  | cons a t1 ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b t2 =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
            ih t2 hlen]
          simp [add_comm]

theorem sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hnd : l.Nodup) (a0 : α) (f : α → M) :
    ∑ x ∈ l.toFinset, f x = ∑ i ∈ Finset.range l.length, f (l.getD i a0) := by
  rw [List.sum_toFinset _ hnd]
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih (List.nodup_cons.1 hnd).2]
      simp [add_comm]

theorem pR_tail_le (μ : ℝ≥0) (hμ45 : (μ : ℝ) < 45) (w44 : ℝ) (hw44 : pR (μ : ℝ) 44 ≤ w44) :
    ∑' j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal (w44 / (1 - (μ : ℝ) / 45)) := by
  have hμ0 : (0 : ℝ) ≤ μ := μ.2
  have h1m : 0 < 1 - (μ : ℝ) / 45 := by linarith
  have hterm : ∀ j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal (w44 * ((μ : ℝ) / 45) ^ j) := by
    intro j
    rw [poisW_eq_pR]
    refine ENNReal.ofReal_le_ofReal ?_
    induction j with
    | zero => simpa using hw44
    | succ j ih =>
        rw [show 44 + (j + 1) = (44 + j) + 1 by omega, pR_succ]
        have hden : (45 : ℝ) ≤ ((44 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
        have h1 : pR (μ : ℝ) (44 + j) * (μ : ℝ) / (((44 + j : ℕ) : ℝ) + 1) ≤ pR (μ : ℝ) (44 + j) * ((μ : ℝ) / 45) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hμ0 (by positivity) hden) (pR_nonneg hμ0 _)
        calc pR (μ : ℝ) (44 + j) * (μ : ℝ) / (((44 + j : ℕ) : ℝ) + 1)
            ≤ pR (μ : ℝ) (44 + j) * ((μ : ℝ) / 45) := h1
          _ ≤ (w44 * ((μ : ℝ) / 45) ^ j) * ((μ : ℝ) / 45) := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = w44 * ((μ : ℝ) / 45) ^ (j + 1) := by rw [pow_succ]; ring
  calc ∑' j : ℕ, poisW μ (44 + j)
      ≤ ∑' j : ℕ, ENNReal.ofReal (w44 * ((μ : ℝ) / 45) ^ j) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, w44 * ((μ : ℝ) / 45) ^ j) := by
        have hsum : Summable (fun j : ℕ => w44 * ((μ : ℝ) / 45) ^ j) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left w44
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ((pR_nonneg hμ0 44).trans hw44) (by positivity)) hsum]
    _ = ENNReal.ofReal (w44 / (1 - (μ : ℝ) / 45)) := by
        rw [_root_.tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith), ← div_eq_mul_inv]

theorem tsum_nat_split (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' n : ℕ, f n = (∑ n ∈ Finset.range N, f n) + ∑' j : ℕ, f (N + j) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun k => le_iSup_of_le k ?_
    rw [← Finset.sum_range_add]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · refine iSup_le fun k => ?_
    rw [← Finset.sum_range_add]
    exact le_iSup (fun m => ∑ n ∈ Finset.range m, f n) (N + k)

end Helpers

/-! ### Section 2: Soundness of `checkPoisEnv` -/

section PoisEnv

theorem varM1Hi_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM1Hi D H k a var n := by
  unfold varM1Hi
  split_ifs
  · unfold yM1Hi; exact (mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64)
  · unfold yN1Hi; exact (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1HiQ_nonneg a n) _)) (by positivity)).trans (le_rup _ 64)
  · unfold yZ1Hi
    exact add_nonneg
      ((mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64))
      ((mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1HiQ_nonneg a n) _)) (by positivity)).trans (le_rup _ 64))

theorem varM1Lo_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM1Lo D H k a var n := by
  unfold varM1Lo
  split_ifs
  · unfold yM1Lo; exact rdown_nonneg (mul_nonneg (pow_nonneg (p1LoQ_nonneg a n) _) (by positivity)) 64
  · unfold yN1Lo; exact rdown_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1LoQ_nonneg a n) _)) (by positivity)) 64
  · unfold yZ1Lo
    exact add_nonneg
      (rdown_nonneg (mul_nonneg (pow_nonneg (p1LoQ_nonneg a n) _) (by positivity)) 64)
      (rdown_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1LoQ_nonneg a n) _)) (by positivity)) 64)

theorem varM2Hi_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM2Hi D H k a var n := by
  unfold varM2Hi
  have hM : (0 : ℚ) ≤ yM2Hi D H k a n := by
    unfold yM2Hi; exact (mul_nonneg (pow_nonneg (p2HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64)
  have hN : (0 : ℚ) ≤ yN2Hi D H k a n := by
    unfold yN2Hi
    exact (mul_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p2HiQ_nonneg a n) _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (p2HiQ_nonneg a n) _)))
      (by positivity)).trans (le_rup _ 64)
  split_ifs
  · exact hM
  · exact hN
  · unfold yZ2Hi
    have hMN : (0 : ℚ) ≤ 2 * (k : ℚ) * (p1HiQ a n) * (p2HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (2 * (D - H)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (p1HiQ_nonneg a n))
        (pow_nonneg (p2HiQ_nonneg a n) _)) (by positivity)
    exact (add_nonneg (add_nonneg hM hMN) hN).trans (le_rup _ 64)

theorem cellDisjoint_sound [Params] {c₁ c₂ : UCell} (h : cellDisjoint c₁ c₂ = true) :
    c₁ ≠ c₂ ∧ ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k) := by
  unfold cellDisjoint at h
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  rcases h with h2 | h1
  · refine ⟨fun heq => h2 (congrArg Prod.snd heq), fun k ⟨hk1, hk2⟩ => h2 ?_⟩
    rcases c₁ with ⟨a₁, b₁, c₁', d₁, e₁⟩
    rcases c₂ with ⟨a₂, b₂, c₂', d₂, e₂⟩
    rcases hk1 with ⟨_, h51, h61, h71, h81, _⟩
    rcases hk2 with ⟨_, h52, h62, h72, h82, _⟩
    dsimp only at h51 h61 h71 h81 h52 h62 h72 h82 ⊢
    exact Prod.ext (h51.symm.trans h52) (Prod.ext (h61.symm.trans h62) (Prod.ext (h71.symm.trans h72) (h81.symm.trans h82)))
  · cases hc1 : c₁.1 <;> cases hc2 : c₂.1 <;> simp [hc1, hc2] at h1
    case some.some a b =>
      refine ⟨fun heq => h1 (Option.some.inj (hc1.symm.trans ((congrArg Prod.fst heq).trans hc2))),
        fun k ⟨hk1, hk2⟩ => h1 ?_⟩
      rcases hk1 with ⟨h41, _⟩; rcases hk2 with ⟨h42, _⟩
      rw [hc1] at h41; rw [hc2] at h42
      exact h41.symm.trans h42

theorem checkCellsDisjoint_sound [Params] : ∀ (cells : List UCell),
    checkCellsDisjoint cells = true →
    cells.Nodup ∧ ∀ c₁ ∈ cells, ∀ c₂ ∈ cells, c₁ ≠ c₂ → ∀ k, ¬(isCell c₁ k ∧ isCell c₂ k)
  | [], _ => ⟨List.nodup_nil, by simp⟩
  | c :: rest, h => by
      simp only [checkCellsDisjoint, Bool.and_eq_true, List.all_eq_true] at h
      have ⟨hnd, hrest⟩ := checkCellsDisjoint_sound rest h.2
      refine ⟨List.nodup_cons.2 ⟨fun hc => (cellDisjoint_sound (h.1 c hc)).1 rfl, hnd⟩, ?_⟩
      intro c₁ h1 c₂ h2 hne k
      rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact (cellDisjoint_sound (h.1 c₂ h2')).2 k
      · intro ⟨hk1, hk2⟩; exact (cellDisjoint_sound (h.1 c₁ h1')).2 k ⟨hk2, hk1⟩
      · exact hrest c₁ h1' c₂ h2' hne k

theorem smCut_le5 (c : UCell) : smCut c ≤ 5 := by unfold smCut; split_ifs <;> norm_num

theorem envPSmLo_pos_raw {env : PoisEnvCert} (h5 : (0 : ℚ) < env.pSmLo) (h4 : (0 : ℚ) < env.pSm3Lo) (c : UCell) :
    (0 : ℚ) < envPSmLo env c := by
  unfold envPSmLo; split_ifs <;> assumption

theorem envPSmHi_pos_raw {env : PoisEnvCert} (h5 : (0 : ℝ) < env.pSmHi) (h4 : (0 : ℝ) < env.pSm3Hi) (c : UCell) :
    (0 : ℝ) < envPSmHi env c := by
  unfold envPSmHi; split_ifs <;> assumption

theorem envPSmLo_le_raw {env : PoisEnvCert} {μ : ℝ≥0}
    (h5 : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSmK μ 5) (h4 : ENNReal.ofReal (env.pSm3Lo : ℝ) ≤ pSmK μ 4) (c : UCell) :
    ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK μ (smCut c) := by
  unfold envPSmLo smCut; split_ifs <;> assumption

theorem envPSmHi_ge_raw {env : PoisEnvCert} {μ : ℝ≥0}
    (h5 : pSmK μ 5 ≤ ENNReal.ofReal (env.pSmHi : ℝ)) (h4 : pSmK μ 4 ≤ ENNReal.ofReal (env.pSm3Hi : ℝ)) (c : UCell) :
    pSmK μ (smCut c) ≤ ENNReal.ofReal (envPSmHi env c : ℝ) := by
  unfold envPSmHi smCut; split_ifs <;> assumption

theorem cellMeanHi_sound_raw [Params] (env : PoisEnvCert) (μ : ℝ≥0)
    (hpW_nn : ∀ n < 5, (0 : ℚ) ≤ env.pW.getD n 0)
    (hpW_ge : ∀ n < 5, poisW μ n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ))
    (hpSmLo_pos : (0 : ℚ) < env.pSmLo) (hpSm3Lo_pos : (0 : ℚ) < env.pSm3Lo)
    (hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSmK μ 5)
    (hpSm3Lo : ENNReal.ofReal (env.pSm3Lo : ℝ) ≤ pSmK μ 4)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect μ c (fun d => ∑ l : Idx, varMark var (marksAt l d)) ≤
      ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) := by
  rw [cellExpect_sum_marks μ c hc (varMark var)]
  unfold cellMeanHi cellSumQ
  have hK5 : smCut c ≤ 5 := smCut_le5 c
  have hposQ : (0 : ℚ) < envPSmLo env c := envPSmLo_pos_raw hpSmLo_pos hpSm3Lo_pos c
  have hpos : (0 : ℝ) < envPSmLo env c := by exact_mod_cast hposQ
  have hpSmLo_c : ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK μ (smCut c) := envPSmLo_le_raw hpSmLo hpSm3Lo c
  have hm_nn : ∀ n, (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight var n :=
    fun n => by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n
  have hsm_le : smAvgK μ (smCut c) (varMark var) ≤
      ENNReal.ofReal (((List.range (smCut c)).map fun n =>
        (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℝ) := by
    unfold smAvgK
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      have hpC : pCondK μ (smCut c) n ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) := by
        unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpos]
        exact ENNReal.div_le_div (hpW_ge n hn5) hpSmLo_c
      calc pCondK μ (smCut c) n * avgN (varMark var) n 0
          ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) *
              ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
            mul_le_mul' hpC (avgN_varMark_le var n (by omega))
        _ = ENNReal.ofReal (((env.pW.getD n 0 / envPSmLo env c) *
              varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hpW_nn n hn5) hpos.le),
              Rat.cast_mul]
    · intro n hn
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn n hn5) hpos.le) (hm_nn n)
  have hsm_nn : (0 : ℝ) ≤ (((List.range (smCut c)).map fun n =>
      (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
    push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn n hn5) hpos.le) (hm_nn n)
  have h4 : (0 : ℝ) ≤ (n4Of c : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 4 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 4)
  have h6 : (0 : ℝ) ≤ (c.2.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 5 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 5)
  have h7 : (0 : ℝ) ≤ (c.2.2.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 6 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 6)
  have h8 : (0 : ℝ) ≤ (c.2.2.2.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 7 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 7)
  have h9 : (0 : ℝ) ≤ (c.2.2.2.2 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 8 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 8)
  have hrem : (0 : ℝ) ≤ ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ) *
      (((List.range (smCut c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) hsm_nn
  calc _ ≤ (n4Of c : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 4 : ℝ) +
        (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 5 : ℝ) +
        (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 6 : ℝ) +
        (c.2.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 7 : ℝ) +
        (c.2.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 8 : ℝ) +
        ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (((List.range (smCut c)).map fun n =>
            (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
        gcongr
        · exact avgN_varMark_le var 4 (by norm_num)
        · exact avgN_varMark_le var 5 (by norm_num)
        · exact avgN_varMark_le var 6 (by norm_num)
        · exact avgN_varMark_le var 7 (by norm_num)
        · exact avgN_varMark_le var 8 (by norm_num)
    _ = ENNReal.ofReal _ := by
        have hsmCut_eq : smCutQ c = smCut c := rfl
        have hn4_eq : n4OfQ c = n4Of c := rfl
        rw [cellSum] at hrem
        simp only [← ENNReal.ofReal_natCast, cellSum, hsmCut_eq, hn4_eq]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add h4 h6, ← ENNReal.ofReal_add (add_nonneg h4 h6) h7,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h4 h6) h7) h8,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h4 h6) h7) h8) h9,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg h4 h6) h7) h8) h9) hrem]
        congr 1; push_cast; rfl

theorem cellMeanLo_sound_raw [Params] (env : PoisEnvCert) (μ : ℝ≥0)
    (hpWLo_nn : ∀ n < 5, (0 : ℚ) ≤ env.pWLo.getD n 0)
    (hpWLo_le : ∀ n < 5, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW μ n)
    (hpSmHi_pos : (0 : ℝ) < env.pSmHi) (hpSm3Hi_pos : (0 : ℝ) < env.pSm3Hi)
    (hpSmHi : pSmK μ 5 ≤ ENNReal.ofReal (env.pSmHi : ℝ))
    (hpSm3Hi : pSmK μ 4 ≤ ENNReal.ofReal (env.pSm3Hi : ℝ))
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    ENNReal.ofReal (cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) ≤
      cellExpect μ c (fun d => ∑ l : Idx, varMark var (marksAt l d)) := by
  rw [cellExpect_sum_marks μ c hc (varMark var)]
  unfold cellMeanLo cellSumQ
  have hK5 : smCut c ≤ 5 := smCut_le5 c
  have hpos : (0 : ℝ) < envPSmHi env c := envPSmHi_pos_raw hpSmHi_pos hpSm3Hi_pos c
  have hpSmHi_c : pSmK μ (smCut c) ≤ ENNReal.ofReal (envPSmHi env c : ℝ) := envPSmHi_ge_raw hpSmHi hpSm3Hi c
  have hm_nn : ∀ n, (0 : ℝ) ≤ varM1Lo digestBits totalHeight forsTrees forsHeight var n :=
    fun n => by exact_mod_cast varM1Lo_nonneg digestBits totalHeight forsTrees forsHeight var n
  have hsm_ge : ENNReal.ofReal (((List.range (smCut c)).map fun n =>
      (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) ≤
      smAvgK μ (smCut c) (varMark var) := by
    unfold smAvgK
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      have hpC : ENNReal.ofReal ((env.pWLo.getD n 0 / envPSmHi env c : ℚ) : ℝ) ≤ pCondK μ (smCut c) n := by
        unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpos]
        exact ENNReal.div_le_div (hpWLo_le n hn5) hpSmHi_c
      rw [Rat.cast_mul, ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hpWLo_nn n hn5) hpos.le)]
      exact mul_le_mul' hpC (varM1Lo_le_avgN var n)
    · intro n hn
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn5) hpos.le) (hm_nn n)
  have hsm_nn : (0 : ℝ) ≤ (((List.range (smCut c)).map fun n =>
      (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
    push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn5) hpos.le) (hm_nn n)
  have h4 : (0 : ℝ) ≤ (n4Of c : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 4 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 4)
  have h6 : (0 : ℝ) ≤ (c.2.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 5 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 5)
  have h7 : (0 : ℝ) ≤ (c.2.2.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 6 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 6)
  have h8 : (0 : ℝ) ≤ (c.2.2.2.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 7 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 7)
  have h9 : (0 : ℝ) ≤ (c.2.2.2.2 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 8 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 8)
  have hrem : (0 : ℝ) ≤ ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ) *
      (((List.range (smCut c)).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) hsm_nn
  calc ENNReal.ofReal _
      = (n4Of c : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 4 : ℝ) +
        (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 5 : ℝ) +
        (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 6 : ℝ) +
        (c.2.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 7 : ℝ) +
        (c.2.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 8 : ℝ) +
        ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (((List.range (smCut c)).map fun n =>
            (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
        have hsmCut_eq : smCutQ c = smCut c := rfl
        have hn4_eq : n4OfQ c = n4Of c := rfl
        rw [cellSum] at hrem
        simp only [← ENNReal.ofReal_natCast, cellSum, hsmCut_eq, hn4_eq]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add h4 h6, ← ENNReal.ofReal_add (add_nonneg h4 h6) h7,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h4 h6) h7) h8,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h4 h6) h7) h8) h9,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg h4 h6) h7) h8) h9) hrem]
        congr 1; push_cast; rfl
    _ ≤ _ := by
        gcongr
        · exact varM1Lo_le_avgN var 4
        · exact varM1Lo_le_avgN var 5
        · exact varM1Lo_le_avgN var 6
        · exact varM1Lo_le_avgN var 7
        · exact varM1Lo_le_avgN var 8

theorem cellMeanLo_nonneg_raw (D H b k a var : ℕ) (env : PoisEnvCert)
    (hpWLo_nn : ∀ n < 5, (0 : ℚ) ≤ env.pWLo.getD n 0)
    (hpSmHi_pos : (0 : ℝ) < env.pSmHi) (hpSm3Hi_pos : (0 : ℝ) < env.pSm3Hi) (c : UCell) :
    (0 : ℝ) ≤ cellMeanLo D H b k a var env c := by
  unfold cellMeanLo
  have hK5 : smCutQ c ≤ 5 := by unfold smCutQ; split_ifs <;> norm_num
  have hpos : (0 : ℝ) < envPSmHi env c := envPSmHi_pos_raw hpSmHi_pos hpSm3Hi_pos c
  have hsm : (0 : ℝ) ≤ (((List.range (smCutQ c)).map fun n =>
      (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo D H k a var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
    push_cast
    exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn5) hpos.le)
      (by exact_mod_cast varM1Lo_nonneg D H k a var n)
  have hm : ∀ n, (0 : ℝ) ≤ varM1Lo D H k a var n := fun n => by exact_mod_cast varM1Lo_nonneg D H k a var n
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hm 4)) (mul_nonneg (Nat.cast_nonneg _) (hm 5)))
    (mul_nonneg (Nat.cast_nonneg _) (hm 6))) (mul_nonneg (Nat.cast_nonneg _) (hm 7)))
    (mul_nonneg (Nat.cast_nonneg _) (hm 8))) (mul_nonneg (Nat.cast_nonneg _) hsm)

theorem stirling_tail_sound [Params] (kMax jTail : ℕ) (mu tail : ℚ)
    (_hμ0 : 0 < mu) (hS2 : 2 ≤ signatureLimit + kMax)
    (hdel : 0 < (2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ))
    (heLo : 0 ≤ ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) / (2 * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) -
      ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) /
        (3 * ((signatureLimit + kMax - 1 : ℕ) : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ)))
    (ht0 : 0 < tail)
    (hstirl : ((2 ^ subtreeHeight : ℚ) * mu) * ((2 ^ subtreeHeight : ℚ) * mu) ≤
      tail * tail *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((628 / 100 : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        (expLow (((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) / (2 * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) -
          ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) /
            (3 * ((signatureLimit + kMax - 1 : ℕ) : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ))) jTail 64) ^ 2)
    (μ : ℝ≥0) (hμ_eq : (μ : ℝ) = (mu : ℝ)) :
    ∑ s ∈ Finset.range (signatureLimit + kMax),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ ENNReal.ofReal (tail : ℝ) := by
  set S := signatureLimit + kMax
  set m := S - 1
  set lam : ℝ≥0 := (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ
  have hlamR : (lam : ℝ) = ((2 ^ subtreeHeight : ℚ) * mu : ℚ) := by simp [lam, hμ_eq]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdelR : (0 : ℝ) < (lam : ℝ) - (m : ℝ) := by rw [hlamR]; exact_mod_cast hdel
  have hlam_gt : ((S - 1 : ℕ) : ℝ) < lam := by linarith only [hdelR]
  refine (pois_lower_tail_le lam S hS2 hlam_gt).trans (ENNReal.ofReal_le_ofReal ?_)
  set δ : ℝ := (lam : ℝ) - (m : ℝ) with hδ
  have hu0 : 0 ≤ δ / (m : ℝ) := div_nonneg hdelR.le hm_pos.le
  have h1u : (lam : ℝ) / (m : ℝ) = 1 + δ / (m : ℝ) := by rw [hδ]; field_simp [hm_pos.ne']; ring
  have hlog := log_one_add_le_cubic hu0
  have hexp_arg : -(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ)) ≤
      -(δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ))) := by
    rw [h1u]
    have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
    have halg : -(lam : ℝ) + (m : ℝ) + (m : ℝ) * (δ / (m : ℝ) - (δ / (m : ℝ)) ^ 2 / 2 + (δ / (m : ℝ)) ^ 3 / 3) =
        -(δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ))) := by
      rw [hδ]; field_simp [hm_pos.ne']; ring
    linarith only [hmul, halg]
  set eLoQ : ℚ := ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) / (2 * (m : ℚ)) -
    ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) *
      ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) / (3 * (m : ℚ) * (m : ℚ))
  have heLoR : (eLoQ : ℝ) = δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ)) := by
    simp only [eLoQ, hδ, hlamR]; push_cast; ring
  have he1 : (1 : ℝ) ≤ (expLow eLoQ jTail 64 : ℝ) := by exact_mod_cast one_le_expLow eLoQ jTail 64 heLo
  have he2 : (expLow eLoQ jTail 64 : ℝ) ≤ Real.exp (eLoQ : ℝ) := expLow_le eLoQ jTail 64 heLo
  have hexp_le : Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ))) ≤
      1 / (expLow eLoQ jTail 64 : ℝ) := by
    calc Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ)))
        ≤ Real.exp (-(eLoQ : ℝ)) := Real.exp_le_exp.2 (by linarith only [hexp_arg, heLoR])
      _ = 1 / Real.exp (eLoQ : ℝ) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (expLow eLoQ jTail 64 : ℝ) := one_div_le_one_div_of_le (by linarith only [he1]) he2
  have hpi : ((628 / 100 : ℚ) : ℝ) * (m : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hm_pos.le
    have := Real.pi_gt_d2; push_cast; linarith only [this]
  have hsqrt : Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) :=
    Real.sqrt_le_sqrt hpi
  have hsqrt_pos : 0 < Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) :=
    Real.sqrt_pos.2 (by push_cast; positivity)
  have hlam_pos : (0 : ℝ) < lam := lt_trans hm_pos hlam_gt
  have ht0R : (0 : ℝ) < tail := by exact_mod_cast ht0
  calc (lam : ℝ) / ((lam : ℝ) - (m : ℝ)) *
          Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ))) /
          Real.sqrt (2 * Real.pi * (m : ℝ))
      ≤ ((lam : ℝ) / δ) * (1 / (expLow eLoQ jTail 64 : ℝ)) /
          Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hsqrt_pos hsqrt
    _ ≤ (tail : ℝ) := by
        rw [div_le_iff₀ hsqrt_pos]
        have hstR : (lam : ℝ) ^ 2 ≤ (tail : ℝ) ^ 2 * δ ^ 2 * (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) *
            (expLow eLoQ jTail 64 : ℝ) ^ 2 := by
          have hq : (((2 ^ subtreeHeight : ℚ) * mu) * ((2 ^ subtreeHeight : ℚ) * mu) : ℝ) ≤
              ((tail * tail * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) *
                ((628 / 100 : ℚ) * (m : ℚ)) * (expLow eLoQ jTail 64) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hstirl
          have hlam_eq : (lam : ℝ) = (2 : ℝ) ^ subtreeHeight * (mu : ℝ) := by rw [hlamR]; push_cast; rfl
          have hdel_eq : δ = (2 : ℝ) ^ subtreeHeight * (mu : ℝ) - (m : ℝ) := by rw [hδ, hlam_eq]
          rw [hlam_eq, hdel_eq]; push_cast at hq ⊢; linarith only [hq]
        have hsq : ((lam : ℝ) / δ * (1 / (expLow eLoQ jTail 64 : ℝ))) ^ 2 ≤
            ((tail : ℝ) * Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ))) ^ 2 := by
          have hpi0 : 0 ≤ ((628 / 100 : ℚ) : ℝ) * (m : ℝ) := by push_cast; positivity
          rw [mul_pow, mul_pow, Real.sq_sqrt hpi0]
          have hden_pos : 0 < δ ^ 2 * (expLow eLoQ jTail 64 : ℝ) ^ 2 := by positivity
          have h1 : ((lam : ℝ) / δ) ^ 2 * (1 / (expLow eLoQ jTail 64 : ℝ)) ^ 2 =
              (lam : ℝ) ^ 2 / (δ ^ 2 * (expLow eLoQ jTail 64 : ℝ) ^ 2) := by
            rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one]
          rw [h1, div_le_iff₀ hden_pos]; linarith only [hstR]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

theorem cellExpect_varMark_le [Params] {env : PoisEnvCert} (hp : PoisEnvProps env)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d)) ≤
      ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) :=
  cellMeanHi_sound_raw env (envMu env) (fun n hn => hp.hpW_nn n (by omega)) (fun n hn => hp.hpW_ge n (by omega))
    hp.hpSmLo_pos hp.hpSm3Lo_pos hp.hpSmLo hp.hpSm3Lo var hc

theorem varBinHi_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varBinHi D H k a var n := by
  unfold varBinHi; dsimp only; split_ifs with h
  · exact le_rfl
  · linarith

theorem cellVarHi_nonneg [Params] (var : ℕ) (env : PoisEnvCert) (c : UCell) :
    (0 : ℚ) ≤ cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c := by
  unfold cellVarHi; dsimp only
  have hsmV : (0 : ℚ) ≤ (if ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM2Hi digestBits totalHeight forsTrees forsHeight var n).sum -
      (((List.range (smCutQ c)).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum) ^ 2 ≤ 0
      then 0 else ((List.range (smCutQ c)).map fun n => (env.pW.getD n 0 / envPSmLo env c) * varM2Hi digestBits totalHeight forsTrees forsHeight var n).sum -
      (((List.range (smCutQ c)).map fun n => (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum) ^ 2) := by
    split_ifs with h <;> linarith
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (varBinHi_nonneg _ _ _ _ var 4))
    (mul_nonneg (Nat.cast_nonneg _) (varBinHi_nonneg _ _ _ _ var 5)))
    (mul_nonneg (Nat.cast_nonneg _) (varBinHi_nonneg _ _ _ _ var 6)))
    (mul_nonneg (Nat.cast_nonneg _) (varBinHi_nonneg _ _ _ _ var 7)))
    (mul_nonneg (Nat.cast_nonneg _) (varBinHi_nonneg _ _ _ _ var 8)))
    (mul_nonneg (Nat.cast_nonneg _) hsmV)

/-- Second-moment upper bound: `E[(∑ X_l)^2] ≤ (E[∑ X_l])^2 + cellVarHi`. -/
theorem cellExpect_sum_sq_le_mean_sq_add_var [Params] (hk2 : 2 ≤ forsTrees)
    {env : PoisEnvCert} (hp : PoisEnvProps env)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect (envMu env) c (fun d => (∑ l : Idx, varMark var (marksAt l d)) ^ 2) ≤
      cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d)) ^ 2 +
        ENNReal.ofReal (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) := by
  set μ := envMu env
  set φ := varMark var
  have hK5 : smCut c ≤ 5 := smCut_le5 c
  have hsmCut_eq : smCutQ c = smCut c := rfl
  have hn4_eq : n4OfQ c = n4Of c := rfl
  have hcellSum_eq : cellSumQ c = cellSum c := rfl
  have hpSmLo_pos : (0 : ℝ) < envPSmLo env c := by exact_mod_cast envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c
  have hpSmLo_c : ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK μ (smCut c) := envPSmLo_le_raw hp.hpSmLo hp.hpSm3Lo c
  have hpSmHi_pos : (0 : ℝ) < envPSmHi env c := envPSmHi_pos_raw (by exact_mod_cast hp.hpSmHi_pos) (by exact_mod_cast hp.hpSm3Hi_pos) c
  have hpSmHi_c : pSmK μ (smCut c) ≤ ENNReal.ofReal (envPSmHi env c : ℝ) := envPSmHi_ge_raw hp.hpSmHi hp.hpSm3Hi c
  have hbin : ∀ n : ℕ, n ≤ 8 →
      avgN (fun Ms => φ Ms ^ 2) n 0 ≤
        avgN φ n 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
    intro n hn
    have hm1_nn : (0 : ℝ) ≤ varM1Lo digestBits totalHeight forsTrees forsHeight var n := by
      exact_mod_cast varM1Lo_nonneg digestBits totalHeight forsTrees forsHeight var n
    have hv_nn : (0 : ℝ) ≤ varBinHi digestBits totalHeight forsTrees forsHeight var n := by
      exact_mod_cast varBinHi_nonneg digestBits totalHeight forsTrees forsHeight var n
    have hleQ : varM2Hi digestBits totalHeight forsTrees forsHeight var n ≤
        varM1Lo digestBits totalHeight forsTrees forsHeight var n ^ 2 +
          varBinHi digestBits totalHeight forsTrees forsHeight var n := by
      unfold varBinHi; dsimp only; split_ifs with h <;> linarith
    calc avgN (fun Ms => φ Ms ^ 2) n 0
        ≤ ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
          avgN_varMark_sq_le hk2 var n (by omega)
      _ ≤ ENNReal.ofReal ((varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) ^ 2 +
            (varBinHi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hR : (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) ≤
              ((varM1Lo digestBits totalHeight forsTrees forsHeight var n ^ 2 +
                varBinHi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by exact_mod_cast hleQ
          simpa only [Rat.cast_add, Rat.cast_pow] using hR
      _ = ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) ^ 2 +
            ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
          rw [ENNReal.ofReal_add (sq_nonneg _) hv_nn, ENNReal.ofReal_pow hm1_nn]
      _ ≤ avgN φ n 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
          add_le_add (pow_le_pow_left' (varM1Lo_le_avgN var n) 2) le_rfl
  set smM2 : ℚ := ((List.range (smCutQ c)).map fun n =>
    (env.pW.getD n 0 / envPSmLo env c) * varM2Hi digestBits totalHeight forsTrees forsHeight var n).sum
  set smM1Lo : ℚ := ((List.range (smCutQ c)).map fun n =>
    (env.pWLo.getD n 0 / envPSmHi env c) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum
  set smV : ℚ := if smM2 - smM1Lo ^ 2 ≤ 0 then 0 else smM2 - smM1Lo ^ 2
  have hsmM2_le : smAvgK μ (smCut c) (fun Ms => φ Ms ^ 2) ≤ ENNReal.ofReal (smM2 : ℝ) := by
    unfold smAvgK
    simp only [smM2, hsmCut_eq]
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      have hpC : pCondK μ (smCut c) n ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) := by
        unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmLo_pos]
        exact ENNReal.div_le_div (hp.hpW_ge n (by omega)) hpSmLo_c
      calc pCondK μ (smCut c) n * avgN (fun Ms => φ Ms ^ 2) n 0
          ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) *
              ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
            mul_le_mul' hpC (avgN_varMark_sq_le hk2 var n (by omega))
        _ = ENNReal.ofReal (((env.pW.getD n 0 / envPSmLo env c) *
              varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le),
              Rat.cast_mul]
    · intro n hn
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      push_cast
      exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le)
        (by exact_mod_cast varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n)
  have hsmM1Lo_nn : (0 : ℝ) ≤ smM1Lo := by
    simp only [smM1Lo, hsmCut_eq]
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
    push_cast
    exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)
      (by exact_mod_cast varM1Lo_nonneg digestBits totalHeight forsTrees forsHeight var n)
  have hsmM1Lo_le : ENNReal.ofReal (smM1Lo : ℝ) ≤ smAvgK μ (smCut c) φ := by
    unfold smAvgK
    simp only [smM1Lo, hsmCut_eq]
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      have hpC : ENNReal.ofReal ((env.pWLo.getD n 0 / envPSmHi env c : ℚ) : ℝ) ≤ pCondK μ (smCut c) n := by
        unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmHi_pos]
        exact ENNReal.div_le_div (hp.hpWLo_le n (by omega)) hpSmHi_c
      calc ENNReal.ofReal (((env.pWLo.getD n 0 / envPSmHi env c) *
              varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ)
          = ENNReal.ofReal ((env.pWLo.getD n 0 / envPSmHi env c : ℚ) : ℝ) *
              ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
            rw [Rat.cast_mul, ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)]
        _ ≤ pCondK μ (smCut c) n * avgN φ n 0 := mul_le_mul' hpC (varM1Lo_le_avgN var n)
    · intro n hn
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
      push_cast
      exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)
        (by exact_mod_cast varM1Lo_nonneg digestBits totalHeight forsTrees forsHeight var n)
  have hsmV_nn : (0 : ℝ) ≤ smV := by
    have hq : (0 : ℚ) ≤ smV := by dsimp only [smV]; split_ifs with h <;> linarith
    exact_mod_cast hq
  have hsm_bin : smAvgK μ (smCut c) (fun Ms => φ Ms ^ 2) ≤
      smAvgK μ (smCut c) φ ^ 2 + ENNReal.ofReal (smV : ℝ) := by
    have hleQ : smM2 ≤ smM1Lo ^ 2 + smV := by dsimp only [smV]; split_ifs with h <;> linarith
    calc smAvgK μ (smCut c) (fun Ms => φ Ms ^ 2)
        ≤ ENNReal.ofReal (smM2 : ℝ) := hsmM2_le
      _ ≤ ENNReal.ofReal ((smM1Lo : ℝ) ^ 2 + (smV : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hR : (smM2 : ℝ) ≤ ((smM1Lo ^ 2 + smV : ℚ) : ℝ) := by exact_mod_cast hleQ
          simpa only [Rat.cast_add, Rat.cast_pow] using hR
      _ = ENNReal.ofReal (smM1Lo : ℝ) ^ 2 + ENNReal.ofReal (smV : ℝ) := by
          rw [ENNReal.ofReal_add (sq_nonneg _) hsmV_nn, ENNReal.ofReal_pow hsmM1Lo_nn]
      _ ≤ smAvgK μ (smCut c) φ ^ 2 + ENNReal.ofReal (smV : ℝ) :=
          add_le_add (pow_le_pow_left' hsmM1Lo_le 2) le_rfl
  have hdiag : cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d) ^ 2) ≤
      (∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2) +
        ENNReal.ofReal (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) := by
    rw [cellExpect_sum_marks μ c hc (fun Ms => φ Ms ^ 2), cellExpect_sum_sq_means μ c hc φ]
    have hv4 : (0 : ℝ) ≤ (n4Of c : ℝ) * varBinHi digestBits totalHeight forsTrees forsHeight var 4 :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast varBinHi_nonneg _ _ _ _ var 4)
    have hv5 : (0 : ℝ) ≤ (c.2.1 : ℝ) * varBinHi digestBits totalHeight forsTrees forsHeight var 5 :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast varBinHi_nonneg _ _ _ _ var 5)
    have hv6 : (0 : ℝ) ≤ (c.2.2.1 : ℝ) * varBinHi digestBits totalHeight forsTrees forsHeight var 6 :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast varBinHi_nonneg _ _ _ _ var 6)
    have hv7 : (0 : ℝ) ≤ (c.2.2.2.1 : ℝ) * varBinHi digestBits totalHeight forsTrees forsHeight var 7 :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast varBinHi_nonneg _ _ _ _ var 7)
    have hv8 : (0 : ℝ) ≤ (c.2.2.2.2 : ℝ) * varBinHi digestBits totalHeight forsTrees forsHeight var 8 :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast varBinHi_nonneg _ _ _ _ var 8)
    have hvrem : (0 : ℝ) ≤ ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ) * (smV : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hsmV_nn
    have hvar_eq : ENNReal.ofReal (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) =
        (n4Of c : ℝ≥0∞) * ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 4 : ℝ) +
        (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 5 : ℝ) +
        (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 6 : ℝ) +
        (c.2.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 7 : ℝ) +
        (c.2.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 8 : ℝ) +
        ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * ENNReal.ofReal (smV : ℝ) := by
      simp only [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add hv4 hv5, ← ENNReal.ofReal_add (add_nonneg hv4 hv5) hv6,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hv4 hv5) hv6) hv7,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg hv4 hv5) hv6) hv7) hv8,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg hv4 hv5) hv6) hv7) hv8) hvrem]
      congr 1
      unfold cellVarHi; dsimp only
      rw [hn4_eq, hcellSum_eq]
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, smV, smM2, smM1Lo]
    rw [hvar_eq]
    calc (n4Of c : ℝ≥0∞) * avgN (fun Ms => φ Ms ^ 2) 4 0 + (c.2.1 : ℝ≥0∞) * avgN (fun Ms => φ Ms ^ 2) 5 0 +
          (c.2.2.1 : ℝ≥0∞) * avgN (fun Ms => φ Ms ^ 2) 6 0 + (c.2.2.2.1 : ℝ≥0∞) * avgN (fun Ms => φ Ms ^ 2) 7 0 +
          (c.2.2.2.2 : ℝ≥0∞) * avgN (fun Ms => φ Ms ^ 2) 8 0 +
          ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK μ (smCut c) (fun Ms => φ Ms ^ 2)
        ≤ (n4Of c : ℝ≥0∞) * (avgN φ 4 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 4 : ℝ)) +
          (c.2.1 : ℝ≥0∞) * (avgN φ 5 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 5 : ℝ)) +
          (c.2.2.1 : ℝ≥0∞) * (avgN φ 6 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 6 : ℝ)) +
          (c.2.2.2.1 : ℝ≥0∞) * (avgN φ 7 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 7 : ℝ)) +
          (c.2.2.2.2 : ℝ≥0∞) * (avgN φ 8 0 ^ 2 + ENNReal.ofReal (varBinHi digestBits totalHeight forsTrees forsHeight var 8 : ℝ)) +
          ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * (smAvgK μ (smCut c) φ ^ 2 + ENNReal.ofReal (smV : ℝ)) := by
          gcongr
          · exact hbin 4 (by norm_num)
          · exact hbin 5 (by norm_num)
          · exact hbin 6 (by norm_num)
          · exact hbin 7 (by norm_num)
          · exact hbin 8 (by norm_num)
      _ = _ := by ring
  have hsq_eq := cellExpect_sum_sq_eq μ c hc φ
  have hmean_nt : cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cellExpect_varMark_le hp var hc)
  have hsum_sq_nt : (∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.2 fun l _ => ?_)
    have hl_le : cellExpect μ c (fun d => φ (marksAt l d)) ≤ cellExpect μ c (fun d => ∑ l' : Idx, φ (marksAt l' d)) :=
      cellExpect_mono μ c fun d => Finset.single_le_sum (f := fun l' => φ (marksAt l' d)) (fun _ _ => bot_le) (Finset.mem_univ l)
    exact ENNReal.pow_lt_top (lt_of_le_of_lt hl_le (lt_top_iff_ne_top.2 hmean_nt))
  rw [← ENNReal.add_le_add_iff_right hsum_sq_nt, hsq_eq]
  calc cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d) ^ 2) +
        cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) ^ 2
      ≤ ((∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2) +
          ENNReal.ofReal (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ)) +
        cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) ^ 2 := add_le_add hdiag le_rfl
    _ = (cellExpect μ c (fun d => ∑ l : Idx, φ (marksAt l d)) ^ 2 +
          ENNReal.ofReal (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ)) +
        ∑ l : Idx, cellExpect μ c (fun d => φ (marksAt l d)) ^ 2 := by ring

/-- Shifted centered second-moment bound for Cantelli's inequality: for `t ≥ 0`,
`E[(S - m + t)^2] ≤ cellVarHi + t^2`, where `m = E[S].toReal`. -/
theorem cellExpect_var_shift_le [Params] (hk2 : 2 ≤ forsTrees)
    {env : PoisEnvCert} (hp : PoisEnvProps env)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight)
    {t : ℝ} (ht : 0 ≤ t) :
    let E1 := cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d))
    let m : ℝ := E1.toReal
    cellExpect (envMu env) c (fun d =>
        ENNReal.ofReal (((∑ l : Idx, varMark var (marksAt l d)).toReal - m + t) ^ 2)) ≤
      ENNReal.ofReal ((cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) + t ^ 2) := by
  intro E1 m
  set μ := envMu env
  set φ := varMark var
  set vHi : ℝ := (cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ)
  have hvHi_nn : 0 ≤ vHi := by dsimp only [vHi]; exact_mod_cast cellVarHi_nonneg var env c
  have hE1_nt : E1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cellExpect_varMark_le hp var hc)
  have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
  have hE1_eq : ENNReal.ofReal m = E1 := ENNReal.ofReal_toReal hE1_nt
  have hS_nt : ∀ d, (∑ l : Idx, φ (marksAt l d)) ≠ ⊤ := fun d =>
    ne_of_lt (ENNReal.sum_lt_top.2 fun l _ => lt_top_iff_ne_top.2 (varMark_ne_top var _))
  -- Pointwise non-negative algebraic identity: `(S - m + t)^2 + 2*m*S + 2*m*t = S^2 + 2*t*S + m^2 + t^2`
  have hpt : ∀ d,
      ENNReal.ofReal (((∑ l : Idx, φ (marksAt l d)).toReal - m + t) ^ 2) +
        ENNReal.ofReal (2 * m) * (∑ l : Idx, φ (marksAt l d)) + ENNReal.ofReal (2 * m * t) =
      (∑ l : Idx, φ (marksAt l d)) ^ 2 +
        ENNReal.ofReal (2 * t) * (∑ l : Idx, φ (marksAt l d)) + ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (t ^ 2) := fun d => by
    set s : ℝ := (∑ l : Idx, φ (marksAt l d)).toReal
    have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
    have hs_eq : ∑ l : Idx, φ (marksAt l d) = ENNReal.ofReal s := (ENNReal.ofReal_toReal (hS_nt d)).symm
    rw [hs_eq, ← ENNReal.ofReal_pow hs_nn, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (by positivity)) (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)) (sq_nonneg _)]
    congr 1; ring
  have hsum_ce :
      cellExpect μ c (fun d => ENNReal.ofReal (((∑ l : Idx, φ (marksAt l d)).toReal - m + t) ^ 2)) +
        (ENNReal.ofReal (2 * m) * E1 + ENNReal.ofReal (2 * m * t)) =
      cellExpect μ c (fun d => (∑ l : Idx, φ (marksAt l d)) ^ 2) +
        ENNReal.ofReal (2 * t) * E1 + ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (t ^ 2) := by
    have h1 := congrArg (cellExpect μ c) (funext hpt)
    rw [cellExpect_add, cellExpect_add, cellExpect_const_mul, cellExpect_const,
      cellExpect_add, cellExpect_add, cellExpect_add, cellExpect_const_mul,
      cellExpect_const, cellExpect_const] at h1
    simpa only [add_assoc] using h1
  have hfin : ENNReal.ofReal (2 * m) * E1 + ENNReal.ofReal (2 * m * t) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE1_nt, ENNReal.ofReal_ne_top⟩
  have hsq_le := cellExpect_sum_sq_le_mean_sq_add_var hk2 hp var hc
  have h2mE : ENNReal.ofReal (2 * m) * E1 = E1 ^ 2 + E1 ^ 2 := by
    rw [← hE1_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hm_nn,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    congr 1; ring
  have h2mt : ENNReal.ofReal (2 * t) * E1 = ENNReal.ofReal (2 * m * t) := by
    rw [← hE1_eq, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hm2 : ENNReal.ofReal (m ^ 2) = E1 ^ 2 := by rw [← hE1_eq, ENNReal.ofReal_pow hm_nn]
  rw [← ENNReal.add_le_add_iff_right hfin, hsum_ce]
  calc cellExpect μ c (fun d => (∑ l : Idx, φ (marksAt l d)) ^ 2) +
        ENNReal.ofReal (2 * t) * E1 + ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (t ^ 2)
      ≤ (E1 ^ 2 + ENNReal.ofReal vHi) + ENNReal.ofReal (2 * t) * E1 + ENNReal.ofReal (m ^ 2) + ENNReal.ofReal (t ^ 2) :=
        add_le_add (add_le_add (add_le_add hsq_le le_rfl) le_rfl) le_rfl
    _ = (ENNReal.ofReal vHi + ENNReal.ofReal (t ^ 2)) + ((E1 ^ 2 + E1 ^ 2) + ENNReal.ofReal (2 * m * t)) := by
        rw [hm2, h2mt]; ring
    _ = ENNReal.ofReal (vHi + t ^ 2) + (ENNReal.ofReal (2 * m) * E1 + ENNReal.ofReal (2 * m * t)) := by
        rw [h2mE, ENNReal.ofReal_add hvHi_nn (sq_nonneg _)]

theorem checkPoisEnv_sound [Params] (hHD : totalHeight ≤ digestBits) (env : PoisEnvCert)
    (hok : checkPoisEnv digestBits totalHeight subtreeHeight forsTrees forsHeight signatureLimit env = true) :
    PoisEnvProps env := by
  unfold checkPoisEnv at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hμ0, hμ45⟩, hμs⟩, hb32⟩, hS2⟩, hdel⟩, heLo⟩, ht0⟩, ht1⟩, hstirl⟩,
      hpWlen⟩, hpWnn⟩, hpW0⟩, hpWstep⟩, hpWLolen⟩, hpWLonn⟩, hpWLo0⟩, hpWLostep⟩,
      hpSmHi_c⟩, hpSmLo_c⟩, hpSmLo0⟩, hpSmHi1⟩, hpSm3Hi_c⟩, hpSm3Lo_c⟩, hpSm3Lo0⟩, hpSm3Hi1⟩,
      hdisj_c⟩, hlenP⟩, hlenPLo⟩, hcells_c⟩,
      hrestP0⟩, hrestPb⟩, hmeanP_c⟩, hmeanC_c⟩, hrestP_nn⟩, hrestP_c⟩, hrestC_nn⟩, hrestC_c⟩
  have ⟨hnodup, hcells_disj⟩ := checkCellsDisjoint_sound env.cells hdisj_c
  have hN38 : signatureLimit < 2 ^ 38 := by
    have h1 : ((signatureLimit + env.kMax - 1 : ℕ) : ℚ) < (2 ^ 32 : ℚ) * 45 := by
      have h2b : (2 ^ subtreeHeight : ℚ) < (2 ^ 32 : ℚ) := by exact_mod_cast hb32
      have h3 : (2 ^ subtreeHeight : ℚ) * env.mu < (2 ^ 32 : ℚ) * 45 :=
        calc (2 ^ subtreeHeight : ℚ) * env.mu < (2 ^ 32 : ℚ) * env.mu := mul_lt_mul_of_pos_right h2b hμ0
          _ < (2 ^ 32 : ℚ) * 45 := mul_lt_mul_of_pos_left hμ45 (by norm_num)
      linarith only [hdel, h3]
    have h2 : signatureLimit + env.kMax - 1 < 2 ^ 32 * 45 := by exact_mod_cast h1
    omega
  have hμ0R : (0 : ℝ) < env.mu := by exact_mod_cast hμ0
  let μ : ℝ≥0 := envMu env
  have hμ_eq : (μ : ℝ) = (env.mu : ℝ) := max_eq_right hμ0R.le
  have hpois_tail := stirling_tail_sound env.kMax env.jTail env.mu env.tail hμ0 hS2 hdel heLo ht0 hstirl μ hμ_eq
  have hpW_nn' : ∀ n < 45, (0 : ℚ) ≤ env.pW.getD n 0 := fun n hn => by
    rw [List.all_eq_true] at hpWnn
    have hn' : n < env.pW.length := by omega
    rw [List.getD_eq_getElem _ _ hn']; exact of_decide_eq_true (hpWnn _ (List.getElem_mem hn'))
  have hpW_step' : ∀ n < 44, env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0 :=
    fun n hn => of_decide_eq_true (list_all_range_iff.1 hpWstep n hn)
  have hpW_geR : ∀ n < 45, pR (μ : ℝ) n ≤ (env.pW.getD n 0 : ℝ) := by
    rw [hμ_eq]; intro n hn
    induction n with
    | zero =>
        unfold pR; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have he1 : (1 : ℝ) ≤ (expLow env.mu env.jExp 64 : ℝ) := by exact_mod_cast one_le_expLow env.mu env.jExp 64 hμ0.le
        have he2 : (expLow env.mu env.jExp 64 : ℝ) ≤ Real.exp (env.mu : ℝ) := expLow_le env.mu env.jExp 64 hμ0.le
        have h1 : (1 : ℝ) ≤ (env.pW.getD 0 0 : ℝ) * (expLow env.mu env.jExp 64 : ℝ) := by exact_mod_cast hpW0
        rw [Real.exp_neg]
        calc (Real.exp (env.mu : ℝ))⁻¹ ≤ (expLow env.mu env.jExp 64 : ℝ)⁻¹ := inv_anti₀ (by linarith) he2
          _ ≤ (env.pW.getD 0 0 : ℝ) := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    | succ n ih =>
        rw [pR_succ]
        have hih := ih (by omega)
        have hst : (env.pW.getD n 0 : ℝ) * (env.mu : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) * (env.pW.getD (n + 1) 0 : ℝ) := by
          exact_mod_cast hpW_step' n (by omega)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hst' : (env.pW.getD n 0 : ℝ) * (env.mu : ℝ) ≤ (env.pW.getD (n + 1) 0 : ℝ) * ((n : ℝ) + 1) := by
          push_cast at hst; linarith
        exact (mul_le_mul_of_nonneg_right hih hμ0R.le).trans hst'
  have hpW_ge : ∀ n < 45, poisW μ n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) :=
    fun n hn => by rw [poisW_eq_pR]; exact ENNReal.ofReal_le_ofReal (hpW_geR n hn)
  have hpWLo_nn' : ∀ n < 10, (0 : ℚ) ≤ env.pWLo.getD n 0 := fun n hn => by
    rw [List.all_eq_true] at hpWLonn
    have hn' : n < env.pWLo.length := by omega
    rw [List.getD_eq_getElem _ _ hn']; exact of_decide_eq_true (hpWLonn _ (List.getElem_mem hn'))
  have hpWLo_step' : ∀ n < 9, ((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu :=
    fun n hn => of_decide_eq_true (list_all_range_iff.1 hpWLostep n hn)
  have hpWLo_leR : ∀ n < 10, (env.pWLo.getD n 0 : ℝ) ≤ pR (μ : ℝ) n := by
    rw [hμ_eq]; intro n hn
    induction n with
    | zero =>
        unfold pR; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have he := exp_le_expUp env.mu env.sExp 128 hμ0.le hμs
        have h1 : (env.pWLo.getD 0 0 : ℝ) * (expUp env.mu env.sExp 128 : ℝ) ≤ 1 := by exact_mod_cast hpWLo0
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left he (by exact_mod_cast hpWLo_nn' 0 (by omega))).trans h1
    | succ n ih =>
        rw [pR_succ]
        have hih := ih (by omega)
        have hst : (((n + 1 : ℕ) : ℝ)) * (env.pWLo.getD (n + 1) 0 : ℝ) ≤ (env.pWLo.getD n 0 : ℝ) * (env.mu : ℝ) := by
          exact_mod_cast hpWLo_step' n (by omega)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hst' : (env.pWLo.getD (n + 1) 0 : ℝ) * ((n : ℝ) + 1) ≤ (env.pWLo.getD n 0 : ℝ) * (env.mu : ℝ) := by
          push_cast at hst; linarith
        exact hst'.trans (mul_le_mul_of_nonneg_right hih hμ0R.le)
  have hpWLo_le : ∀ n < 10, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW μ n :=
    fun n hn => by rw [poisW_eq_pR]; exact ENNReal.ofReal_le_ofReal (hpWLo_leR n hn)
  have hpSmHi : pSmK μ 5 ≤ ENNReal.ofReal (env.pSmHi : ℝ) := by
    unfold pSmK
    calc ∑ n ∈ Finset.range 5, poisW μ n
        ≤ ∑ n ∈ Finset.range 5, ENNReal.ofReal (env.pW.getD n 0 : ℝ) :=
          Finset.sum_le_sum fun n hn => hpW_ge n (by have := Finset.mem_range.1 hn; omega)
      _ = ENNReal.ofReal (((List.range 5).map fun n => env.pW.getD n 0).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ENNReal.ofReal (env.pSmHi : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSmHi_c)
  have hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSmK μ 5 := by
    unfold pSmK
    calc ENNReal.ofReal (env.pSmLo : ℝ)
        ≤ ENNReal.ofReal (((List.range 5).map fun n => env.pWLo.getD n 0).sum : ℚ) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSmLo_c)
      _ = ∑ n ∈ Finset.range 5, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpWLo_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ∑ n ∈ Finset.range 5, poisW μ n :=
          Finset.sum_le_sum fun n hn => hpWLo_le n (by have := Finset.mem_range.1 hn; omega)
  have hpSmHi_pos : (0 : ℝ) < env.pSmHi := by
    have h1 : (0 : ℝ) < env.pSmLo := by exact_mod_cast hpSmLo0
    have h2 : ENNReal.ofReal (env.pSmLo : ℝ) ≤ ENNReal.ofReal (env.pSmHi : ℝ) := hpSmLo.trans hpSmHi
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_eq_zero.2 hle] at h2
    exact (ENNReal.ofReal_pos.2 h1).not_ge h2
  have hpSm3Hi : pSmK μ 4 ≤ ENNReal.ofReal (env.pSm3Hi : ℝ) := by
    unfold pSmK
    calc ∑ n ∈ Finset.range 4, poisW μ n
        ≤ ∑ n ∈ Finset.range 4, ENNReal.ofReal (env.pW.getD n 0 : ℝ) :=
          Finset.sum_le_sum fun n hn => hpW_ge n (by have := Finset.mem_range.1 hn; omega)
      _ = ENNReal.ofReal (((List.range 4).map fun n => env.pW.getD n 0).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ENNReal.ofReal (env.pSm3Hi : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSm3Hi_c)
  have hpSm3Lo : ENNReal.ofReal (env.pSm3Lo : ℝ) ≤ pSmK μ 4 := by
    unfold pSmK
    calc ENNReal.ofReal (env.pSm3Lo : ℝ)
        ≤ ENNReal.ofReal (((List.range 4).map fun n => env.pWLo.getD n 0).sum : ℚ) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSm3Lo_c)
      _ = ∑ n ∈ Finset.range 4, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpWLo_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ∑ n ∈ Finset.range 4, poisW μ n :=
          Finset.sum_le_sum fun n hn => hpWLo_le n (by have := Finset.mem_range.1 hn; omega)
  have hpSm3Hi_pos : (0 : ℝ) < env.pSm3Hi := by
    have h1 : (0 : ℝ) < env.pSm3Lo := by exact_mod_cast hpSm3Lo0
    have h2 : ENNReal.ofReal (env.pSm3Lo : ℝ) ≤ ENNReal.ofReal (env.pSm3Hi : ℝ) := hpSm3Lo.trans hpSm3Hi
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_eq_zero.2 hle] at h2
    exact (ENNReal.ofReal_pos.2 h1).not_ge h2
  have hcells_all : ∀ i < env.cells.length,
      cellSum (env.cells.getD i defUCell) ≤ 2 ^ subtreeHeight ∧
      (0 : ℚ) ≤ env.cellPLo.getD i 0 ∧
      ENNReal.ofReal (env.cellPLo.getD i 0 : ℝ) ≤ cellProb μ (env.cells.getD i defUCell) ∧
      cellProb μ (env.cells.getD i defUCell) ≤ ENNReal.ofReal (env.cellP.getD i 0 : ℝ) := by
    intro i hi
    have hci := list_all_range_iff.1 hcells_c i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hci
    rcases hci with ⟨⟨⟨hcsum, hplo0⟩, hplo_le⟩, hphi_ge⟩
    set c := env.cells.getD i defUCell
    have hcsum' : cellSum c ≤ 2 ^ subtreeHeight := hcsum
    have he32 : 2 ^ subtreeHeight - cellSum c < 2 ^ 32 := by omega
    have hpSmHi_c_pos : (0 : ℝ) < envPSmHi env c := envPSmHi_pos_raw hpSmHi_pos hpSm3Hi_pos c
    have hpSmLo_c_pos : (0 : ℚ) < envPSmLo env c := envPSmLo_pos_raw hpSmLo0 hpSm3Lo0 c
    have hpSmHi_c_le : pSmK μ (smCut c) ≤ ENNReal.ofReal (envPSmHi env c : ℝ) := envPSmHi_ge_raw hpSmHi hpSm3Hi c
    have hpSmLo_c_ge : ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK μ (smCut c) := envPSmLo_le_raw hpSmLo hpSm3Lo c
    have hpSm_toR : (pSmK μ (smCut c)).toReal ≤ (envPSmHi env c : ℝ) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpSmHi_c_le
      rwa [ENNReal.toReal_ofReal hpSmHi_c_pos.le] at h1
    have hpSmLo_toR : (envPSmLo env c : ℝ) ≤ (pSmK μ (smCut c)).toReal := by
      have h1 := ENNReal.toReal_mono (pSmK_ne_top μ (smCut c)) hpSmLo_c_ge
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hpSmLo_c_pos.le)] at h1
    have hpowUp : pSmK μ (smCut c) ^ (2 ^ subtreeHeight - cellSum c) ≤
        ENNReal.ofReal (powUpQ 128 (envPSmHi env c) (2 ^ subtreeHeight - cellSum c) : ℝ) := by
      rw [← ENNReal.ofReal_toReal (pSmK_ne_top μ (smCut c)), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (powUpQ_ge 128 ENNReal.toReal_nonneg hpSm_toR he32)
    have hpowLo : ENNReal.ofReal (powLoQ 128 (envPSmLo env c) (2 ^ subtreeHeight - cellSum c) : ℝ) ≤
        pSmK μ (smCut c) ^ (2 ^ subtreeHeight - cellSum c) := by
      rw [← ENNReal.ofReal_toReal (pSmK_ne_top μ (smCut c)), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (powLoQ_le 128 hpSmLo_c_pos.le hpSmLo_toR he32)
    refine ⟨hcsum', hplo0, ?_, ?_⟩
    · refine (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hplo_le)).trans ?_
      have hn4_eq : n4OfQ c = n4Of c := rfl
      unfold cellProb cellCount cellCountQ cellSumQ cellSum
      simp only [chooseFast_eq_choose, hn4_eq]
      have h04 : (0 : ℝ) ≤ env.pWLo.getD 4 0 := by exact_mod_cast hpWLo_nn' 4 (by norm_num)
      have h06 : (0 : ℝ) ≤ env.pWLo.getD 5 0 := by exact_mod_cast hpWLo_nn' 5 (by norm_num)
      have h07 : (0 : ℝ) ≤ env.pWLo.getD 6 0 := by exact_mod_cast hpWLo_nn' 6 (by norm_num)
      have h08 : (0 : ℝ) ≤ env.pWLo.getD 7 0 := by exact_mod_cast hpWLo_nn' 7 (by norm_num)
      have h09 : (0 : ℝ) ≤ env.pWLo.getD 8 0 := by exact_mod_cast hpWLo_nn' 8 (by norm_num)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow h04, ENNReal.ofReal_pow h06, ENNReal.ofReal_pow h07, ENNReal.ofReal_pow h08, ENNReal.ofReal_pow h09]
      simp only [ENNReal.ofReal_natCast]
      gcongr
      · exact hpWLo_le 4 (by norm_num)
      · exact hpWLo_le 5 (by norm_num)
      · exact hpWLo_le 6 (by norm_num)
      · exact hpWLo_le 7 (by norm_num)
      · exact hpWLo_le 8 (by norm_num)
      · exact hpowLo
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hphi_ge))
      have hn4_eq : n4OfQ c = n4Of c := rfl
      unfold cellProb cellCount cellCountQ cellSumQ cellSum
      simp only [chooseFast_eq_choose, hn4_eq]
      have h04 : (0 : ℝ) ≤ env.pW.getD 4 0 := by exact_mod_cast hpW_nn' 4 (by norm_num)
      have h06 : (0 : ℝ) ≤ env.pW.getD 5 0 := by exact_mod_cast hpW_nn' 5 (by norm_num)
      have h07 : (0 : ℝ) ≤ env.pW.getD 6 0 := by exact_mod_cast hpW_nn' 6 (by norm_num)
      have h08 : (0 : ℝ) ≤ env.pW.getD 7 0 := by exact_mod_cast hpW_nn' 7 (by norm_num)
      have h09 : (0 : ℝ) ≤ env.pW.getD 8 0 := by exact_mod_cast hpW_nn' 8 (by norm_num)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow h04, ENNReal.ofReal_pow h06, ENNReal.ofReal_pow h07, ENNReal.ofReal_pow h08, ENNReal.ofReal_pow h09]
      simp only [ENNReal.ofReal_natCast]
      gcongr
      · exact hpW_ge 4 (by norm_num)
      · exact hpW_ge 5 (by norm_num)
      · exact hpW_ge 6 (by norm_num)
      · exact hpW_ge 7 (by norm_num)
      · exact hpW_ge 8 (by norm_num)
      · exact hpowUp
  have hcells_sum : ∀ c ∈ env.cells, cellSum c ≤ 2 ^ subtreeHeight := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have := (hcells_all i hi).1; rwa [List.getD_eq_getElem _ _ hi] at this
  have hrestProb : 1 - ∑ c ∈ env.cells.toFinset, cellProb μ c ≤ ENNReal.ofReal (env.restProb : ℝ) := by
    have hsum_ge : ENNReal.ofReal (env.cellPLo.sum : ℝ) ≤ ∑ c ∈ env.cells.toFinset, cellProb μ c := by
      rw [sum_toFinset_of_nodup env.cells hnodup defUCell, list_sum_getD_eq_finset, hlenPLo,
        Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
          exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)]
      exact Finset.sum_le_sum fun i hi => (hcells_all i (Finset.mem_range.1 hi)).2.2.1
    have hsum_nn : (0 : ℝ) ≤ env.cellPLo.sum := by
      rw [list_sum_getD_eq_finset, hlenPLo, Rat.cast_sum]
      exact Finset.sum_nonneg fun i hi => by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1
    calc 1 - ∑ c ∈ env.cells.toFinset, cellProb μ c
        ≤ 1 - ENNReal.ofReal (env.cellPLo.sum : ℝ) := tsub_le_tsub_left hsum_ge 1
      _ = ENNReal.ofReal (1 - (env.cellPLo.sum : ℝ)) := by rw [ENNReal.ofReal_sub 1 hsum_nn, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (env.restProb : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hrestPb)
  have htail44 : ∑' j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) := by
    have h1 := pR_tail_le μ (by rw [hμ_eq]; exact_mod_cast hμ45) (env.pW.getD 44 0 : ℝ) (hpW_geR 44 (by norm_num))
    rwa [hμ_eq] at h1
  have h1m45 : (0 : ℝ) < 1 - (env.mu : ℝ) / 45 := by
    have h45 : (env.mu : ℝ) < 45 := by simpa using (Rat.cast_lt (K := ℝ)).2 hμ45
    linarith
  have hmeanPTot : poisIID μ (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 ≤
      ENNReal.ofReal (env.meanPTot : ℝ) := by
    have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) = fun d => ∑ l : Idx, varMark 0 (marksAt l d) := by
      funext d; exact (sum_varMark_eq hHD 0 d).symm
    rw [hrew, poisIID_sum_marks μ (varMark 0), tsum_nat_split _ 44]
    have hhead : ∑ n ∈ Finset.range 44, poisW μ n * avgN (varMark 0) n 0 ≤
        ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun n hn => ?_
        have hn44 : n < 44 := Finset.mem_range.1 hn
        calc poisW μ n * avgN (varMark 0) n 0
            ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) * ENNReal.ofReal (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
              mul_le_mul' (hpW_ge n (by omega)) (by simpa [varM1Hi] using avgN_varMark_le 0 n (by omega))
          _ = ENNReal.ofReal ((env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) := by
              rw [← ENNReal.ofReal_mul (by exact_mod_cast hpW_nn' n (by omega)), Rat.cast_mul]
      · intro n hn
        have hn44 : n < 44 := Finset.mem_range.1 hn
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have htail : ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 0) (44 + j) 0 ≤
        ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      have hbd : ∀ n, avgN (varMark 0) n 0 ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) := fun n =>
        (avgN_mono (fun Ms => by unfold varMark; simp only [↓reduceIte]; exact mul_le_of_le_one_right' (yM_le_one Ms)) n 0).trans
          (le_of_eq (avgN_const _ n 0))
      calc ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 0) (44 + j) 0
          ≤ ∑' j : ℕ, poisW μ (44 + j) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            tsum_le_tsum fun j => mul_le_mul_right (hbd _) _
        _ = (∑' j : ℕ, poisW μ (44 + j)) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) *
              ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul' htail44 (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl))
        _ = _ := by
            rw [← ENNReal.ofReal_mul (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le)]
            congr 1; push_cast; rfl
    have hhead_nn : (0 : ℝ) ≤ (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum]
      exact Finset.sum_nonneg fun n hn => by
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have htail_nn : (0 : ℝ) ≤ (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le) (by positivity)
    calc ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * _
        ≤ ENNReal.ofReal ((2 : ℝ) ^ subtreeHeight) *
            (ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) +
              ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ)) :=
          mul_le_mul' (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl)) (add_le_add hhead htail)
      _ = ENNReal.ofReal (((2 ^ subtreeHeight : ℚ) *
            (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum +
              (env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight)) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add hhead_nn htail_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; rfl
      _ ≤ ENNReal.ofReal (env.meanPTot : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmeanP_c)
  have hmeanCTot : poisIID μ (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 ≤
      ENNReal.ofReal (env.meanCTot : ℝ) := by
    have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) = fun d => ∑ l : Idx, varMark 1 (marksAt l d) := by
      funext d; exact (sum_varMark_eq hHD 1 d).symm
    rw [hrew, poisIID_sum_marks μ (varMark 1), tsum_nat_split _ 44]
    have hhead : ∑ n ∈ Finset.range 44, poisW μ n * avgN (varMark 1) n 0 ≤
        ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun n hn => ?_
        have hn44 : n < 44 := Finset.mem_range.1 hn
        calc poisW μ n * avgN (varMark 1) n 0
            ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) * ENNReal.ofReal (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
              mul_le_mul' (hpW_ge n (by omega)) (by simpa [varM1Hi] using avgN_varMark_le 1 n (by omega))
          _ = ENNReal.ofReal ((env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) := by
              rw [← ENNReal.ofReal_mul (by exact_mod_cast hpW_nn' n (by omega)), Rat.cast_mul]
      · intro n hn
        have hn44 : n < 44 := Finset.mem_range.1 hn
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 1 n)
    have htail : ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 1) (44 + j) 0 ≤
        ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      have hbd : ∀ n, avgN (varMark 1) n 0 ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞) := fun n =>
        (avgN_mono (fun Ms => by unfold varMark; simp only [one_ne_zero, ↓reduceIte]; exact mul_le_mul_right (yNU_le Ms) _) n 0).trans
          (le_of_eq (avgN_const _ n 0))
      calc ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 1) (44 + j) 0
          ≤ ∑' j : ℕ, poisW μ (44 + j) * (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞)) :=
            tsum_le_tsum fun j => mul_le_mul_right (hbd _) _
        _ = (∑' j : ℕ, poisW μ (44 + j)) * (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞)) := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) *
              ENNReal.ofReal ((forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul' htail44 (le_of_eq (by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; push_cast; ring))
        _ = _ := by
            rw [← ENNReal.ofReal_mul (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le)]
            congr 1; push_cast; ring
    have hhead_nn : (0 : ℝ) ≤ (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum]
      exact Finset.sum_nonneg fun n hn => by
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 1 n)
    have htail_nn : (0 : ℝ) ≤ (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le) (Nat.cast_nonneg _)) (by positivity)
    calc ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * _
        ≤ ENNReal.ofReal ((2 : ℝ) ^ subtreeHeight) *
            (ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) +
              ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ)) :=
          mul_le_mul' (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl)) (add_le_add hhead htail)
      _ = ENNReal.ofReal (((2 ^ subtreeHeight : ℚ) *
            (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum +
              (env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight)) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add hhead_nn htail_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (env.meanCTot : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmeanC_c)
  have hrest_helper : ∀ (var : ℕ) (f : Multiset View → ℝ≥0∞) (meanQ restQ : ℚ),
      (∀ d, f d = ∑ l : Idx, varMark var (marksAt l d)) →
      poisIID μ (avgK f) 0 ≤ ENNReal.ofReal (meanQ : ℝ) →
      meanQ - ((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum ≤ restQ →
      poisIID μ (avgK f) 0 - ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f ≤ ENNReal.ofReal (restQ : ℝ) := by
    intro var f meanQ restQ hf hmean hrc
    have hsum_lo : ENNReal.ofReal (((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) ≤
        ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f := by
      rw [list_map_zip_eq_finset env.cells env.cellPLo hlenPLo.symm defUCell 0
          (fun c q => q * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c),
        sum_toFinset_of_nodup env.cells hnodup defUCell, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast (hcells_all i hi').2.1)]
        refine mul_le_mul' (hcells_all i hi').2.2.1 ?_
        have hfun : f = fun d => ∑ l : Idx, varMark var (marksAt l d) := funext hf
        rw [hfun]
        exact cellMeanLo_sound_raw env μ (fun n hn => hpWLo_nn' n (by omega)) (fun n hn => hpWLo_le n (by omega))
          hpSmHi_pos hpSm3Hi_pos hpSmHi hpSm3Hi var (hcells_all i hi').1
      · intro i hi
        rw [Rat.cast_mul]
        exact mul_nonneg (by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)
          (cellMeanLo_nonneg_raw digestBits totalHeight subtreeHeight forsTrees forsHeight var env
            (fun n hn => hpWLo_nn' n (by omega)) hpSmHi_pos hpSm3Hi_pos _)
    have hsum_nn : (0 : ℝ) ≤ (((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) := by
      rw [list_map_zip_eq_finset env.cells env.cellPLo hlenPLo.symm defUCell 0
          (fun c q => q * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c),
        Rat.cast_sum]
      exact Finset.sum_nonneg fun i hi => by
        rw [Rat.cast_mul]
        exact mul_nonneg (by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)
          (cellMeanLo_nonneg_raw digestBits totalHeight subtreeHeight forsTrees forsHeight var env
            (fun n hn => hpWLo_nn' n (by omega)) hpSmHi_pos hpSm3Hi_pos _)
    calc poisIID μ (avgK f) 0 - ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f
        ≤ ENNReal.ofReal (meanQ : ℝ) -
            ENNReal.ofReal (((env.cells.zip env.cellPLo).map fun p =>
              p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) :=
          tsub_le_tsub hmean hsum_lo
      _ = ENNReal.ofReal ((meanQ : ℝ) -
            (((env.cells.zip env.cellPLo).map fun p =>
              p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ)) :=
          (ENNReal.ofReal_sub _ hsum_nn).symm
      _ ≤ ENNReal.ofReal (restQ : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hrc)
  exact {
    hμ_pos := hμ0, hμ_eq := hμ_eq,
    htail_pos := ht0, htail_lt1 := ht1, hpois_tail := hpois_tail,
    hpW_len := hpWlen, hpW_nn := hpW_nn', hpW_ge := hpW_ge,
    hpWLo_len := hpWLolen, hpWLo_nn := hpWLo_nn', hpWLo_le := hpWLo_le,
    hpSmLo_pos := hpSmLo0, hpSmHi_le1 := hpSmHi1, hpSmHi_pos := hpSmHi_pos,
    hpSmHi := hpSmHi, hpSmLo := hpSmLo,
    hpSm3Lo_pos := hpSm3Lo0, hpSm3Hi_le1 := hpSm3Hi1, hpSm3Hi_pos := hpSm3Hi_pos,
    hpSm3Hi := hpSm3Hi, hpSm3Lo := hpSm3Lo,
    hb32 := hb32, hN38 := hN38,
    hcells_nodup := hnodup, hcells_disj := hcells_disj, hcells_sum := hcells_sum,
    hcellP_len := hlenP, hcellPLo_len := hlenPLo,
    hcellP_ge := fun i hi => (hcells_all i hi).2.2.2,
    hcellPLo_nn := fun i hi => (hcells_all i hi).2.1,
    hcellPLo_le := fun i hi => (hcells_all i hi).2.2.1,
    hrestProb_nn := hrestP0, hrestProb := hrestProb,
    hmeanPTot := hmeanPTot, hmeanCTot := hmeanCTot,
    hrestP_nn := hrestP_nn,
    hrestP := hrest_helper 0 _ env.meanPTot env.restP (fun d => (sum_varMark_eq hHD 0 d).symm) hmeanPTot hrestP_c,
    hrestC_nn := hrestC_nn,
    hrestC := hrest_helper 1 _ env.meanCTot env.restC (fun d => (sum_varMark_eq hHD 1 d).symm) hmeanCTot hrestC_c
  }

end PoisEnv

/-! ### Section 3: Soundness of `checkChernoff`, `checkDeltaCand`, and `checkHingeTable` -/

section Chernoff

theorem quadPosExcess_nonneg [Params] (var n sM : ℕ) (t : ℚ) (ht : 0 ≤ t)
    (htM : t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ sM) :
    (0 : ℚ) ≤ quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t := by
  unfold quadPosExcess
  split_ifs with hn0
  · exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    have hym_pos : (0 : ℝ) < varMax digestBits totalHeight forsTrees forsHeight var n := varMax_pos var n hn1
    have hym_posQ : (0 : ℚ) < varMax digestBits totalHeight forsTrees forsHeight var n := by exact_mod_cast hym_pos
    have htm_nn : 0 ≤ t * varMax digestBits totalHeight forsTrees forsHeight var n := mul_nonneg ht hym_posQ.le
    have hexp : Real.exp ((t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) ≤
        (expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 128 : ℝ) :=
      exp_le_expUp _ sM 128 htm_nn htM
    have ha2_nnR : (0 : ℝ) ≤ ((expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 128 - 1 -
        t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by
      have hlin := Real.add_one_le_exp ((t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ)
      push_cast at hlin hexp ⊢; linarith
    have ha2_nn : (0 : ℚ) ≤ (expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 128 - 1 -
        t * varMax digestBits totalHeight forsTrees forsHeight var n) /
        (varMax digestBits totalHeight forsTrees forsHeight var n *
         varMax digestBits totalHeight forsTrees forsHeight var n) := by
      have hnum : (0 : ℚ) ≤ expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 128 - 1 -
          t * varMax digestBits totalHeight forsTrees forsHeight var n := by exact_mod_cast ha2_nnR
      exact div_nonneg hnum (mul_nonneg hym_posQ.le hym_posQ.le)
    exact (add_nonneg
      (mul_nonneg ht (varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))
      (mul_nonneg ha2_nn (varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))).trans (le_rup _ 64)

theorem quadPosExcess_sound [Params] (hk2 : 2 ≤ forsTrees) (var n sM : ℕ) (hn : n ≤ 255) (t : ℚ)
    (ht : 0 < t)
    (htM : t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ sM) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal))) n 0 ≤
      1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold quadPosExcess; simp only [↓reduceIte, Rat.cast_zero, ENNReal.ofReal_zero, add_zero]
    change ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var 0).toReal)) ≤ 1
    rw [varMark_zero_eq hk2 var]; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    set ymQ : ℚ := varMax digestBits totalHeight forsTrees forsHeight var n
    have hym_pos : (0 : ℝ) < ymQ := varMax_pos var n hn1
    have hym_posQ : (0 : ℚ) < ymQ := by exact_mod_cast hym_pos
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have htm_nn : 0 ≤ t * ymQ := mul_nonneg ht.le hym_posQ.le
    have hexp : Real.exp ((t : ℝ) * (ymQ : ℝ)) ≤ (expUp (t * ymQ) sM 128 : ℝ) := by
      simpa [Rat.cast_mul] using exp_le_expUp (t * ymQ) sM 128 htm_nn htM
    set a2Q : ℚ := (expUp (t * ymQ) sM 128 - 1 - t * ymQ) / (ymQ * ymQ)
    have ha2_ge : (Real.exp ((t : ℝ) * (ymQ : ℝ)) - 1 - (t : ℝ) * (ymQ : ℝ)) / (ymQ : ℝ) ^ 2 ≤ (a2Q : ℝ) := by
      simp only [a2Q, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, sq]
      exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hym_pos.le hym_pos.le)
    have ha2_nn : (0 : ℝ) ≤ a2Q := by
      have hlin := Real.add_one_le_exp ((t : ℝ) * (ymQ : ℝ))
      exact (div_nonneg (by linarith) (sq_nonneg _)).trans ha2_ge
    have hpw : ∀ Ms : Multiset (FTree → FLeaf), Ms.card = n + (0 : Multiset (FTree → FLeaf)).card →
        ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal)) ≤
          1 + ENNReal.ofReal (t : ℝ) * varMark var Ms + ENNReal.ofReal (a2Q : ℝ) * varMark var Ms ^ 2 := by
      intro Ms hMs
      simp only [Multiset.card_zero, add_zero] at hMs
      have hleM : (varMark var Ms).toReal ≤ (ymQ : ℝ) := by
        dsimp only [ymQ]; rw [← hMs]; exact varMark_toReal_le_varMax var Ms
      have hq := exp_le_quad_pos ht0.le ENNReal.toReal_nonneg hleM hym_pos
      have hq2 : Real.exp ((t : ℝ) * (varMark var Ms).toReal) ≤
          1 + (t : ℝ) * (varMark var Ms).toReal + (a2Q : ℝ) * (varMark var Ms).toReal ^ 2 :=
        hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha2_ge (sq_nonneg _)))
      refine (ENNReal.ofReal_le_ofReal hq2).trans ?_
      have hnt := varMark_ne_top var Ms
      rw [ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg ht0.le ENNReal.toReal_nonneg))
          (mul_nonneg ha2_nn (sq_nonneg _)),
        ENNReal.ofReal_add zero_le_one (mul_nonneg ht0.le ENNReal.toReal_nonneg),
        ENNReal.ofReal_one, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_mul ha2_nn,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
    calc avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal))) n 0
        ≤ avgN (fun Ms => 1 + ENNReal.ofReal (t : ℝ) * varMark var Ms +
            ENNReal.ofReal (a2Q : ℝ) * varMark var Ms ^ 2) n 0 := avgN_mono_card n 0 hpw
      _ = 1 + ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 +
            ENNReal.ofReal (a2Q : ℝ) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := by
          rw [avgN_add, avgN_add, avgN_const, avgN_const_mul, avgN_const_mul]
      _ ≤ 1 + ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) +
            ENNReal.ofReal (a2Q : ℝ) * ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
          gcongr
          · exact avgN_varMark_le var n hn
          · exact avgN_varMark_sq_le hk2 var n hn
      _ = 1 + ENNReal.ofReal ((t : ℝ) * (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) +
            (a2Q : ℝ) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
          rw [add_assoc, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul ha2_nn,
            ← ENNReal.ofReal_add (mul_nonneg ht0.le (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))
              (mul_nonneg ha2_nn (by exact_mod_cast varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))]
      _ ≤ 1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t : ℝ) := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          unfold quadPosExcess; rw [ite_eq_right hn0]
          have hq := le_rup (t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
            a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n) 64
          have hR : ((t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
              a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) ≤
              (rup (t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
                a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n) 64 : ℝ) := by exact_mod_cast hq
          simpa [a2Q, ymQ, Rat.cast_add, Rat.cast_mul] using hR

theorem κE_toReal_eq [Params] : κE.toReal = (2 : ℝ)⁻¹ ^ totalHeight := by
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  rw [hκ_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, inv_pow]

theorem two_pow_mul_κE_toReal [Params] (hHD : totalHeight ≤ digestBits) :
    (2 : ℝ) ^ digestBits * κE.toReal = (2 : ℝ) ^ (digestBits - totalHeight) := by
  rw [κE_toReal_eq, inv_pow, ← pow_sub₀ (2 : ℝ) (by norm_num) hHD]

theorem classLawPosMGF_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (n sM : ℕ) (hn2 : 2 ≤ n) (t : ℚ) (ht : 0 < t)
    (htM : t * (lawY forsTrees n 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ sM) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark 0 Ms).toReal))) n 0 ≤
      ENNReal.ofReal (classLawPosMGF digestBits totalHeight forsTrees forsHeight n sM t : ℝ) := by
  set F : ℝ → ℝ := fun u => Real.exp ((t : ℝ) * (2 : ℝ) ^ digestBits * u)
  have hF0 : ∀ u, 0 ≤ F u := fun _ => (Real.exp_pos _).le
  have hFm : Monotone F := fun u₁ u₂ hle =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (mul_nonneg (by exact_mod_cast ht.le) (by positivity)))
  have hfun : (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark 0 Ms).toReal))) =
      fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) := by
    funext Ms; congr 2
    simp only [F, varMark, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h2 := two_pow_mul_κE_toReal hHD
    calc (t : ℝ) * ((2 : ℝ) ^ (digestBits - totalHeight) * (yM Ms).toReal)
        = (t : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) * (yM Ms).toReal) := by rw [h2]
      _ = (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) := by ring
  rw [hfun]
  refine (avgN_classLaw forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFm).trans (ENNReal.ofReal_le_ofReal ?_)
  set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
  set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
  have hscR : ∀ y : ℕ, (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
      ((t * (y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
    have h2 := two_pow_mul_κE_toReal hHD
    simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (t : ℝ) * (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
    rw [h1, h2]
  have hscQ_nn : (0 : ℚ) ≤ scQ := by unfold scQ; positivity
  have hlaw_mem : ∀ p ∈ lawStates 4, p.1 ≤ forsTrees ∧ p.2 ≤ p.1 := fun p hp => by
    unfold lawStates at hp
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨w, hw, v, hv, rfl⟩
    omega
  have hs1_le : ((lawStates 4).map fun p =>
      (lawWt forsTrees forsHeight n p.1 p.2 : ℝ) *
        F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum ≤
      (((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) * expUp (t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ) sM 64).sum : ℚ) := by
    rw [Rat.cast_list_sum, List.map_map]
    refine List.Forall₂.sum_le_sum ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, F, hscR]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have ⟨hwk, hvw⟩ := hlaw_mem p hp
    have hy_le : (lawY forsTrees n p.1 p.2 : ℚ) ≤ (lawY forsTrees n 0 0 : ℚ) := by
      exact_mod_cast lawY_le_zero forsTrees n p.1 p.2 hwk hvw
    have hlt : t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ < (2 : ℚ) ^ sM :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le ht.le) hscQ_nn).trans_lt htM
    simpa [Rat.cast_mul, Rat.cast_natCast] using exp_le_expUp _ sM 64 (by positivity) hlt
  have heT_le : F (κE.toReal * (lawY forsTrees n 4 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) ≤
      (expUp (t * (lawY forsTrees n 4 0 : ℚ) * scQ) sM 64 : ℝ) := by
    simp only [F, hscR]
    have hy_le : (lawY forsTrees n 4 0 : ℚ) ≤ (lawY forsTrees n 0 0 : ℚ) := by
      exact_mod_cast lawY_le_zero forsTrees n 4 0 hk4 (Nat.zero_le 4)
    have hlt : t * (lawY forsTrees n 4 0 : ℚ) * scQ < (2 : ℚ) ^ sM :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le ht.le) hscQ_nn).trans_lt htM
    simpa [Rat.cast_mul, Rat.cast_natCast] using exp_le_expUp _ sM 64 (by positivity) hlt
  have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
  have hden_pos : (0 : ℝ) < denQ := by rw [← hdenR]; positivity
  calc _ ≤ (((((lawStates 4).map fun p =>
          (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) * expUp (t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ) sM 64).sum +
        (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℚ) *
          expUp (t * (lawY forsTrees n 4 0 : ℚ) * scQ) sM 64) / denQ : ℚ) : ℝ) := by
        rw [hdenR, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right (add_le_add hs1_le (mul_le_mul_of_nonneg_left heT_le (Nat.cast_nonneg _))) hden_pos.le
    _ ≤ (classLawPosMGF digestBits totalHeight forsTrees forsHeight n sM t : ℝ) := by
        unfold classLawPosMGF; dsimp only; exact Rat.cast_le.2 (le_rup _ 64)

theorem quadNegDeficit_nonneg (D H k a var n : ℕ) (t : ℚ) :
    (0 : ℚ) ≤ quadNegDeficit D H k a var n t := by
  unfold quadNegDeficit
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]
  · rw [ite_eq_right hn0]
    dsimp only
    split_ifs with hle
    · exact le_rfl
    · exact rdown_nonneg (le_of_not_ge hle) 64

theorem quadNegDeficit_sound [Params] (hk2 : 2 ≤ forsTrees) (var n : ℕ) (hn : n ≤ 255) (t : ℚ) (ht : 0 < t) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
      ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n t : ℝ) ≤ 1 := by
  have hle1 : avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 ≤ 1 := by
    calc avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0
        ≤ avgN (fun _ => (1 : ℝ≥0∞)) n 0 := avgN_mono (fun Ms => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
              have : 0 ≤ (t : ℝ) * (varMark var Ms).toReal := mul_nonneg (by exact_mod_cast ht.le) ENNReal.toReal_nonneg
              linarith))) n 0
      _ = 1 := avgN_const 1 n 0
  unfold quadNegDeficit
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]; simpa using hle1
  · rw [ite_eq_right hn0]
    dsimp only
    split_ifs with hd
    · simpa using hle1
    · have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
      have hpw : ∀ Ms : Multiset (FTree → FLeaf),
          ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal))) + ENNReal.ofReal (t : ℝ) * varMark var Ms ≤
            1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * varMark var Ms ^ 2 := fun Ms => by
        have hz : 0 ≤ (t : ℝ) * (varMark var Ms).toReal := mul_nonneg ht0.le ENNReal.toReal_nonneg
        have hq := exp_neg_le_quad hz
        have hq' : Real.exp (-((t : ℝ) * (varMark var Ms).toReal)) + (t : ℝ) * (varMark var Ms).toReal ≤
            1 + ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2 := by
          have : ((t : ℝ) * (varMark var Ms).toReal) ^ 2 / 2 = ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2 := by ring
          linarith
        have hnt := varMark_ne_top var Ms
        calc ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal))) + ENNReal.ofReal (t : ℝ) * varMark var Ms
            = ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)) + (t : ℝ) * (varMark var Ms).toReal) := by
              rw [ENNReal.ofReal_add (Real.exp_pos _).le hz, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_toReal hnt]
          _ ≤ ENNReal.ofReal (1 + ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2) := ENNReal.ofReal_le_ofReal hq'
          _ = 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * varMark var Ms ^ 2 := by
              rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) (sq_nonneg _)),
                ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
      have havg : avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
            ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 ≤
          1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := by
        rw [← avgN_const_mul, ← avgN_add, ← avgN_const (U := FTree → FLeaf) 1 n 0, ← avgN_const_mul, ← avgN_add]
        exact avgN_mono hpw n 0
      set dQ : ℚ := t * varM1Lo digestBits totalHeight forsTrees forsHeight var n -
        (t * t / 2) * varM2Hi digestBits totalHeight forsTrees forsHeight var n
      have hd_pos : 0 ≤ dQ := le_of_not_ge hd
      have hrd_le : (rdown dQ 64 : ℝ) ≤ (dQ : ℝ) := by exact_mod_cast rdown_le dQ 64
      have hrd_nn : (0 : ℝ) ≤ rdown dQ 64 := by exact_mod_cast rdown_nonneg hd_pos 64
      have hm2_nn : (0 : ℝ) ≤ ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
        mul_nonneg (by positivity) (by exact_mod_cast varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n)
      have hsum_le : ENNReal.ofReal (rdown dQ 64 : ℝ) +
            ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) ≤
          ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := by
        calc _ = ENNReal.ofReal ((rdown dQ 64 : ℝ) + ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) :=
              (ENNReal.ofReal_add hrd_nn hm2_nn).symm
          _ ≤ ENNReal.ofReal ((t : ℝ) * (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hdR : (dQ : ℝ) = (t : ℝ) * (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) -
                  ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
                simp only [dQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, sq]
              linarith
          _ = ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
              ENNReal.ofReal_mul ht0.le
          _ ≤ ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := mul_le_mul_right (varM1Lo_le_avgN var n) _
      have htot : (avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
            ENNReal.ofReal (rdown dQ 64 : ℝ)) +
            ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) ≤
          1 + ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
        calc _ = avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                (ENNReal.ofReal (rdown dQ 64 : ℝ) +
                  ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ))) := by ring
          _ ≤ avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := add_le_add le_rfl hsum_le
          _ ≤ 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := havg
          _ ≤ 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) *
                ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
              add_le_add le_rfl (mul_le_mul_right (avgN_varMark_sq_le hk2 var n hn) _)
          _ = 1 + ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 htot

theorem classLawNegMGF_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (n jE : ℕ) (hn2 : 2 ≤ n) (t : ℚ) (ht : 0 < t) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark 0 Ms).toReal)))) n 0 ≤
      ENNReal.ofReal (classLawNegMGF digestBits totalHeight forsTrees forsHeight n jE t : ℝ) := by
  set F : ℝ → ℝ := fun u => Real.exp (-((t : ℝ) * (2 : ℝ) ^ digestBits * u))
  have hF0 : ∀ u, 0 ≤ F u := fun _ => (Real.exp_pos _).le
  have hFa : Antitone F := fun u₁ u₂ hle =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hle (mul_nonneg (by exact_mod_cast ht.le) (by positivity))))
  have hfun : (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark 0 Ms).toReal)))) =
      fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) := by
    funext Ms; congr 3
    simp only [varMark, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h2 := two_pow_mul_κE_toReal hHD
    calc (t : ℝ) * ((2 : ℝ) ^ (digestBits - totalHeight) * (yM Ms).toReal)
        = (t : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) * (yM Ms).toReal) := by rw [h2]
      _ = (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) := by ring
  rw [hfun]
  refine (avgN_classLaw_antitone forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFa).trans (ENNReal.ofReal_le_ofReal ?_)
  set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
  set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
  have hscR : ∀ y : ℕ, (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
      ((t * (y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
    have h2 := two_pow_mul_κE_toReal hHD
    simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (t : ℝ) * (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
    rw [h1, h2]
  have hs1_le : ((List.range 4).map fun w =>
      (lawWt forsTrees forsHeight n w 0 : ℝ) *
        F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum ≤
      (((List.range 4).map fun w =>
        (lawWt forsTrees forsHeight n w 0 : ℚ) / expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64).sum : ℚ) := by
    rw [Rat.cast_list_sum, List.map_map]
    refine List.Forall₂.sum_le_sum ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro w _
    simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast, F, hscR]
    have harg_nn : 0 ≤ t * (lawY forsTrees n w 0 : ℚ) * scQ := by unfold scQ; positivity
    have he1 : (1 : ℝ) ≤ (expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64 : ℝ) := by
      exact_mod_cast one_le_expLow _ jE 64 harg_nn
    have he2 := expLow_le (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64 harg_nn
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) he2
  have hFzero : F 0 = 1 := by simp [F]
  have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
  have hden_pos : (0 : ℝ) < denQ := by rw [← hdenR]; positivity
  calc _ ≤ (((((List.range 4).map fun w =>
          (lawWt forsTrees forsHeight n w 0 : ℚ) / expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64).sum +
        (((2 ^ forsHeight) ^ (n * forsTrees) - ((List.range 4).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℚ)) /
        denQ : ℚ) : ℝ) := by
        rw [hFzero, mul_one, hdenR, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right (add_le_add hs1_le le_rfl) hden_pos.le
    _ ≤ (classLawNegMGF digestBits totalHeight forsTrees forsHeight n jE t : ℝ) := by
        unfold classLawNegMGF; dsimp only; exact Rat.cast_le.2 (le_rup _ 64)

/-- Helper for `decide (k = 0) || (0 ≤ m && b ≤ m)` implying `avg^k ≤ ofReal (if k = 0 then 1 else m ^ k)`. -/
theorem mgf_pow_branch {a : ℝ≥0∞} {b m : ℚ} {k : ℕ}
    (hb : a ≤ ENNReal.ofReal (b : ℝ))
    (hok : (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true) :
    a ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right hk0]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok
    have h1 : a ≤ ENNReal.ofReal (m : ℝ) := hb.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hok.2))
    rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast hok.1)]
    exact pow_le_pow_left' h1 k

/-- Helper for `decide (k = 0) || (0 ≤ m && b ≤ m)` implying `avg^k ≤ ofReal (if k = 0 then 1 else powUpQ 64 m k)`. -/
theorem mgf_powUp_branch {a : ℝ≥0∞} {b m : ℚ} {k : ℕ} (hk32 : k < 2 ^ 32)
    (hb : a ≤ ENNReal.ofReal (b : ℝ))
    (hok : (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true) :
    a ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else powUpQ 64 m k : ℚ) : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right hk0]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok
    have h1 : a ≤ ENNReal.ofReal (m : ℝ) := hb.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hok.2))
    have hnt : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have htoR : a.toReal ≤ (m : ℝ) := by
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hok.1)] at h2
    rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (powUpQ_ge 64 ENNReal.toReal_nonneg htoR hk32)

theorem mgf_powUp_nonneg {k : ℕ} {m b : ℚ} (hk32 : k < 2 ^ 32)
    (hok : (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true) :
    (0 : ℝ) ≤ ((if k = 0 then (1 : ℚ) else powUpQ 64 m k : ℚ) : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right hk0]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok
    exact (pow_nonneg (by exact_mod_cast hok.1 : (0 : ℝ) ≤ m) k).trans
      (powUpQ_ge 64 (by exact_mod_cast hok.1) le_rfl hk32)

/-- Variable mark with optional 5-cap (`isCap5 = true` and `var = 0` uses `yMCap5`). -/
noncomputable def varMarkCap [Params] (var : ℕ) (isCap5 : Bool) (Xs : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  if isCap5 && decide (var = 0) then ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * yMCap5 Xs
  else varMark var Xs

theorem varMarkCap_false [Params] (var : ℕ) (Xs : Multiset (FTree → FLeaf)) :
    varMarkCap var false Xs = varMark var Xs := rfl

theorem varMarkCap_le_varMark [Params] (var : ℕ) (isCap5 : Bool) (Xs : Multiset (FTree → FLeaf)) :
    varMarkCap var isCap5 Xs ≤ varMark var Xs := by
  unfold varMarkCap
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, rfl⟩
    unfold varMark; simp only [↓reduceIte]
    exact mul_le_mul_right (yMCap5_le_yM Xs) _
  · exact le_rfl

theorem varMarkCap_ne_top [Params] (var : ℕ) (isCap5 : Bool) (Xs : Multiset (FTree → FLeaf)) :
    varMarkCap var isCap5 Xs ≠ ⊤ :=
  ne_top_of_le_ne_top (varMark_ne_top var Xs) (varMarkCap_le_varMark var isCap5 Xs)

theorem varMarkCap_eq_of_card_le5 [Params] (var : ℕ) (isCap5 : Bool) (Xs : Multiset (FTree → FLeaf))
    (hc : Xs.card ≤ 5) : varMarkCap var isCap5 Xs = varMark var Xs := by
  unfold varMarkCap
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨_, rfl⟩
    unfold varMark; simp only [↓reduceIte, yMCap5_eq_of_card_le5 Xs hc]
  · rfl

theorem avgN_congr_card {U : Type} [Fintype U] [Nonempty U] (f g : Multiset U → ℝ≥0∞) :
    ∀ (n : ℕ) (X : Multiset U), (∀ Xs, Xs.card = X.card + n → f Xs = g Xs) → avgN f n X = avgN g n X
  | 0, X, h => h X (by simp)
  | n + 1, X, h => by
      simp only [avgN]; congr 1; funext u
      refine avgN_congr_card f g n (X + {u}) fun Xs hcard => h Xs ?_
      simp only [Multiset.card_add, Multiset.card_singleton] at hcard
      omega

theorem avgN_varMarkCap_eq_of_le5 [Params] (var : ℕ) (isCap5 : Bool) (n : ℕ) (hn : n ≤ 5)
    (Φ : ℝ≥0∞ → ℝ≥0∞) :
    avgN (fun Xs => Φ (varMarkCap var isCap5 Xs)) n 0 = avgN (fun Xs => Φ (varMark var Xs)) n 0 :=
  avgN_congr_card _ _ n 0 fun Xs hc => by
    simp only [Multiset.card_zero, zero_add] at hc
    rw [varMarkCap_eq_of_card_le5 var isCap5 Xs (by omega)]

theorem varMarkCap_toReal_le_yMMax5 [Params] (Xs : Multiset (FTree → FLeaf)) :
    (varMarkCap 0 true Xs).toReal ≤ (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) := by
  have hle : varMarkCap 0 true Xs ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * yM5Max := by
    unfold varMarkCap; simp only [Bool.true_and, decide_true, ↓reduceIte]
    exact mul_le_mul_right (yMCap5_le_yM5Max Xs) _
  have hnt : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * yM5Max ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) yM5Max_ne_top
  have htoR : (varMarkCap 0 true Xs).toReal ≤ (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * yM5Max).toReal :=
    ENNReal.toReal_mono hnt hle
  refine htoR.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  unfold yM5Max
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℝ) ^ (digestBits - totalHeight) * ((5 : ℝ) / (2 : ℝ) ^ forsHeight) ^ forsTrees =
      ((((5 : ℚ) / (2 : ℚ) ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
    push_cast; ring
  rw [hmul]
  unfold yMMax
  exact Rat.cast_le.2 (le_rup _ 64)

theorem sum_varMarkCap_eq [Params] (hHD : totalHeight ≤ digestBits) (d : Multiset View) :
    ∑ l : Idx, varMarkCap 0 true (marksAt l d) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceCap5 d := by
  unfold varMarkCap priceCap5 H0.κE landing
  simp only [Bool.true_and, decide_true, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.card_fin, ← mul_assoc, ← mul_assoc]
  congr 1
  have h2H_pos : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have h2H_nt : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞)⁻¹ =
      ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  rw [mul_assoc ((2 ^ digestBits : ℕ) : ℝ≥0∞), hmul,
    show ((2 ^ digestBits : ℕ) : ℝ≥0∞) = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * ((2 ^ totalHeight : ℕ) : ℝ≥0∞) by
      norm_cast; rw [← pow_add, Nat.sub_add_cancel hHD],
    mul_assoc, ENNReal.mul_inv_cancel h2H_pos h2H_nt, mul_one]

theorem cellExpect_varMarkCap_le [Params] {env : PoisEnvCert} (hp : PoisEnvProps env) (var : ℕ) (isCap5 : Bool)
    {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect (envMu env) c (fun d => ∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) ≤
      ENNReal.ofReal (cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c : ℝ) := by
  by_cases hcap : isCap5 && decide (var = 0)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    rcases hcap with ⟨rfl, rfl⟩
    rw [cellExpect_sum_marks (envMu env) c hc (varMarkCap 0 true)]
    have h4 : avgN (varMarkCap 0 true) 4 0 ≤ ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight 0 4 : ℝ) := by
      change avgN (fun Xs => id (varMarkCap 0 true Xs)) 4 0 ≤ _
      rw [avgN_varMarkCap_eq_of_le5 0 true 4 (by norm_num) id]; exact avgN_varMark_le 0 4 (by norm_num)
    have h5 : avgN (varMarkCap 0 true) 5 0 ≤ ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight 0 5 : ℝ) := by
      change avgN (fun Xs => id (varMarkCap 0 true Xs)) 5 0 ≤ _
      rw [avgN_varMarkCap_eq_of_le5 0 true 5 (by norm_num) id]; exact avgN_varMark_le 0 5 (by norm_num)
    have hbig : ∀ n, avgN (varMarkCap 0 true) n 0 ≤ ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) := fun n => by
      calc avgN (varMarkCap 0 true) n 0
          ≤ avgN (fun _ => ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ)) n 0 :=
            avgN_mono (fun Xs => by
              rw [← ENNReal.ofReal_toReal (varMarkCap_ne_top 0 true Xs)]
              exact ENNReal.ofReal_le_ofReal (varMarkCap_toReal_le_yMMax5 Xs)) n 0
        _ = ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) := avgN_const _ n 0
    have hsm : smAvgK (envMu env) (smCut c) (varMarkCap 0 true) ≤
        ENNReal.ofReal (((List.range (smCut c)).map fun n =>
          (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum : ℚ) := by
      unfold smAvgK
      have hK5 : smCut c ≤ 5 := smCut_le5 c
      have hpSmLo_posQ : (0 : ℚ) < envPSmLo env c := envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c
      have hpSmLo_pos : (0 : ℝ) < envPSmLo env c := by exact_mod_cast hpSmLo_posQ
      have hpSmLo_c : ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK (envMu env) (smCut c) :=
        envPSmLo_le_raw hp.hpSmLo hp.hpSm3Lo c
      rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun n hn => ?_
        have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
        have hpC : pCondK (envMu env) (smCut c) n ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) := by
          unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmLo_pos]
          exact ENNReal.div_le_div (hp.hpW_ge n (by omega)) hpSmLo_c
        have havg_eq : avgN (varMarkCap 0 true) n 0 = avgN (varMark 0) n 0 :=
          avgN_varMarkCap_eq_of_le5 0 true n (by omega) id
        rw [havg_eq]
        refine (mul_le_mul' hpC (avgN_varMark_le 0 n (by omega))).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le), Rat.cast_mul]
      · intro n hn
        have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
        push_cast
        exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le)
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have hnn4 : (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight 0 4 := by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 4
    have hnn5 : (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight 0 5 := by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 5
    have hnnM : (0 : ℝ) ≤ yMMax digestBits totalHeight forsTrees forsHeight 5 := by
      unfold yMMax; exact Rat.cast_nonneg.2 ((by positivity : (0 : ℚ) ≤ _).trans (le_rup _ 64))
    have hnnSm : (0 : ℝ) ≤ (((List.range (smCut c)).map fun n =>
        (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun n hn => ?_
      have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) (smCut_le5 c)
      have hpSmLo_pos : (0 : ℝ) < envPSmLo env c := by exact_mod_cast envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c
      push_cast
      exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le)
        (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have hterm : (n4Of c : ℝ≥0∞) * avgN (varMarkCap 0 true) 4 0 + (c.2.1 : ℝ≥0∞) * avgN (varMarkCap 0 true) 5 0 +
          (c.2.2.1 : ℝ≥0∞) * avgN (varMarkCap 0 true) 6 0 + (c.2.2.2.1 : ℝ≥0∞) * avgN (varMarkCap 0 true) 7 0 +
          (c.2.2.2.2 : ℝ≥0∞) * avgN (varMarkCap 0 true) 8 0 +
          ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) * smAvgK (envMu env) (smCut c) (varMarkCap 0 true) ≤
        (n4Of c : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight 0 4 : ℝ) +
          (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight 0 5 : ℝ) +
          (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) +
          (c.2.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) +
          (c.2.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (yMMax digestBits totalHeight forsTrees forsHeight 5 : ℝ) +
          ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ((((List.range (smCut c)).map fun n =>
              (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum : ℚ) : ℝ) :=
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_right h4 _) (mul_le_mul_right h5 _)) (mul_le_mul_right (hbig 6) _))
        (mul_le_mul_right (hbig 7) _)) (mul_le_mul_right (hbig 8) _)) (mul_le_mul_right hsm _)
    refine hterm.trans (le_of_eq ?_)
    unfold cellMeanHiCap5
    simp only [Bool.true_and, decide_true, ↓reduceIte, n4OfQ, n4Of, smCutQ, smCut, cellSumQ, cellSum] at hnnSm ⊢
    simp_rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hnn4) (mul_nonneg (Nat.cast_nonneg _) hnn5),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn4) (mul_nonneg (Nat.cast_nonneg _) hnn5)) (mul_nonneg (Nat.cast_nonneg _) hnnM),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn4) (mul_nonneg (Nat.cast_nonneg _) hnn5)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnM),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn4) (mul_nonneg (Nat.cast_nonneg _) hnn5)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnM),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn4) (mul_nonneg (Nat.cast_nonneg _) hnn5)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnM)) (mul_nonneg (Nat.cast_nonneg _) hnnSm)]
    congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  · have hfn : varMarkCap var isCap5 = varMark var := funext fun Xs => by unfold varMarkCap; simp [hcap]
    have hmean : cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c =
        cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c := by
      unfold cellMeanHiCap5 cellMeanHi; simp [hcap]
    rw [hfn, hmean]
    exact cellExpect_varMark_le hp var hc

theorem classLawHinge_nonneg (D H k a n : ℕ) (thr : ℚ) : (0 : ℚ) ≤ classLawHinge D H k a n thr := by
  unfold classLawHinge
  dsimp only
  refine le_trans ?_ (le_rup _ 64)
  refine div_nonneg (add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))) (by positivity)
  refine List.sum_nonneg fun x hx => ?_
  rcases List.mem_map.1 hx with ⟨p, _, rfl⟩
  exact mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith)

theorem classLawHinge_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (n : ℕ) (hn2 : 2 ≤ n) (thr : ℚ) (hthr : 0 ≤ thr) :
    avgN (fun Ms => varMark 0 Ms - ENNReal.ofReal (thr : ℝ)) n 0 ≤
      ENNReal.ofReal (classLawHinge digestBits totalHeight forsTrees forsHeight n thr : ℝ) := by
  set F : ℝ → ℝ := fun u => max 0 ((2 : ℝ) ^ digestBits * u - (thr : ℝ))
  have hF0 : ∀ u, 0 ≤ F u := fun _ => le_max_left _ _
  have hFm : Monotone F := fun u₁ u₂ hle =>
    max_le_max_left 0 (sub_le_sub_right (mul_le_mul_of_nonneg_left hle (by positivity)) _)
  have hfun : (fun Ms => varMark 0 Ms - ENNReal.ofReal (thr : ℝ)) =
      fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) := by
    funext Ms
    have hnt := varMark_ne_top 0 Ms
    have htoR : (varMark 0 Ms).toReal = (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) := by
      unfold varMark; simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      push_cast; rw [← two_pow_mul_κE_toReal hHD]; ring
    rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_sub _ (by exact_mod_cast hthr), htoR]
    dsimp only [F]
    by_cases h : (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) - (thr : ℝ) ≤ 0
    · rw [max_eq_left h, ENNReal.ofReal_eq_zero.2 h, ENNReal.ofReal_zero]
    · rw [max_eq_right (le_of_not_ge h)]
  rw [hfun]
  refine (avgN_classLaw forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFm).trans (ENNReal.ofReal_le_ofReal ?_)
  set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
  set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
  have hscR : ∀ y : ℕ, (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
      (((y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
    have h2 := two_pow_mul_κE_toReal hHD
    simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
    rw [h1, h2]
  have hhinge_eq : ∀ y : ℕ, F (κE.toReal * (y : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) =
      ((if (y : ℚ) * scQ ≤ thr then (0 : ℚ) else (y : ℚ) * scQ - thr : ℚ) : ℝ) := fun y => by
    simp only [F, hscR]
    split_ifs with hle
    · have hleR : (((y : ℚ) * scQ : ℚ) : ℝ) ≤ (thr : ℝ) := by exact_mod_cast hle
      rw [Rat.cast_zero, max_eq_left (by linarith)]
    · have hltR : (thr : ℝ) < (((y : ℚ) * scQ : ℚ) : ℝ) := by exact_mod_cast lt_of_not_ge hle
      rw [Rat.cast_sub, max_eq_right (by linarith)]
  have hs1_eq : ((lawStates 4).map fun p =>
      (lawWt forsTrees forsHeight n p.1 p.2 : ℝ) *
        F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum =
      (((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) *
          (if (lawY forsTrees n p.1 p.2 : ℚ) * scQ ≤ thr then 0 else (lawY forsTrees n p.1 p.2 : ℚ) * scQ - thr)).sum : ℚ) := by
    rw [Rat.cast_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, hhinge_eq]
  have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
  rw [hs1_eq, hhinge_eq, hdenR]
  have hcast : (((((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) *
          (if (lawY forsTrees n p.1 p.2 : ℚ) * scQ ≤ thr then 0 else (lawY forsTrees n p.1 p.2 : ℚ) * scQ - thr)).sum +
      (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℚ) *
        (if (lawY forsTrees n 4 0 : ℚ) * scQ ≤ thr then 0 else (lawY forsTrees n 4 0 : ℚ) * scQ - thr)) / denQ : ℚ) : ℝ) =
      ((((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) *
          (if (lawY forsTrees n p.1 p.2 : ℚ) * scQ ≤ thr then 0 else (lawY forsTrees n p.1 p.2 : ℚ) * scQ - thr)).sum : ℚ) +
      (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℝ) *
        ((if (lawY forsTrees n 4 0 : ℚ) * scQ ≤ thr then (0 : ℚ) else (lawY forsTrees n 4 0 : ℚ) * scQ - thr : ℚ) : ℝ)) / (denQ : ℝ) := by
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  rw [← hcast]
  unfold classLawHinge; dsimp only; exact Rat.cast_le.2 (le_rup _ 64)

set_option maxHeartbeats 800000 in
theorem checkChernoffLeaf_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) (isCap5 : Bool) {env : PoisEnvCert} (hp : PoisEnvProps env)
    {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) (thr : ℚ) (isHinge : Bool) (ch : ChernoffLeaf)
    (hok : checkChernoffLeaf digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c thr isHinge ch = true) :
    (0 : ℚ) ≤ ch.val ∧
    (if isHinge then
      cellExpect (envMu env) c (fun d => (∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) - ENNReal.ofReal (thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ)
    else
      cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMarkCap var isCap5 (marksAt l d) then 1 else 0) ≤
        ENNReal.ofReal (ch.val : ℝ)) := by
  have hk2 : 2 ≤ forsTrees := by omega
  have hK5 : smCut c ≤ 5 := smCut_le5 c
  have hn4_32 : n4Of c < 2 ^ 32 := by unfold cellSum at hc; omega
  have hn4_eq : n4OfQ c = n4Of c := rfl
  have hsmCut_eq : smCutQ c = smCut c := rfl
  unfold checkChernoffLeaf at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hval0, hbody⟩
  refine ⟨hval0, ?_⟩
  by_cases hm0 : ch.mode = 0
  · rw [ite_eq_left hm0] at hbody
    cases isHinge
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody ⊢
      calc cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMarkCap var isCap5 (marksAt l d) then 1 else 0)
          ≤ cellExpect (envMu env) c (fun _ => 1) := cellExpect_mono _ c fun d => by split_ifs <;> simp
        _ = 1 := cellExpect_const _ c 1
        _ ≤ ENNReal.ofReal (ch.val : ℝ) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbody)
    · simp only [↓reduceIte, decide_eq_true_eq] at hbody ⊢
      calc cellExpect (envMu env) c (fun d => (∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) - ENNReal.ofReal (thr : ℝ))
          ≤ cellExpect (envMu env) c (fun d => ∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) :=
            cellExpect_mono _ c fun _ => tsub_le_self
        _ ≤ ENNReal.ofReal (cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c : ℝ) :=
            cellExpect_varMarkCap_le hp var isCap5 hc
        _ ≤ ENNReal.ofReal (ch.val : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hbody)
  · rw [ite_eq_right hm0] at hbody
    by_cases hm1 : ch.mode = 1
    · rw [ite_eq_left hm1] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨hokArgs, hmSm0⟩, hmSm_le⟩, hm4⟩, hm6⟩, hm7⟩, hm8⟩, hm9⟩, hfin⟩
      rcases hokArgs with ⟨⟨⟨ht_pos, hthr_nn⟩, hargSm⟩, hargBig⟩
      have hargSm' : ∀ n < 5, ch.t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ ch.sM :=
        fun n hn => of_decide_eq_true (list_all_range_iff.1 hargSm n hn)
      have hpSmLo_posQ : (0 : ℚ) < envPSmLo env c := envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c
      have hpSmLo_pos : (0 : ℝ) < envPSmLo env c := by exact_mod_cast hpSmLo_posQ
      have hpSmLo_c : ENNReal.ofReal (envPSmLo env c : ℝ) ≤ pSmK (envMu env) (smCut c) :=
        envPSmLo_le_raw hp.hpSmLo hp.hpSm3Lo c
      set ψMGF : Multiset (FTree → FLeaf) → ℝ≥0∞ :=
        fun Ms => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (varMarkCap var isCap5 Ms).toReal))
      have hψ_le5 : ∀ n ≤ 5, avgN ψMGF n 0 =
          avgN (fun Ms => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (varMark var Ms).toReal))) n 0 := fun n hn =>
        avgN_varMarkCap_eq_of_le5 var isCap5 n hn (fun z => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * z.toReal)))
      -- Bound `smAvgK (envMu env) (smCut c) ψMGF ≤ ofReal ch.mSm`
      have hsm_le : smAvgK (envMu env) (smCut c) ψMGF ≤ ENNReal.ofReal (ch.mSm : ℝ) := by
        unfold smAvgK
        have hstep : ∀ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n * avgN ψMGF n 0 ≤
            pCondK (envMu env) (smCut c) n + ENNReal.ofReal (((env.pW.getD n 0 / envPSmLo env c) *
              quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ) := by
          intro n hn
          have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
          rw [hψ_le5 n (by omega)]
          have hq := quadPosExcess_sound hk2 var n ch.sM (by omega) ch.t ht_pos (hargSm' n hn5)
          have hpC : pCondK (envMu env) (smCut c) n ≤ ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) := by
            unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmLo_pos]
            exact ENNReal.div_le_div (hp.hpW_ge n (by omega)) hpSmLo_c
          calc pCondK (envMu env) (smCut c) n * avgN (fun Ms => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (varMark var Ms).toReal))) n 0
              ≤ pCondK (envMu env) (smCut c) n * (1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ)) :=
                mul_le_mul_right hq _
            _ = pCondK (envMu env) (smCut c) n + pCondK (envMu env) (smCut c) n *
                  ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ) := by rw [mul_add, mul_one]
            _ ≤ pCondK (envMu env) (smCut c) n + ENNReal.ofReal ((env.pW.getD n 0 / envPSmLo env c : ℚ) : ℝ) *
                  ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ) :=
                add_le_add le_rfl (mul_le_mul_left hpC _)
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le),
                  Rat.cast_mul]
        calc ∑ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n * avgN ψMGF n 0
            ≤ ∑ n ∈ Finset.range (smCut c), (pCondK (envMu env) (smCut c) n +
                ENNReal.ofReal (((env.pW.getD n 0 / envPSmLo env c) *
                  quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ)) :=
              Finset.sum_le_sum hstep
          _ = (∑ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n) +
                ∑ n ∈ Finset.range (smCut c), ENNReal.ofReal (((env.pW.getD n 0 / envPSmLo env c) *
                  quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ) :=
              Finset.sum_add_distrib
          _ = 1 + ENNReal.ofReal (((List.range (smCut c)).map fun n =>
                (env.pW.getD n 0 / envPSmLo env c) * quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t).sum : ℚ) := by
              rw [sum_pCondK (envMu env) (smCut_pos c), list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
              intro n hn
              have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le)
                (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le (hargSm' n hn5))
          _ = ENNReal.ofReal ((1 + ((List.range (smCut c)).map fun n =>
                (env.pW.getD n 0 / envPSmLo env c) * quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t).sum : ℚ) : ℝ) := by
              rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one (by
                rw [list_sum_range_eq_finset, Rat.cast_sum]
                exact Finset.sum_nonneg fun n hn => by
                  have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
                  push_cast
                  exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpSmLo_pos.le)
                    (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le (hargSm' n hn5))),
                ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (ch.mSm : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmSm_le)
      have hsm_pow : smAvgK (envMu env) (smCut c) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
          ENNReal.ofReal (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSum c) : ℝ) := by
        have hnt : smAvgK (envMu env) (smCut c) ψMGF ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsm_le
        have htoR : (smAvgK (envMu env) (smCut c) ψMGF).toReal ≤ (ch.mSm : ℝ) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le
          rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1
        rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (powUpQ_ge 64 ENNReal.toReal_nonneg htoR (by omega))
      -- Bound `n = 4` MGF (`classLawPosMGF` when `var = 0`, quadratic otherwise)
      have h4 : avgN ψMGF 4 0 ^ n4Of c ≤
          ENNReal.ofReal ((if n4Of c = 0 then (1 : ℚ) else powUpQ 64 ch.m4 (n4Of c) : ℚ) : ℝ) := by
        by_cases hk0 : n4Of c = 0
        · rw [hk0]; simp
        · refine mgf_powUp_branch hn4_32 ?_ (by simpa [hn4_eq] using hm4)
          rw [hψ_le5 4 (by norm_num)]
          split_ifs with hv0
          · subst hv0
            simp only [↓reduceIte, Bool.and_eq_true] at hargBig
            have harg4 : ch.t * (lawY forsTrees 4 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM := by
              have h4o := hargBig.1.1
              simp only [Bool.or_eq_true, decide_eq_true_eq, hn4_eq, hk0, false_or] at h4o
              exact h4o
            exact classLawPosMGF_sound hHD hk4 4 ch.sM (by norm_num) ch.t ht_pos harg4
          · refine (quadPosExcess_sound hk2 var 4 ch.sM (by norm_num) ch.t ht_pos (hargSm' 4 (by norm_num))).trans (le_of_eq ?_)
            rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one
              (by exact_mod_cast quadPosExcess_nonneg var 4 ch.sM ch.t ht_pos.le (hargSm' 4 (by norm_num))), ENNReal.ofReal_one]
      -- Bound `n = 5` MGF
      have h6 : avgN ψMGF 5 0 ^ c.2.1 ≤
          ENNReal.ofReal ((if c.2.1 = 0 then (1 : ℚ) else ch.m6 ^ c.2.1 : ℚ) : ℝ) := by
        by_cases hk0 : c.2.1 = 0
        · rw [hk0]; simp
        · refine mgf_pow_branch ?_ (by simpa using hm6)
          rw [hψ_le5 5 (by norm_num)]
          split_ifs with hv0
          · subst hv0
            simp only [↓reduceIte, Bool.and_eq_true] at hargBig
            have h5o := hargBig.1.2
            simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or] at h5o
            exact classLawPosMGF_sound hHD hk4 5 ch.sM (by norm_num) ch.t ht_pos h5o
          · simp only [hv0, ↓reduceIte, Bool.and_eq_true] at hargBig
            have h5o := hargBig.1.1.1
            simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or] at h5o
            refine (quadPosExcess_sound hk2 var 5 ch.sM (by norm_num) ch.t ht_pos h5o).trans (le_of_eq ?_)
            rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one
              (by exact_mod_cast quadPosExcess_nonneg var 5 ch.sM ch.t ht_pos.le h5o), ENNReal.ofReal_one]
      -- Bound `n = 6, 7, 8` MGFs (with `expUp (t * yMMax 5)` when `isCap5 && var = 0`)
      have hcap68 : ∀ (n k : ℕ) (m : ℚ), 6 ≤ n → n ≤ 8 →
          (decide (k = 0) || decide (if isCap5 && decide (var = 0) then ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5 < (2 : ℚ) ^ ch.sM
            else if var = 0 then ch.t * (lawY forsTrees n 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ ch.sM)) = true →
          (decide (k = 0) || (decide (0 ≤ m) && decide ((if isCap5 && decide (var = 0) then expUp (ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5) ch.sM 64
            else if var = 0 then classLawPosMGF digestBits totalHeight forsTrees forsHeight n ch.sM ch.t
            else 1 + quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t) ≤ m))) = true →
          avgN ψMGF n 0 ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
        intro n k m hn6 hn8 harg hm_ok
        by_cases hk0 : k = 0
        · rw [hk0]; simp
        · simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or] at harg
          refine mgf_pow_branch ?_ hm_ok
          by_cases hcap : isCap5 && decide (var = 0)
          · simp only [hcap, ↓reduceIte] at harg ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
            rcases hcap with ⟨rfl, rfl⟩
            have harg_nn : (0 : ℚ) ≤ ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5 := by
              refine mul_nonneg ht_pos.le ?_
              unfold yMMax; exact le_trans (by positivity) (le_rup _ 64)
            have hexp := exp_le_expUp (ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5) ch.sM 64 harg_nn harg
            calc avgN ψMGF n 0
                ≤ avgN (fun _ => ENNReal.ofReal (expUp (ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5) ch.sM 64 : ℝ)) n 0 :=
                  avgN_mono (fun Xs => ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
                    (varMarkCap_toReal_le_yMMax5 Xs) (by exact_mod_cast ht_pos.le))).trans
                    (by simpa [Rat.cast_mul] using hexp))) n 0
              _ = _ := avgN_const _ n 0
          · have hfn : varMarkCap var isCap5 = varMark var := funext fun Xs => by unfold varMarkCap; simp [hcap]
            have hψ_eq : ψMGF = fun Ms => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (varMark var Ms).toReal)) := by
              funext Ms; dsimp only [ψMGF]; rw [hfn]
            rw [hψ_eq]
            simp only [hcap, Bool.false_eq_true, ↓reduceIte] at harg ⊢
            split_ifs at harg ⊢ with hv0
            · subst hv0; exact classLawPosMGF_sound hHD hk4 n ch.sM (by omega) ch.t ht_pos harg
            · refine (quadPosExcess_sound hk2 var n ch.sM (by omega) ch.t ht_pos harg).trans (le_of_eq ?_)
              rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one
                (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le harg), ENNReal.ofReal_one]
      have ⟨harg7, harg8, harg9⟩ :
          (decide (c.2.2.1 = 0) || decide (if isCap5 && decide (var = 0) then ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5 < (2 : ℚ) ^ ch.sM
            else if var = 0 then ch.t * (lawY forsTrees 6 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 6 < (2 : ℚ) ^ ch.sM)) = true ∧
          (decide (c.2.2.2.1 = 0) || decide (if isCap5 && decide (var = 0) then ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5 < (2 : ℚ) ^ ch.sM
            else if var = 0 then ch.t * (lawY forsTrees 7 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 7 < (2 : ℚ) ^ ch.sM)) = true ∧
          (decide (c.2.2.2.2 = 0) || decide (if isCap5 && decide (var = 0) then ch.t * yMMax digestBits totalHeight forsTrees forsHeight 5 < (2 : ℚ) ^ ch.sM
            else if var = 0 then ch.t * (lawY forsTrees 8 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 8 < (2 : ℚ) ^ ch.sM)) = true := by
        by_cases hv0 : var = 0
        · subst hv0; cases isCap5
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hargBig ⊢
            exact ⟨hargBig.2.1.1, hargBig.2.1.2, hargBig.2.2⟩
          · simp only [Bool.true_and, decide_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hargBig ⊢
            rcases hargBig.2 with ⟨⟨h7z, h8z⟩, h9z⟩ | hcap_lt
            · exact ⟨Or.inl h7z, Or.inl h8z, Or.inl h9z⟩
            · exact ⟨Or.inr hcap_lt, Or.inr hcap_lt, Or.inr hcap_lt⟩
        · simp only [hv0, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hargBig ⊢
          exact ⟨hargBig.1.1.2, hargBig.1.2, hargBig.2⟩
      have h7 := hcap68 6 c.2.2.1 ch.m7 (by norm_num) (by norm_num) harg7 (by simpa using hm7)
      have h8 := hcap68 7 c.2.2.2.1 ch.m8 (by norm_num) (by norm_num) harg8 (by simpa using hm8)
      have h9 := hcap68 8 c.2.2.2.2 ch.m9 (by norm_num) (by norm_num) harg9 (by simpa using hm9)
      -- Combine product of MGFs
      set mgfQ : ℚ := (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
        (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
        (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
        (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
        (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
        powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c)
      have hm_nn : ∀ {k : ℕ} {m b : ℚ}, (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true →
          (0 : ℝ) ≤ ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
        intro k m b hok'
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [ite_eq_right hk0]; simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok'
          rw [Rat.cast_pow]; exact pow_nonneg (by exact_mod_cast hok'.1) k
      have h4n : (0 : ℝ) ≤ ((if n4Of c = 0 then (1 : ℚ) else powUpQ 64 ch.m4 (n4Of c) : ℚ) : ℝ) :=
        mgf_powUp_nonneg hn4_32 (by simpa [hn4_eq] using hm4)
      have hmgf_prod : avgN ψMGF 4 0 ^ n4Of c * avgN ψMGF 5 0 ^ c.2.1 * avgN ψMGF 6 0 ^ c.2.2.1 *
          avgN ψMGF 7 0 ^ c.2.2.2.1 * avgN ψMGF 8 0 ^ c.2.2.2.2 *
          smAvgK (envMu env) (smCut c) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
          ENNReal.ofReal (mgfQ : ℝ) := by
        have h1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h4 h6) h7) h8) h9) hsm_pow
        refine h1.trans (le_of_eq ?_)
        have h6n := hm_nn hm6; have h7n := hm_nn hm7; have h8n := hm_nn hm8; have h9n := hm_nn hm9
        simp only [mgfQ, cellSumQ, cellSum, hn4_eq]
        rw [← ENNReal.ofReal_mul h4n, ← ENNReal.ofReal_mul (mul_nonneg h4n h6n),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h4n h6n) h7n),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg h4n h6n) h7n) h8n),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4n h6n) h7n) h8n) h9n)]
        congr 1; simp only [Rat.cast_mul]
      have ht0R : (0 : ℝ) < ch.t := by exact_mod_cast ht_pos
      have hthrR : (0 : ℝ) ≤ thr := by exact_mod_cast hthr_nn
      cases isHinge
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfin ⊢
        refine (cellExpect_prob_pos (envMu env) c hc (varMarkCap var isCap5) (varMarkCap_ne_top var isCap5) ht0R hthrR).trans ?_
        refine (mul_le_mul_right hmgf_prod _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have he1 : (1 : ℝ) ≤ (expLow (ch.t * thr) ch.jE 64 : ℝ) := by
          exact_mod_cast one_le_expLow (ch.t * thr) ch.jE 64 (mul_nonneg ht_pos.le hthr_nn)
        have he2 : (expLow (ch.t * thr) ch.jE 64 : ℝ) ≤ Real.exp ((ch.t : ℝ) * (thr : ℝ)) := by
          simpa [Rat.cast_mul] using expLow_le (ch.t * thr) ch.jE 64 (mul_nonneg ht_pos.le hthr_nn)
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4n (hm_nn hm6)) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hfinR : (mgfQ : ℝ) ≤ (ch.val : ℝ) * (expLow (ch.t * thr) ch.jE 64 : ℝ) := by exact_mod_cast hfin
        rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
        calc (mgfQ : ℝ) / Real.exp ((ch.t : ℝ) * (thr : ℝ))
            ≤ (mgfQ : ℝ) / (expLow (ch.t * thr) ch.jE 64 : ℝ) := div_le_div_of_nonneg_left hmgf_nn (by linarith) he2
          _ ≤ (ch.val : ℝ) := (div_le_iff₀ (by linarith)).2 hfinR
      · simp only [↓reduceIte, decide_eq_true_eq] at hfin ⊢
        refine (cellExpect_hinge_pos (envMu env) c hc (varMarkCap var isCap5) (varMarkCap_ne_top var isCap5) ht0R hthrR).trans ?_
        refine (mul_le_mul_right hmgf_prod _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht0R.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have harg_nn : 0 ≤ ch.t * thr + 1 := by nlinarith [mul_nonneg ht_pos.le hthr_nn]
        have he1 : (1 : ℝ) ≤ (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) := by exact_mod_cast one_le_expLow _ ch.jE 64 harg_nn
        have he2 : (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) ≤ Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1) := by
          simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_one] using expLow_le (ch.t * thr + 1) ch.jE 64 harg_nn
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4n (hm_nn hm6)) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hfinR : (mgfQ : ℝ) ≤ (ch.val : ℝ) * (ch.t : ℝ) * (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) := by exact_mod_cast hfin
        have hexp_eq : Real.exp (-(ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ) * (mgfQ : ℝ) =
            (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1)) := by
          rw [show -(ch.t : ℝ) * (thr : ℝ) - 1 = -((ch.t : ℝ) * (thr : ℝ) + 1) by ring, Real.exp_neg]
          field_simp [ht0R.ne', (Real.exp_pos _).ne']
        rw [hexp_eq]
        calc (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1))
            ≤ (mgfQ : ℝ) / ((ch.t : ℝ) * (expLow (ch.t * thr + 1) ch.jE 64 : ℝ)) :=
              div_le_div_of_nonneg_left hmgf_nn (by positivity) (mul_le_mul_of_nonneg_left he2 ht0R.le)
          _ ≤ (ch.val : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
    · rw [ite_eq_right hm1] at hbody
      by_cases hm2 : (decide (ch.mode = 2) && isHinge) = true
      · rw [ite_eq_left hm2] at hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
        rcases hm2 with ⟨_, rfl⟩
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
        rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht_pos, hthr_nn⟩, hmSm0⟩, hmSm_le⟩, hm4⟩, hm6⟩, hm7⟩, hm8⟩, hm9⟩, hneg0⟩, htt_lt⟩, hneg_le⟩, htot_le⟩
        have hpSmHi_pos : (0 : ℝ) < envPSmHi env c := envPSmHi_pos_raw hp.hpSmHi_pos hp.hpSm3Hi_pos c
        have hpSmHi_c : pSmK (envMu env) (smCut c) ≤ ENNReal.ofReal (envPSmHi env c : ℝ) :=
          envPSmHi_ge_raw hp.hpSmHi hp.hpSm3Hi c
        set ψMGF : Multiset (FTree → FLeaf) → ℝ≥0∞ :=
          fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMarkCap var isCap5 Ms).toReal)))
        have hψ_le5 : ∀ n ≤ 5, avgN ψMGF n 0 =
            avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0 := fun n hn =>
          avgN_varMarkCap_eq_of_le5 var isCap5 n hn (fun z => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * z.toReal))))
        have hsm_le : smAvgK (envMu env) (smCut c) ψMGF ≤ ENNReal.ofReal (ch.mSm : ℝ) := by
          unfold smAvgK
          have hstep : ∀ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n * avgN ψMGF n 0 +
              ENNReal.ofReal (((env.pWLo.getD n 0 / envPSmHi env c) *
                quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ) ≤
              pCondK (envMu env) (smCut c) n := by
            intro n hn
            have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
            rw [hψ_le5 n (by omega)]
            have hq := quadNegDeficit_sound hk2 var n (by omega) ch.t ht_pos
            have hpC : ENNReal.ofReal ((env.pWLo.getD n 0 / envPSmHi env c : ℚ) : ℝ) ≤ pCondK (envMu env) (smCut c) n := by
              unfold pCondK; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmHi_pos]
              exact ENNReal.div_le_div (hp.hpWLo_le n (by omega)) hpSmHi_c
            calc pCondK (envMu env) (smCut c) n * avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                  ENNReal.ofReal (((env.pWLo.getD n 0 / envPSmHi env c) *
                    quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ)
                = pCondK (envMu env) (smCut c) n * avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                    ENNReal.ofReal ((env.pWLo.getD n 0 / envPSmHi env c : ℚ) : ℝ) *
                    ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) := by
                  rw [Rat.cast_mul, ENNReal.ofReal_mul (by
                    rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)]
              _ ≤ pCondK (envMu env) (smCut c) n * avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                    pCondK (envMu env) (smCut c) n * ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) :=
                  add_le_add le_rfl (mul_le_mul_left hpC _)
              _ = pCondK (envMu env) (smCut c) n * (avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                    ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ)) := by rw [mul_add]
              _ ≤ pCondK (envMu env) (smCut c) n * 1 := mul_le_mul_right hq _
              _ = pCondK (envMu env) (smCut c) n := mul_one _
          have hsum_add : (∑ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n * avgN ψMGF n 0) +
                ENNReal.ofReal (((List.range (smCut c)).map fun n =>
                  (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) ≤ 1 := by
            rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_add_distrib]
            · exact (Finset.sum_le_sum hstep).trans (le_of_eq (sum_pCondK (envMu env) (smCut_pos c)))
            · intro n hn
              have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)
                (by exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t)
          have hdef_nn : (0 : ℝ) ≤ (((List.range (smCut c)).map fun n =>
              (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) := by
            rw [list_sum_range_eq_finset, Rat.cast_sum]
            exact Finset.sum_nonneg fun n hn => by
              have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hpSmHi_pos.le)
                (by exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t)
          calc ∑ n ∈ Finset.range (smCut c), pCondK (envMu env) (smCut c) n * avgN ψMGF n 0
              ≤ 1 - ENNReal.ofReal (((List.range (smCut c)).map fun n =>
                  (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) :=
                ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum_add
            _ = ENNReal.ofReal (1 - (((List.range (smCut c)).map fun n =>
                  (env.pWLo.getD n 0 / envPSmHi env c) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ)) := by
                rw [ENNReal.ofReal_sub 1 hdef_nn, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal (ch.mSm : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmSm_le)
        have hsm_pow : smAvgK (envMu env) (smCut c) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
            ENNReal.ofReal (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSum c) : ℝ) := by
          have hnt : smAvgK (envMu env) (smCut c) ψMGF ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsm_le
          have htoR : (smAvgK (envMu env) (smCut c) ψMGF).toReal ≤ (ch.mSm : ℝ) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le
            rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1
          rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal (powUpQ_ge 64 ENNReal.toReal_nonneg htoR (by omega))
        have h4 : avgN ψMGF 4 0 ^ n4Of c ≤
            ENNReal.ofReal ((if n4Of c = 0 then (1 : ℚ) else powUpQ 64 ch.m4 (n4Of c) : ℚ) : ℝ) := by
          refine mgf_powUp_branch hn4_32 ?_ hm4
          rw [hψ_le5 4 (by norm_num)]
          split_ifs with hv0
          · subst hv0; exact classLawNegMGF_sound hHD hk4 4 ch.jE (by norm_num) ch.t ht_pos
          · have hq := quadNegDeficit_sound hk2 var 4 (by norm_num) ch.t ht_pos
            have hnn : (0 : ℝ) ≤ quadNegDeficit digestBits totalHeight forsTrees forsHeight var 4 ch.t := by
              exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var 4 ch.t
            calc avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) 4 0
                ≤ 1 - ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var 4 ch.t : ℝ) :=
                  ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hq
              _ = ENNReal.ofReal ((1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var 4 ch.t : ℚ) : ℝ) := by
                  rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
        have h6 : avgN ψMGF 5 0 ^ c.2.1 ≤
            ENNReal.ofReal ((if c.2.1 = 0 then (1 : ℚ) else ch.m6 ^ c.2.1 : ℚ) : ℝ) := by
          refine mgf_pow_branch ?_ (by simpa using hm6)
          rw [hψ_le5 5 (by norm_num)]
          split_ifs with hv0
          · subst hv0; exact classLawNegMGF_sound hHD hk4 5 ch.jE (by norm_num) ch.t ht_pos
          · have hq := quadNegDeficit_sound hk2 var 5 (by norm_num) ch.t ht_pos
            have hnn : (0 : ℝ) ≤ quadNegDeficit digestBits totalHeight forsTrees forsHeight var 5 ch.t := by
              exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var 5 ch.t
            calc avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) 5 0
                ≤ 1 - ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var 5 ch.t : ℝ) :=
                  ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hq
              _ = ENNReal.ofReal ((1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var 5 ch.t : ℚ) : ℝ) := by
                  rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
        have hcap68 : ∀ (n k : ℕ) (m : ℚ), 6 ≤ n → n ≤ 8 →
            (decide (k = 0) || (decide (0 ≤ m) && decide ((if isCap5 && decide (var = 0) then (1 : ℚ)
              else if var = 0 then classLawNegMGF digestBits totalHeight forsTrees forsHeight n ch.jE ch.t
              else 1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t) ≤ m))) = true →
            avgN ψMGF n 0 ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
          intro n k m hn6 hn8 hm_ok
          refine mgf_pow_branch ?_ hm_ok
          by_cases hcap : isCap5 && decide (var = 0)
          · simp only [hcap, ↓reduceIte, Rat.cast_one, ENNReal.ofReal_one]
            calc avgN ψMGF n 0
                ≤ avgN (fun _ => (1 : ℝ≥0∞)) n 0 := avgN_mono (fun Ms => by
                    rw [← ENNReal.ofReal_one]
                    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
                      have : 0 ≤ (ch.t : ℝ) * (varMarkCap var isCap5 Ms).toReal :=
                        mul_nonneg (by exact_mod_cast ht_pos.le) ENNReal.toReal_nonneg
                      linarith))) n 0
              _ = 1 := avgN_const 1 n 0
          · have hfn : varMarkCap var isCap5 = varMark var := funext fun Xs => by unfold varMarkCap; simp [hcap]
            have hψ_eq : ψMGF = fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal))) := by
              funext Ms; dsimp only [ψMGF]; rw [hfn]
            rw [hψ_eq]
            simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            split_ifs with hv0
            · subst hv0; exact classLawNegMGF_sound hHD hk4 n ch.jE (by omega) ch.t ht_pos
            · have hq := quadNegDeficit_sound hk2 var n (by omega) ch.t ht_pos
              have hnn : (0 : ℝ) ≤ quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t := by
                exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t
              calc avgN (fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))) n 0
                  ≤ 1 - ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) :=
                    ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hq
                _ = ENNReal.ofReal ((1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ) := by
                    rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
        have h7 := hcap68 6 c.2.2.1 ch.m7 (by norm_num) (by norm_num) (by simpa using hm7)
        have h8 := hcap68 7 c.2.2.2.1 ch.m8 (by norm_num) (by norm_num) (by simpa using hm8)
        have h9 := hcap68 8 c.2.2.2.2 ch.m9 (by norm_num) (by norm_num) (by simpa using hm9)
        set mgfQ : ℚ := (if n4OfQ c = 0 then 1 else powUpQ 64 ch.m4 (n4OfQ c)) *
          (if c.2.1 = 0 then 1 else ch.m6 ^ c.2.1) *
          (if c.2.2.1 = 0 then 1 else ch.m7 ^ c.2.2.1) *
          (if c.2.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.2.1) *
          (if c.2.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2.2) *
          powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c)
        have hm_nn : ∀ {k : ℕ} {m b : ℚ}, (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true →
            (0 : ℝ) ≤ ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
          intro k m b hok'
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0]; simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok'
            rw [Rat.cast_pow]; exact pow_nonneg (by exact_mod_cast hok'.1) k
        have h4n : (0 : ℝ) ≤ ((if n4Of c = 0 then (1 : ℚ) else powUpQ 64 ch.m4 (n4Of c) : ℚ) : ℝ) :=
          mgf_powUp_nonneg hn4_32 hm4
        have hmgf_prod : avgN ψMGF 4 0 ^ n4Of c * avgN ψMGF 5 0 ^ c.2.1 * avgN ψMGF 6 0 ^ c.2.2.1 *
            avgN ψMGF 7 0 ^ c.2.2.2.1 * avgN ψMGF 8 0 ^ c.2.2.2.2 *
            smAvgK (envMu env) (smCut c) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
            ENNReal.ofReal (mgfQ : ℝ) := by
          have h1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h4 h6) h7) h8) h9) hsm_pow
          refine h1.trans (le_of_eq ?_)
          have h6n := hm_nn hm6; have h7n := hm_nn hm7; have h8n := hm_nn hm8; have h9n := hm_nn hm9
          simp only [mgfQ, cellSumQ, cellSum, hn4_eq]
          rw [← ENNReal.ofReal_mul h4n, ← ENNReal.ofReal_mul (mul_nonneg h4n h6n),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h4n h6n) h7n),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg h4n h6n) h7n) h8n),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4n h6n) h7n) h8n) h9n)]
          congr 1; simp only [Rat.cast_mul]
        have ht0R : (0 : ℝ) < ch.t := by exact_mod_cast ht_pos
        have hthrR : (0 : ℝ) ≤ thr := by exact_mod_cast hthr_nn
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4n (hm_nn hm6)) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hneg_bd : ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ)) * ENNReal.ofReal (mgfQ : ℝ) ≤
            ENNReal.ofReal (ch.negVal : ℝ) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht0R.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have heUp : Real.exp ((ch.t : ℝ) * (thr : ℝ)) ≤ (expUp (ch.t * thr) ch.sM 64 : ℝ) := by
            simpa [Rat.cast_mul] using exp_le_expUp (ch.t * thr) ch.sM 64 (mul_nonneg ht_pos.le hthr_nn) htt_lt
          have heLo : (eLowQ : ℝ) ≤ Real.exp 1 := eLowQ_le
          have heLo_pos : (0 : ℝ) < eLowQ := by unfold eLowQ; norm_num
          have hnegR : (expUp (ch.t * thr) ch.sM 64 : ℝ) * (mgfQ : ℝ) ≤ (ch.negVal : ℝ) * (ch.t : ℝ) * (eLowQ : ℝ) := by
            exact_mod_cast hneg_le
          have hexp_eq : Real.exp ((ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ) * (mgfQ : ℝ) =
              Real.exp ((ch.t : ℝ) * (thr : ℝ)) * (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp 1) := by
            rw [Real.exp_sub]; field_simp [ht0R.ne', (Real.exp_pos 1).ne']
          rw [hexp_eq]
          calc Real.exp ((ch.t : ℝ) * (thr : ℝ)) * (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp 1)
              ≤ (expUp (ch.t * thr) ch.sM 64 : ℝ) * (mgfQ : ℝ) / ((ch.t : ℝ) * (eLowQ : ℝ)) :=
                div_le_div₀ (mul_nonneg ((Real.exp_pos _).le.trans heUp) hmgf_nn)
                  (mul_le_mul_of_nonneg_right heUp hmgf_nn) (by positivity)
                  (mul_le_mul_of_nonneg_left heLo ht0R.le)
            _ ≤ (ch.negVal : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
        have hhinge := cellExpect_hinge_neg (envMu env) c hc (varMarkCap var isCap5) (varMarkCap_ne_top var isCap5) ht0R hthrR
        have hψ_eq : (fun Xs => ENNReal.ofReal (Real.exp (-(ch.t : ℝ) * (varMarkCap var isCap5 Xs).toReal))) = ψMGF := by
          funext Xs; dsimp only [ψMGF]; congr 2; ring
        rw [hψ_eq] at hhinge
        refine hhinge.trans ?_
        set diffQ : ℚ := if cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c ≤ thr then (0 : ℚ)
            else cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c - thr
        have hmean_sub : cellExpect (envMu env) c (fun d => ∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) - ENNReal.ofReal (thr : ℝ) ≤
            ENNReal.ofReal (diffQ : ℝ) := by
          refine (tsub_le_tsub_right (cellExpect_varMarkCap_le hp var isCap5 hc) _).trans ?_
          rw [← ENNReal.ofReal_sub _ hthrR]
          dsimp only [diffQ]
          split_ifs with hle
          · rw [Rat.cast_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
            have : (cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c : ℝ) ≤ thr := by exact_mod_cast hle
            linarith
          · rw [Rat.cast_sub]
        have hdif_nn : (0 : ℝ) ≤ (diffQ : ℝ) := by
          dsimp only [diffQ]
          split_ifs with hle
          · simp
          · have : (thr : ℝ) < cellMeanHiCap5 digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c := by exact_mod_cast lt_of_not_ge hle
            rw [Rat.cast_sub]; linarith
        refine (add_le_add hmean_sub ((mul_le_mul_right hmgf_prod _).trans hneg_bd)).trans ?_
        rw [← ENNReal.ofReal_add hdif_nn (by exact_mod_cast hneg0), ← Rat.cast_add]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast htot_le)
      · rw [ite_eq_right hm2] at hbody
        by_cases hm3 : (decide (ch.mode = 3) && !isHinge && !isCap5) = true
        · rw [ite_eq_left hm3] at hbody
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hm3 hbody
          rcases hm3 with ⟨⟨hm3_eq, hH_f⟩, hC_f⟩
          subst hH_f hC_f
          simp only [Bool.false_eq_true, ↓reduceIte, varMarkCap_false]
          rcases hbody with ⟨hdel_posQ, hcantQ⟩
          set mHiQ : ℚ := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c
          set vHiQ : ℚ := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c
          set delQ : ℚ := thr - mHiQ
          have hdel_pos : (0 : ℝ) < delQ := by exact_mod_cast hdel_posQ
          have hvHi_nn : (0 : ℝ) ≤ vHiQ := by exact_mod_cast cellVarHi_nonneg var env c
          set tR : ℝ := (vHiQ : ℝ) / (delQ : ℝ)
          have htR_nn : 0 ≤ tR := div_nonneg hvHi_nn hdel_pos.le
          have hdt_pos : 0 < (delQ : ℝ) + tR := add_pos_of_pos_of_nonneg hdel_pos htR_nn
          set E1 := cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d))
          set mR : ℝ := E1.toReal
          have hE1_le : E1 ≤ ENNReal.ofReal (mHiQ : ℝ) := cellExpect_varMark_le hp var hc
          have hmHi_nn : (0 : ℝ) ≤ mHiQ := by
            have h0 := cellExpect_varMark_le hp var hc
            by_contra hlt; push Not at hlt
            have hm0 : cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c < 0 := by exact_mod_cast hlt
            unfold cellMeanHi at hm0
            have hnn_sm : (0 : ℚ) ≤ ((List.range (smCutQ c)).map fun n =>
                (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum := by
              refine List.sum_nonneg fun x hx => ?_
              rcases List.mem_map.1 hx with ⟨n, hn, rfl⟩
              have hn5 : n < 5 := lt_of_lt_of_le (List.mem_range.1 hn) (smCut_le5 c)
              exact mul_nonneg (div_nonneg (hp.hpW_nn n (by omega)) (envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c).le)
                (varM1Hi_nonneg _ _ _ _ var n)
            have hge0 : (0 : ℚ) ≤ (n4OfQ c : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 4 +
                (c.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 5 +
                (c.2.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 6 +
                (c.2.2.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 7 +
                (c.2.2.2.2 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 8 +
                ((2 ^ subtreeHeight - cellSumQ c : ℕ) : ℚ) * ((List.range (smCutQ c)).map fun n =>
                  (env.pW.getD n 0 / envPSmLo env c) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum :=
              add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
                (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ var 4))
                (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ var 5)))
                (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ var 6)))
                (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ var 7)))
                (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ var 8)))
                (mul_nonneg (Nat.cast_nonneg _) hnn_sm)
            linarith
          have hmR_le : mR ≤ (mHiQ : ℝ) := by
            have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE1_le
            rwa [ENNReal.toReal_ofReal hmHi_nn] at h
          have hS_nt : ∀ d, (∑ l : Idx, varMark var (marksAt l d)) ≠ ⊤ := fun d =>
            ne_of_lt (ENNReal.sum_lt_top.2 fun l _ => lt_top_iff_ne_top.2 (varMark_ne_top var _))
          have hpt : ∀ d, ENNReal.ofReal (((delQ : ℝ) + tR) ^ 2) *
              (if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0) ≤
              ENNReal.ofReal (((∑ l : Idx, varMark var (marksAt l d)).toReal - mR + tR) ^ 2) := fun d => by
            split_ifs with hlt
            · rw [mul_one]
              refine ENNReal.ofReal_le_ofReal ?_
              have hthr_lt : (thr : ℝ) < (∑ l : Idx, varMark var (marksAt l d)).toReal := by
                have hlt' : ENNReal.ofReal (thr : ℝ) < ENNReal.ofReal ((∑ l : Idx, varMark var (marksAt l d)).toReal) := by
                  rwa [ENNReal.ofReal_toReal (hS_nt d)]
                have hs_pos : (0 : ℝ) < (∑ l : Idx, varMark var (marksAt l d)).toReal := by
                  by_contra hle; push Not at hle
                  have h0 : (∑ l : Idx, varMark var (marksAt l d)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
                  rw [h0, ENNReal.ofReal_zero] at hlt'
                  exact not_lt_bot hlt'
                exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).1 hlt'
              have hdel_eq : (delQ : ℝ) = (thr : ℝ) - (mHiQ : ℝ) := by simp [delQ]
              have hle : (delQ : ℝ) + tR ≤ (∑ l : Idx, varMark var (marksAt l d)).toReal - mR + tR := by linarith
              exact pow_le_pow_left₀ hdt_pos.le hle 2
            · rw [mul_zero]; exact bot_le
          have hce_mul : ENNReal.ofReal (((delQ : ℝ) + tR) ^ 2) *
              cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0) ≤
              ENNReal.ofReal ((vHiQ : ℝ) + tR ^ 2) := by
            rw [← cellExpect_const_mul]
            exact (cellExpect_mono _ _ hpt).trans (cellExpect_var_shift_le hk2 hp var hc htR_nn)
          have hden_pos : (0 : ℝ) < ((delQ : ℝ) + tR) ^ 2 := sq_pos_of_pos hdt_pos
          have hden_e_pos : ENNReal.ofReal (((delQ : ℝ) + tR) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hden_pos).ne'
          calc cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0)
              ≤ ENNReal.ofReal ((vHiQ : ℝ) + tR ^ 2) / ENNReal.ofReal (((delQ : ℝ) + tR) ^ 2) := by
                rw [ENNReal.le_div_iff_mul_le (Or.inl hden_e_pos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
                exact hce_mul
            _ = ENNReal.ofReal (((vHiQ : ℝ) + tR ^ 2) / (((delQ : ℝ) + tR) ^ 2)) :=
                (ENNReal.ofReal_div_of_pos hden_pos).symm
            _ ≤ ENNReal.ofReal (ch.val : ℝ) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hvdel_pos : (0 : ℝ) < (vHiQ : ℝ) + (delQ : ℝ) * (delQ : ℝ) := by positivity
                have halg : ((vHiQ : ℝ) + tR ^ 2) / (((delQ : ℝ) + tR) ^ 2) =
                    (vHiQ : ℝ) / ((vHiQ : ℝ) + (delQ : ℝ) * (delQ : ℝ)) := by
                  simp only [tR]
                  field_simp [hdel_pos.ne', hvdel_pos.ne']
                  ring
                rw [halg, div_le_iff₀ hvdel_pos]
                have hq : (vHiQ : ℝ) ≤ ((ch.val * (vHiQ + delQ * delQ) : ℚ) : ℝ) := by exact_mod_cast hcantQ
                simpa only [Rat.cast_mul, Rat.cast_add] using hq
        · rw [ite_eq_right hm3] at hbody; simp at hbody

set_option maxHeartbeats 600000 in
theorem checkChernoff_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) (isCap5 : Bool) {env : PoisEnvCert} (hp : PoisEnvProps env)
    {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) (thr : ℚ) (isHinge : Bool) (ch : ChernoffCert)
    (hok : checkChernoff digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env c thr isHinge ch = true) :
    (0 : ℚ) ≤ ch.val ∧
    (if isHinge then
      cellExpect (envMu env) c (fun d => (∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) - ENNReal.ofReal (thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ)
    else
      cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMarkCap var isCap5 (marksAt l d) then 1 else 0) ≤
        ENNReal.ofReal (ch.val : ℝ)) := by
  cases ch with
  | leaf lf => exact checkChernoffLeaf_sound hHD hk4 hb32 var isCap5 hp hc thr isHinge lf hok
  | split5 s0 s1 s2 s3 val =>
      unfold checkChernoff at hok
      dsimp only at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, h5⟩, h6⟩, h7⟩, h8⟩, hthr0⟩, hval0⟩, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hcomb⟩
      refine ⟨hval0, ?_⟩
      set c0 : UCell := (c.1, 0, 0, 0, 0)
      have hc0 : cellSum c0 ≤ 2 ^ subtreeHeight := by
        unfold cellSum at hc ⊢; dsimp only [c0, n4Of] at *; omega
      set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
      set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (5 * forsTrees))
      set w0 : ℕ := lawWt forsTrees forsHeight 5 0 0
      set w1 : ℕ := lawWt forsTrees forsHeight 5 1 0 + lawWt forsTrees forsHeight 5 1 1
      set w2 : ℕ := lawWt forsTrees forsHeight 5 2 0 + lawWt forsTrees forsHeight 5 2 1 + lawWt forsTrees forsHeight 5 2 2
      set w3 : ℕ := (2 ^ forsHeight) ^ (5 * forsTrees) - lawMass forsTrees forsHeight 5 3
      set yOf : ℕ → ℝ≥0∞ := fun w =>
        ENNReal.ofReal (κE.toReal * (lawY forsTrees 5 w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
      have h2Dy : ∀ w : ℕ, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * yOf w = ENNReal.ofReal (((lawY forsTrees 5 w 0 : ℚ) * scQ : ℚ) : ℝ) := fun w => by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have h2 := two_pow_mul_κE_toReal hHD
        simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
        push_cast
        calc (2 : ℝ) ^ digestBits * (κE.toReal * (lawY forsTrees 5 w 0 : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees)
            = (lawY forsTrees 5 w 0 : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
          _ = (lawY forsTrees 5 w 0 : ℝ) * ((2 : ℝ) ^ (digestBits - totalHeight) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by rw [h2]
      have hyw_nn : ∀ w : ℕ, (0 : ℚ) ≤ (lawY forsTrees 5 w 0 : ℚ) * scQ := fun w => by unfold scQ; positivity
      have hcap_le_price : ∀ d : Multiset View, ∑ l : Idx, varMarkCap 0 isCap5 (marksAt l d) ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d := fun d => by
        rw [← show ∑ l : Idx, varMark 0 (marksAt l d) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d by
          simpa using sum_varMark_eq hHD 0 d]
        exact Finset.sum_le_sum fun l _ => varMarkCap_le_varMark 0 isCap5 _
      have hbucket : ∀ (w : ℕ) (sw : ChernoffLeaf),
          (0 ≤ sw.val ∧
            (if thr ≤ (lawY forsTrees 5 w 0 : ℚ) * scQ then
              if isHinge then ((lawY forsTrees 5 w 0 : ℚ) * scQ - thr) +
                cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 env c0 ≤ sw.val
              else 1 ≤ sw.val
            else checkChernoffLeaf digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false env c0
              (thr - (lawY forsTrees 5 w 0 : ℚ) * scQ) isHinge sw = true)) →
          (0 : ℝ) ≤ (sw.val : ℝ) ∧
          (if isHinge then
            cellExpect (envMu env) c0 (fun e => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) - ENNReal.ofReal (thr : ℝ)) ≤
              ENNReal.ofReal (sw.val : ℝ)
          else
            cellExpect (envMu env) c0 (fun e => if ENNReal.ofReal (thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) then 1 else 0) ≤
              ENNReal.ofReal (sw.val : ℝ)) := by
        intro w sw ⟨hsw0, hbw⟩
        refine ⟨by exact_mod_cast hsw0, ?_⟩
        set ywQ : ℚ := (lawY forsTrees 5 w 0 : ℚ) * scQ
        have hprice_eq : ∀ e : Multiset View, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) =
            ENNReal.ofReal (ywQ : ℝ) + ∑ l : Idx, varMark 0 (marksAt l e) := fun e => by
          rw [mul_add, h2Dy w, ← show ∑ l : Idx, varMark 0 (marksAt l e) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price e by
            simpa using sum_varMark_eq hHD 0 e]
        by_cases hty : thr ≤ ywQ
        · rw [ite_eq_left hty] at hbw
          cases isHinge
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbw ⊢
            calc cellExpect (envMu env) c0 (fun e => if ENNReal.ofReal (thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) then 1 else 0)
                ≤ cellExpect (envMu env) c0 (fun _ => 1) := cellExpect_mono _ c0 fun _ => by split_ifs <;> simp
              _ = 1 := cellExpect_const _ c0 1
              _ ≤ ENNReal.ofReal (sw.val : ℝ) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbw)
          · simp only [↓reduceIte] at hbw ⊢
            have hd_nn : (0 : ℝ) ≤ ((ywQ - thr : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.2 hty
            have hfn_eq : (fun e => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) - ENNReal.ofReal (thr : ℝ)) =
                fun e => ENNReal.ofReal ((ywQ - thr : ℚ) : ℝ) + ∑ l : Idx, varMark 0 (marksAt l e) := funext fun e => by
              rw [hprice_eq e]
              have hyw_eq : ENNReal.ofReal (ywQ : ℝ) = ENNReal.ofReal ((ywQ - thr : ℚ) : ℝ) + ENNReal.ofReal (thr : ℝ) := by
                rw [← ENNReal.ofReal_add hd_nn (by exact_mod_cast hthr0)]
                congr 1; rw [Rat.cast_sub]; ring
              rw [hyw_eq, add_right_comm, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
            rw [hfn_eq, cellExpect_add, cellExpect_const]
            refine (add_le_add le_rfl (cellExpect_varMark_le hp 0 hc0)).trans ?_
            have hm_nn : (0 : ℝ) ≤ (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 env c0 : ℝ) := by
              have h0 := cellExpect_varMark_le hp 0 hc0
              by_contra hlt; push Not at hlt
              rw [ENNReal.ofReal_eq_zero.2 hlt.le] at h0
              have hm0 : cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 env c0 < 0 := by exact_mod_cast hlt
              unfold cellMeanHi at hm0
              have hnn_sm : (0 : ℚ) ≤ ((List.range (smCutQ c0)).map fun n =>
                  (env.pW.getD n 0 / envPSmLo env c0) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum := by
                refine List.sum_nonneg fun x hx => ?_
                rcases List.mem_map.1 hx with ⟨n, hn, rfl⟩
                have hn5 : n < 5 := lt_of_lt_of_le (List.mem_range.1 hn) (smCut_le5 c0)
                exact mul_nonneg (div_nonneg (hp.hpW_nn n (by omega)) (envPSmLo_pos_raw hp.hpSmLo_pos hp.hpSm3Lo_pos c0).le)
                  (varM1Hi_nonneg _ _ _ _ 0 n)
              have : (0 : ℚ) ≤ (n4OfQ c0 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 4 +
                  (c0.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 5 +
                  (c0.2.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 6 +
                  (c0.2.2.2.1 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 7 +
                  (c0.2.2.2.2 : ℚ) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 8 +
                  ((2 ^ subtreeHeight - cellSumQ c0 : ℕ) : ℚ) * ((List.range (smCutQ c0)).map fun n =>
                    (env.pW.getD n 0 / envPSmLo env c0) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum :=
                add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
                  (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ 0 4))
                  (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ 0 5)))
                  (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ 0 6)))
                  (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ 0 7)))
                  (mul_nonneg (Nat.cast_nonneg _) (varM1Hi_nonneg _ _ _ _ 0 8)))
                  (mul_nonneg (Nat.cast_nonneg _) hnn_sm)
              linarith
            rw [← ENNReal.ofReal_add hd_nn hm_nn, ← Rat.cast_add]
            exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbw)
        · rw [ite_eq_right hty] at hbw
          have hy_lt : ywQ < thr := lt_of_not_ge hty
          have hsub_nn : (0 : ℝ) ≤ ((thr - ywQ : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.2 hy_lt.le
          have hlf := (checkChernoffLeaf_sound hHD hk4 hb32 0 false hp hc0 (thr - ywQ) isHinge sw hbw).2
          cases isHinge
          · simp only [Bool.false_eq_true, ↓reduceIte, varMarkCap_false] at hlf ⊢
            have hfn_eq : (fun e => if ENNReal.ofReal (thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) then (1 : ℝ≥0∞) else 0) =
                fun e => if ENNReal.ofReal ((thr - ywQ : ℚ) : ℝ) < ∑ l : Idx, varMark 0 (marksAt l e) then 1 else 0 := funext fun e => by
              rw [hprice_eq e]
              have hthr_eq : ENNReal.ofReal (thr : ℝ) = ENNReal.ofReal (ywQ : ℝ) + ENNReal.ofReal ((thr - ywQ : ℚ) : ℝ) := by
                rw [← ENNReal.ofReal_add (by exact_mod_cast hyw_nn w) hsub_nn]
                congr 1; rw [Rat.cast_sub]; ring
              rw [hthr_eq, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
            rw [hfn_eq]; exact hlf
          · simp only [↓reduceIte, varMarkCap_false] at hlf ⊢
            have hfn_eq : (fun e => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (yOf w + price e) - ENNReal.ofReal (thr : ℝ)) =
                fun e => (∑ l : Idx, varMark 0 (marksAt l e)) - ENNReal.ofReal ((thr - ywQ : ℚ) : ℝ) := funext fun e => by
              rw [hprice_eq e]
              have hthr_eq : ENNReal.ofReal (thr : ℝ) = ENNReal.ofReal (ywQ : ℝ) + ENNReal.ofReal ((thr - ywQ : ℚ) : ℝ) := by
                rw [← ENNReal.ofReal_add (by exact_mod_cast hyw_nn w) hsub_nn]
                congr 1; rw [Rat.cast_sub]; ring
              rw [hthr_eq, ← tsub_tsub, add_comm (ENNReal.ofReal (ywQ : ℝ)),
                ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
            rw [hfn_eq]; exact hlf
      have hunpack : ∀ (w : ℕ) (sw : ChernoffLeaf),
          (0 ≤ sw.val ∧
            (if thr ≤ (lawY forsTrees 5 w 0 : ℚ) * scQ then
              if isHinge then decide (((lawY forsTrees 5 w 0 : ℚ) * scQ - thr) +
                cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 env c0 ≤ sw.val)
              else decide (1 ≤ sw.val)
            else checkChernoffLeaf digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false env c0
              (thr - (lawY forsTrees 5 w 0 : ℚ) * scQ) isHinge sw) = true) →
          (0 ≤ sw.val ∧
            (if thr ≤ (lawY forsTrees 5 w 0 : ℚ) * scQ then
              if isHinge then ((lawY forsTrees 5 w 0 : ℚ) * scQ - thr) +
                cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 env c0 ≤ sw.val
              else 1 ≤ sw.val
            else checkChernoffLeaf digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false env c0
              (thr - (lawY forsTrees 5 w 0 : ℚ) * scQ) isHinge sw = true)) := by
        intro w sw h
        refine ⟨h.1, ?_⟩
        split_ifs at h ⊢
        · exact of_decide_eq_true h.2
        · exact of_decide_eq_true h.2
        · exact h.2
      have hb0' := hbucket 0 s0 (hunpack 0 s0 hb0)
      have hb1' := hbucket 1 s1 (hunpack 1 s1 hb1)
      have hb2' := hbucket 2 s2 (hunpack 2 s2 hb2)
      have hb3' := hbucket 3 s3 (hunpack 3 s3 hb3)
      have hden_pos : (0 : ℝ) < (denQ : ℝ) := by unfold denQ; positivity
      have hcombine : ∀ (Φ : ℝ≥0∞ → ℝ≥0∞), Monotone Φ → (∀ y, y ≠ ⊤ → Φ y ≠ ⊤) →
          cellExpect (envMu env) c0 (fun e => Φ (yOf 0 + price e)) ≤ ENNReal.ofReal (s0.val : ℝ) →
          cellExpect (envMu env) c0 (fun e => Φ (yOf 1 + price e)) ≤ ENNReal.ofReal (s1.val : ℝ) →
          cellExpect (envMu env) c0 (fun e => Φ (yOf 2 + price e)) ≤ ENNReal.ofReal (s2.val : ℝ) →
          cellExpect (envMu env) c0 (fun e => Φ (yOf 3 + price e)) ≤ ENNReal.ofReal (s3.val : ℝ) →
          cellExpect (envMu env) c (fun d => Φ (price d)) ≤ ENNReal.ofReal (val : ℝ) := by
        intro Φ hΦ hΦ_nt hs0 hs1 hs2 hs3
        refine (cellExpect_split5_le (envMu env) c hc h5 h6 h7 h8 (by omega) Φ hΦ hΦ_nt).trans ?_
        refine (add_le_add (add_le_add (add_le_add
          (mul_le_mul_right hs0 _) (mul_le_mul_right hs1 _)) (mul_le_mul_right hs2 _)) (mul_le_mul_right hs3 _)).trans ?_
        have hdenR : ((2 ^ forsHeight : ℝ) ^ (5 * forsTrees)) = (denQ : ℝ) := by simp [denQ]
        rw [hdenR]
        rw [← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hden_pos.le),
          ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hden_pos.le),
          ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hden_pos.le),
          ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hden_pos.le),
          ← ENNReal.ofReal_add (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb0'.1) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb1'.1),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb0'.1) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb1'.1)) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb2'.1),
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb0'.1) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb1'.1)) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb2'.1)) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le) hb3'.1)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcombR : (((w0 : ℚ) * s0.val + (w1 : ℚ) * s1.val + (w2 : ℚ) * s2.val + (w3 : ℚ) * s3.val) / denQ : ℝ) ≤ (val : ℝ) := by
          exact_mod_cast hcomb
        calc _ = (((w0 : ℝ) * (s0.val : ℝ) + (w1 : ℝ) * (s1.val : ℝ) + (w2 : ℝ) * (s2.val : ℝ) + (w3 : ℝ) * (s3.val : ℝ)) / (denQ : ℝ)) := by ring
          _ ≤ (val : ℝ) := by simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using hcombR
      cases isHinge
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb0' hb1' hb2' hb3' ⊢
        set Φ : ℝ≥0∞ → ℝ≥0∞ := fun p => if ENNReal.ofReal (thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * p then 1 else 0
        have hΦ : Monotone Φ := fun a b hab => by
          dsimp only [Φ]; split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (lt_of_lt_of_le h1 (mul_le_mul_right hab _)) h2
          · exact bot_le
          · exact le_rfl
        have hΦ_nt : ∀ y, y ≠ ⊤ → Φ y ≠ ⊤ := fun _ _ => by dsimp only [Φ]; split_ifs <;> simp
        refine (cellExpect_mono _ c fun d => ?_).trans (hcombine Φ hΦ hΦ_nt hb0'.2 hb1'.2 hb2'.2 hb3'.2)
        dsimp only [Φ]; split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le h1 (hcap_le_price d)) h2
        · exact bot_le
        · exact le_rfl
      · simp only [↓reduceIte] at hb0' hb1' hb2' hb3' ⊢
        set Φ : ℝ≥0∞ → ℝ≥0∞ := fun p => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * p - ENNReal.ofReal (thr : ℝ)
        have hΦ : Monotone Φ := fun a b hab => tsub_le_tsub_right (mul_le_mul_right hab _) _
        have hΦ_nt : ∀ y, y ≠ ⊤ → Φ y ≠ ⊤ := fun y hy =>
          ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hy) tsub_le_self
        refine (cellExpect_mono _ c fun d => tsub_le_tsub_right (hcap_le_price d) _).trans
          (hcombine Φ hΦ hΦ_nt hb0'.2 hb1'.2 hb2'.2 hb3'.2)

theorem checkHingeTable_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) (isCap5 : Bool) {env : PoisEnvCert} (hp : PoisEnvProps env) (tab : HingeTableCert)
    (hok : checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight var isCap5 env tab = true) :
    (0 : ℚ) ≤ tab.thr ∧ tab.certs.length = env.cells.length ∧
    ∀ i < env.cells.length,
      let ch := tab.certs.getD i defChernoff
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu env) (env.cells.getD i defUCell)
        (fun d => (∑ l : Idx, varMarkCap var isCap5 (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ) := by
  unfold checkHingeTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hthr0, hlen⟩, hall⟩
  refine ⟨hthr0, hlen, fun i hi => ?_⟩
  have hci := list_all_range_iff.1 hall i hi
  have hc_sum : cellSum (env.cells.getD i defUCell) ≤ 2 ^ subtreeHeight := by
    rw [List.getD_eq_getElem _ _ hi]; exact hp.hcells_sum _ (List.getElem_mem hi)
  simpa using checkChernoff_sound hHD hk4 hb32 var isCap5 hp hc_sum tab.thr true _ hci

theorem checkProbTable_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) {env : PoisEnvCert} (hp : PoisEnvProps env) (tab : HingeTableCert)
    (hok : checkProbTable digestBits totalHeight subtreeHeight forsTrees forsHeight var env tab = true) :
    (0 : ℚ) ≤ tab.thr ∧ tab.certs.length = env.cells.length ∧
    ∀ i < env.cells.length,
      let ch := tab.certs.getD i defChernoff
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu env) (env.cells.getD i defUCell)
        (fun d => if ENNReal.ofReal (tab.thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0) ≤
        ENNReal.ofReal (ch.val : ℝ) := by
  unfold checkProbTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hthr0, hlen⟩, hall⟩
  refine ⟨hthr0, hlen, fun i hi => ?_⟩
  have hci := list_all_range_iff.1 hall i hi
  have hc_sum : cellSum (env.cells.getD i defUCell) ≤ 2 ^ subtreeHeight := by
    rw [List.getD_eq_getElem _ _ hi]; exact hp.hcells_sum _ (List.getElem_mem hi)
  simpa [varMarkCap_false] using checkChernoff_sound hHD hk4 hb32 var false hp hc_sum tab.thr false _ hci

theorem checkDeltaCand_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) (hnb : neighborBound + 1 = 1561)
    {envD : PoisEnvCert} (hpD : PoisEnvProps envD) (dc : DeltaCandCert)
    (hok : checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true) :
    dc.cellIdx < envD.cells.length ∧
    (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) ∧ dc.rEff ≤ 1 ∧
    1561 * dc.rEff ≤ (2 : ℚ) ^ digestBits ∧ (0 : ℚ) ≤ dc.pCut.val ∧
    cellExpect (envMu envD) (envD.cells.getD dc.cellIdx defUCell)
      (fun d => if 2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d then 1 else 0) ≤
      ENNReal.ofReal (dc.pCut.val : ℝ) ∧
    ∀ {x : ℕ} {s_cap B_min expF : ℝ≥0∞} (d : Multiset View),
      1 ≤ x → (x : ℝ) < spaceReal →
      B_min ≤ budget 0 x →
      ENNReal.ofReal (dc.rEff : ℝ) * B_min ≤ s_cap →
      expF ≤ 1 →
      expF ≤ 1 - (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (dc.rEff : ℝ) * ν)) ^ (x - 1) →
      ¬(2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d) →
      (B_min / ((neighborBound + 1 : ℕ) : ℝ≥0∞)) * expF ≤
        bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) := by
  unfold checkDeltaCand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hidx, hrLo⟩, hrHi⟩, hrSib⟩, hPCcap⟩, hr1561⟩, hpCut_ok⟩
  set c := envD.cells.getD dc.cellIdx defUCell
  have hc_sum : cellSum c ≤ 2 ^ subtreeHeight := by
    rw [show c = envD.cells[dc.cellIdx]'hidx from List.getD_eq_getElem _ _ hidx]
    exact hpD.hcells_sum _ (List.getElem_mem hidx)
  have ⟨hpCut0, hpCut⟩ := checkChernoff_sound hHD hk4 hb32 0 false hpD hc_sum (2 - dc.rEff) false dc.pCut hpCut_ok
  simp only [Bool.false_eq_true, ↓reduceIte, varMarkCap_false] at hpCut
  set S_e : ℝ≥0∞ := ((2 ^ digestBits : ℕ) : ℝ≥0∞)
  have hS_pos : S_e ≠ 0 := by positivity
  have hS_nt : S_e ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = S_e⁻¹ := by unfold ν S_e; push_cast; rfl
  have hS_mul_ν : S_e * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_pos hS_nt]
  have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
  set r_eff : ℝ≥0∞ := ENNReal.ofReal (dc.rEff : ℝ)
  have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
  have hr1 : r_eff ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrHi)
  have h2r_nn : (0 : ℝ) ≤ ((2 - dc.rEff : ℚ) : ℝ) := by
    have : (dc.rEff : ℝ) ≤ 1 := by exact_mod_cast hrHi
    rw [Rat.cast_sub, Rat.cast_ofNat]; linarith
  have h2r_eq : 2 * ν - r_eff * ν = ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) * ν := by
    have h1 : 2 * ν = ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) * ν + r_eff * ν := by
      rw [← add_mul, ← ENNReal.ofReal_add h2r_nn (by exact_mod_cast hr_nn)]
      have : ((2 - dc.rEff : ℚ) : ℝ) + (dc.rEff : ℝ) = 2 := by push_cast; ring
      rw [this]; norm_num
    have hrν_nt : r_eff * ν ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_nt
    rw [h1, ENNReal.add_sub_cancel_right hrν_nt]
  have htermCut : cellExpect (envMu envD) c (fun d => if 2 * ν - r_eff * ν < price d then 1 else 0) ≤
      ENNReal.ofReal (dc.pCut.val : ℝ) := by
    have hfun : (fun d => if 2 * ν - r_eff * ν < price d then (1 : ℝ≥0∞) else 0) =
        fun d => if ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) < ∑ l : Idx, varMark 0 (marksAt l d) then 1 else 0 := by
      funext d
      rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
      have hiff : 2 * ν - r_eff * ν < price d ↔ ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) < S_e * price d := by
        rw [h2r_eq, ← ENNReal.mul_lt_mul_iff_right hS_pos hS_nt]
        have hL : S_e * (ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) * ν) = ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) := by
          rw [mul_comm S_e, mul_assoc, mul_comm ν, hS_mul_ν, mul_one]
        rw [hL]
      simp only [hiff, S_e]
    rw [hfun]; exact hpCut
  refine ⟨hidx, hrLo, hrHi, hr1561, hpCut0, htermCut, ?_⟩
  intro x s_cap B_min expF d hx1 hx hB_le hr_cap hexp1 hexp hgood
  have hr_lt : 2 * ν - r_eff * ν < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal) := by
    have hνR : ν = ENNReal.ofReal (1 / spaceReal) := by
      rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos spaceReal_pos]
      congr 1; unfold spaceReal S_e; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    rw [hνR, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by exact_mod_cast hr_nn),
      ← ENNReal.ofReal_sub _ (mul_nonneg (by exact_mod_cast hr_nn) (div_nonneg zero_le_one spaceReal_pos.le))]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      have hsp1 : (1 : ℝ) < spaceReal := by unfold spaceReal; rw [digestBits_eq]; norm_num
      have h1 : 1 / spaceReal < 1 := (div_lt_one spaceReal_pos).2 hsp1
      exact div_pos (by linarith) spaceReal_pos)).2 ?_
    have h144 : (1 : ℝ) / spaceReal < (dc.rEff : ℝ) := by
      have h1 : ((1 / (2 : ℚ) ^ 100 : ℚ) : ℝ) ≤ (dc.rEff : ℝ) := by exact_mod_cast hrLo
      have h2 : (1 : ℝ) / spaceReal < 1 / (2 : ℝ) ^ 100 := by
        unfold spaceReal; rw [digestBits_eq]; norm_num
      push_cast at h1; linarith
    have hsp := spaceReal_pos
    have : 2 * (1 / spaceReal) - (dc.rEff : ℝ) * (1 / spaceReal) = (2 - (dc.rEff : ℝ)) / spaceReal := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) hsp
  have hr_sib : ((forsTrees + 1 : ℕ) : ℝ≥0∞) * (2 * ν - r_eff * ν) ≤
      ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (r_eff * ν) := by
    rw [h2r_eq, hnb, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_left ?_ ν
    rw [← ENNReal.ofReal_natCast (forsTrees + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show ((1561 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 1561 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : ((((forsTrees + 1 : ℕ) : ℚ) * (2 - dc.rEff) : ℚ) : ℝ) ≤ ((1561 * dc.rEff : ℚ) : ℝ) := by
      exact_mod_cast hrSib
    simpa [Rat.cast_mul, Rat.cast_natCast] using hq
  have hPC_cap : ((forsTrees + 1 : ℕ) : ℝ≥0∞) * (2 * ν) ≤ 1 := by
    rw [← hS_mul_ν, ← mul_assoc]
    refine mul_le_mul_left ?_ ν
    have hq : (((forsTrees + 1 : ℕ) : ℚ) * 2 : ℚ) ≤ (2 : ℚ) ^ digestBits := hPCcap
    have hN : (forsTrees + 1) * 2 ≤ 2 ^ digestBits := by exact_mod_cast hq
    dsimp only [S_e]
    rw [show ((forsTrees + 1 : ℕ) : ℝ≥0∞) * 2 = (((forsTrees + 1) * 2 : ℕ) : ℝ≥0∞) by push_cast; rfl]
    exact_mod_cast hN
  exact bellmanDelta_ge_sib_step hx1 hx hB_le hr_cap hr1 hr_lt hr_sib hPC_cap hexp1 hexp (not_lt.1 hgood)

end Chernoff

/-! ### Section 4: Interval Soundness Helpers & `checkInterval_sound` -/

section Interval

theorem two_pow_eq_ofReal (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl

theorem two_pow_ennreal_eq_ofReal (n : ℕ) : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num)]; norm_num

theorem avgMs_add [Params] (f g : Multiset View → ℝ≥0∞) (ms : Multiset (Fin (2 ^ subtreeHeight))) :
    avgMs (fun d => f d + g d) ms = avgMs f ms + avgMs g ms :=
  Quot.inductionOn ms fun L => by
    change avgL (fun d => f d + g d) L 0 = avgL f L 0 + avgL g L 0
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun e => f e + g e) A d = avgL f A d + avgL g A d := by
      intro A; induction A with
      | nil => intro _; rfl
      | cons l A ih => intro d; simp only [avgL, ih]; exact freshAvg_add Finset.univ _ _
    exact hgen L 0

theorem avgMs_const [Params] (c : ℝ≥0∞) (ms : Multiset (Fin (2 ^ subtreeHeight))) :
    avgMs (fun _ => c) ms = c :=
  Quot.inductionOn ms fun L => by
    change avgL (fun _ => c) L 0 = c
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => c) A d = c := by
      intro A; induction A with
      | nil => intro _; rfl
      | cons _ A ih => intro d; simp only [avgL, ih]; exact freshAvg_const' c
    exact hgen L 0

theorem poisIID_add [Params] (μ : ℝ≥0) (F G : (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => F k + G k) 0 = poisIID μ F 0 + poisIID μ G 0 := by
  have h := poisIID_finset_sum μ (Finset.univ : Finset (Fin 2)) (fun i k => if i = 0 then F k else G k)
  simpa [Fin.sum_univ_two] using h

theorem poisIID_const [Params] (μ : ℝ≥0) (c : ℝ≥0∞) :
    poisIID μ (fun (_ : Idx → ℕ) => c) 0 = c := by
  unfold poisIID; exact poisList_const μ c _ 0

theorem startVal_mono [Params] (wbar : ℝ≥0∞) {f g : Multiset View → ℝ≥0∞} (hfg : ∀ d, f d ≤ g d) (x : ℕ) :
    startVal wbar f x ≤ startVal wbar g x :=
  creations_mono (fun I => virtualOnce_mono_base hfg signatureLimit I 0) x []

theorem startVal_add [Params] (wbar : ℝ≥0∞) (f g : Multiset View → ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun d => f d + g d) x = startVal wbar f x + startVal wbar g x := by
  unfold startVal
  have h1 : (fun I => virtualOnce Finset.univ wbar (fun d => f d + g d) signatureLimit I 0) =
      fun I => virtualOnce Finset.univ wbar f signatureLimit I 0 + virtualOnce Finset.univ wbar g signatureLimit I 0 := by
    funext I; exact virtualOnce_add Finset.univ_nonempty f g signatureLimit I 0
  rw [h1, creations_add]

theorem startVal_const_mul [Params] (wbar c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun d => c * f d) x = c * startVal wbar f x := by
  unfold startVal
  have h1 : (fun I => virtualOnce Finset.univ wbar (fun d => c * f d) signatureLimit I 0) =
      fun I => c * virtualOnce Finset.univ wbar f signatureLimit I 0 := by
    funext I; exact virtualOnce_const_mul c f signatureLimit I 0
  rw [h1, creations_const_mul]

theorem startVal_const [Params] (wbar : ℝ≥0∞) (hw : wbar ≤ 1) (c : ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun _ => c) x = c := by
  unfold startVal
  have hland : landing ≤ 1 := by
    rw [H0.landing_eq_M, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by exact_mod_cast H0.scanM_pos)).2 (by exact_mod_cast H0.scanM_pos))
  have h1 : (fun I : List View => virtualOnce (Finset.univ : Finset View) wbar (fun _ => c) signatureLimit I 0) = fun _ => c := by
    funext I; exact virtualOnce_const (U := (Finset.univ : Finset View)) Finset.univ_nonempty hw c signatureLimit I 0
  rw [h1, creations_const (Finset.univ_nonempty (α := View)) hland c x []]

theorem bellmanDelta_le_mul_sCap [Params] (s_cap B_min P C : ℝ≥0∞) (x : ℕ) :
    bellmanDelta s_cap B_min x P C ≤ (x : ℝ≥0∞) * (s_cap * ν) := by
  induction x with
  | zero => exact bot_le
  | succ r ih =>
      refine (bellmanDelta_step_le_cap s_cap B_min r P C).trans ?_
      calc bellmanDelta s_cap B_min r P C + s_cap * ν
          ≤ (r : ℝ≥0∞) * (s_cap * ν) + s_cap * ν := add_le_add ih le_rfl
        _ = ((r + 1 : ℕ) : ℝ≥0∞) * (s_cap * ν) := by push_cast; ring

theorem bellmanUFn_add_cap [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {s_cap B_min Dcap : ℝ≥0∞}
    (hDcap : ∀ d, bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) ≤ Dcap) (d : Multiset View) :
    bellmanUFn s_cap B_min x d + Dcap =
      (1 - budget 0 x) + excFn x d + (Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) := by
  have hsum1 : bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) ≤ 1 := by
    have h1 := SBellmanU_le_one s_cap B_min 0 x (by simpa using hx) [] d
    simpa [SBellmanU, SOnlyA, SDelta, CoverAny, NearAny] using h1
  have hA_nt : bellmanA 0 x (1 - price d) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hsum1)
  have hD_nt : bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hsum1)
  have hstep : bellmanUFn s_cap B_min x d + bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) = onlyAFn x d := by
    unfold bellmanUFn onlyAFn
    refine ENNReal.eq_sub_of_add_eq hA_nt ?_
    calc (1 - (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d))) +
            bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) + bellmanA 0 x (1 - price d)
        = (1 - (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d))) +
            (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) := by ring
      _ = 1 := tsub_add_cancel_of_le hsum1
  rw [← onlyAFn_eq_add_excFn hx d, ← hstep]
  calc bellmanUFn s_cap B_min x d + Dcap
      = bellmanUFn s_cap B_min x d + (bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) +
          (Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d))) := by
        rw [add_tsub_cancel_of_le (hDcap d)]
    _ = _ := by ring

theorem budget_zero_anti [Params] {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) (hx2 : (x₂ : ℝ) < spaceReal) :
    budget 0 x₂ ≤ budget 0 x₁ := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have h1s0 : 0 ≤ 1 - 1 / spaceReal := by
    rw [sub_nonneg, div_le_one hsp]; unfold spaceReal; exact_mod_cast Nat.one_le_two_pow
  have h1s1 : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  simp only [Nat.cast_zero, sub_zero]
  have hx1_le : (x₁ : ℝ) ≤ x₂ := by exact_mod_cast hle
  refine mul_le_mul ?_ (pow_le_pow_of_le_one h1s0 h1s1 hle) (pow_nonneg h1s0 _) (div_nonneg (by linarith) hsp.le)
  exact div_le_div_of_nonneg_right (by linarith) hsp.le

theorem budget_zero_le_exp [Params] (x : ℕ) (hx : (x : ℝ) < spaceReal) :
    budget 0 x ≤ ENNReal.ofReal ((1 - (x : ℝ) / spaceReal) * Real.exp (-((x : ℝ) / spaceReal))) := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have h1s0 : 0 ≤ 1 - 1 / spaceReal := by
    rw [sub_nonneg, div_le_one hsp]; unfold spaceReal; exact_mod_cast Nat.one_le_two_pow
  have hpow : (1 - 1 / spaceReal) ^ x ≤ Real.exp (-((x : ℝ) / spaceReal)) := by
    have h1 : 1 - 1 / spaceReal ≤ Real.exp (-(1 / spaceReal)) := by
      have := Real.add_one_le_exp (-(1 / spaceReal)); linarith
    calc (1 - 1 / spaceReal) ^ x ≤ (Real.exp (-(1 / spaceReal))) ^ x := pow_le_pow_left₀ h1s0 h1 x
      _ = Real.exp ((x : ℝ) * -(1 / spaceReal)) := (Real.exp_nat_mul _ x).symm
      _ = Real.exp (-((x : ℝ) / spaceReal)) := by congr 1; ring
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  rw [Nat.cast_zero, hfrac]
  exact mul_le_mul_of_nonneg_left hpow (by rw [sub_nonneg, div_le_one hsp]; linarith)

theorem budget_zero_ge_expUp [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal) {b : ℚ}
    (_hb0 : 0 ≤ b)
    (harg : (x : ℚ) / ((2 : ℚ) ^ digestBits - 1) < 16)
    (hchk : b * expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 ≤ 1 - (x : ℚ) / (2 : ℚ) ^ digestBits) :
    ENNReal.ofReal (b : ℝ) ≤ budget 0 x := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hsp1 : (1 : ℝ) < spaceReal := by rw [hsp_eq, digestBits_eq]; norm_num
  have h1S : 0 < (2 : ℝ) ^ digestBits - 1 := by linarith
  have harg_nn : (0 : ℚ) ≤ (x : ℚ) / ((2 : ℚ) ^ digestBits - 1) := by
    refine div_nonneg (Nat.cast_nonneg _) ?_
    have : (1 : ℚ) < (2 : ℚ) ^ digestBits := by rw [digestBits_eq]; norm_num
    linarith
  have hexpUp : Real.exp ((x : ℝ) / (spaceReal - 1)) ≤ (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ) := by
    have h1 := exp_le_expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 harg_nn (by norm_num at harg ⊢; linarith)
    simpa [hsp_eq] using h1
  have hbase : Real.exp (-(1 / (spaceReal - 1))) ≤ 1 - 1 / spaceReal := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ 1 / spaceReal) ((div_lt_one hsp).2 hsp1)
    have heq : -(1 / spaceReal) / (1 - 1 / spaceReal) = -(1 / (spaceReal - 1)) := by
      field_simp [hsp.ne', h1S.ne']
    rwa [heq] at h1
  have hpow : 1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ) ≤ (1 - 1 / spaceReal) ^ x := by
    calc 1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ)
        ≤ 1 / Real.exp ((x : ℝ) / (spaceReal - 1)) := one_div_le_one_div_of_le (Real.exp_pos _) hexpUp
      _ = Real.exp (-((x : ℝ) / (spaceReal - 1))) := by rw [Real.exp_neg, one_div]
      _ = (Real.exp (-(1 / (spaceReal - 1)))) ^ x := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 1 / spaceReal) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le hbase x
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  have hchkR : (b : ℝ) * (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ) ≤ 1 - (x : ℝ) / spaceReal := by
    have hq : ((b * expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℚ) : ℝ) ≤
        ((1 - (x : ℚ) / (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by exact_mod_cast hchk
    simpa [hsp_eq] using hq
  have hepos : (0 : ℝ) < (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hexpUp
  rw [Nat.cast_zero, hfrac]
  calc (b : ℝ) ≤ (1 - (x : ℝ) / spaceReal) * (1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 14 64 : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hepos]; exact hchkR
    _ ≤ (1 - (x : ℝ) / spaceReal) * (1 - 1 / spaceReal) ^ x :=
        mul_le_mul_of_nonneg_left hpow (by rw [sub_nonneg, div_le_one hsp]; linarith)

theorem budget_zero_ge_bernoulli [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal) {b : ℚ}
    (hchk : b ≤ (1 - (x : ℚ) / (2 : ℚ) ^ digestBits) * (1 - (x : ℚ) / (2 : ℚ) ^ digestBits)) :
    ENNReal.ofReal (b : ℝ) ≤ budget 0 x := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  have h1x_nn : 0 ≤ 1 - (x : ℝ) / spaceReal := by rw [sub_nonneg, div_le_one hsp]; linarith
  have hber : 1 - (x : ℝ) / spaceReal ≤ (1 - 1 / spaceReal) ^ x := by
    have hge : (-2 : ℝ) ≤ -(1 / spaceReal) := by
      have : 1 / spaceReal ≤ 1 := (div_le_one hsp).2 (by rw [hsp_eq, digestBits_eq]; norm_num)
      linarith
    have h1 := one_add_mul_le_pow hge x
    have heq1 : 1 + -(1 / spaceReal) = 1 - 1 / spaceReal := by ring
    have heq2 : 1 + (x : ℝ) * -(1 / spaceReal) = 1 - (x : ℝ) / spaceReal := by ring
    rwa [heq1, heq2] at h1
  have hchkR : (b : ℝ) ≤ (1 - (x : ℝ) / spaceReal) * (1 - (x : ℝ) / spaceReal) := by
    have hq : (b : ℝ) ≤ (((1 - (x : ℚ) / (2 : ℚ) ^ digestBits) * (1 - (x : ℚ) / (2 : ℚ) ^ digestBits) : ℚ) : ℝ) := by
      exact_mod_cast hchk
    simpa [hsp_eq] using hq
  rw [Nat.cast_zero, hfrac]
  exact hchkR.trans (mul_le_mul_of_nonneg_left hber h1x_nn)

theorem budget_zero_le_pow_bStar [Params] {xLo x : ℕ} (hxLo : 1 ≤ xLo) (hle : xLo ≤ x)
    (hx : (x : ℝ) < spaceReal) {bStar : ℚ}
    (hb0 : 0 ≤ bStar) (hbS : bStar < (2 : ℚ) ^ digestBits)
    (hc0 : 0 ≤ bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)
    (harg : ((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1) < 16)
    (hchk : bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1 ≤ 1 ∨
      (1 - (xLo : ℚ) / (2 : ℚ) ^ digestBits) *
      expUp (((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)) 14 64 ≤ 1) :
    budget 0 x ≤ (1 - ENNReal.ofReal (bStar : ℝ) * ν) ^ x := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hνR : ν = ENNReal.ofReal (1 / spaceReal) := by
    unfold ν spaceReal; rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; exact two_pow_ennreal_eq_ofReal digestBits
  set a : ℝ := (bStar : ℝ) / spaceReal
  have ha0 : 0 ≤ a := div_nonneg (by exact_mod_cast hb0) hsp.le
  have ha1 : a < 1 := (div_lt_one hsp).2 (by rw [hsp_eq]; exact_mod_cast hbS)
  have h1a_eq : 1 - ENNReal.ofReal (bStar : ℝ) * ν = ENNReal.ofReal (1 - a) := by
    rw [hνR, ← ENNReal.ofReal_mul (by exact_mod_cast hb0), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity)]
    congr 1; simp only [a]; ring
  rw [h1a_eq, ← ENNReal.ofReal_pow (sub_nonneg.2 ha1.le)]
  refine (budget_zero_le_exp x hx).trans (ENNReal.ofReal_le_ofReal ?_)
  set cQ : ℚ := bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1
  set uLoQ : ℚ := (xLo : ℚ) / (2 : ℚ) ^ digestBits
  have huLo_pos : (0 : ℝ) < uLoQ := by
    have : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]; positivity
  have hu_le : (uLoQ : ℝ) ≤ (x : ℝ) / spaceReal := by
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, ← hsp_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hsp.le
  have hexpUp : Real.exp ((uLoQ : ℝ) * (cQ : ℝ)) ≤ (expUp (uLoQ * cQ) 14 64 : ℝ) := by
    have h1 := exp_le_expUp (uLoQ * cQ) 14 64 (mul_nonneg (by unfold uLoQ; positivity) hc0)
      (by norm_num at harg ⊢; linarith)
    simpa [Rat.cast_mul] using h1
  have h1uLo_nn : 0 ≤ 1 - (uLoQ : ℝ) := by
    have hxLoS : (xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hle) hx
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, ← hsp_eq]
    rw [sub_nonneg, div_le_one hsp]; linarith
  have hchkR : (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ)) ≤ 1 := by
    rcases hchk with hc1 | hexp_chk
    · have huc_le : (uLoQ : ℝ) * (cQ : ℝ) ≤ (uLoQ : ℝ) := by
        have : (cQ : ℝ) ≤ 1 := by exact_mod_cast hc1
        nlinarith
      calc (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ))
          ≤ (1 - (uLoQ : ℝ)) * Real.exp (uLoQ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 huc_le) h1uLo_nn
        _ ≤ Real.exp (-(uLoQ : ℝ)) * Real.exp (uLoQ : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(uLoQ : ℝ))]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · calc (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ))
          ≤ (1 - (uLoQ : ℝ)) * (expUp (uLoQ * cQ) 14 64 : ℝ) := mul_le_mul_of_nonneg_left hexpUp h1uLo_nn
        _ ≤ 1 := by
            have hq : (((1 - uLoQ) * expUp (uLoQ * cQ) 14 64 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hexp_chk
            simpa using hq
  have h1u := one_sub_le_exp_of_le (by exact_mod_cast hc0) huLo_pos hu_le hchkR
  have hc1_eq : (cQ : ℝ) + 1 = (bStar : ℝ) / (1 - a) := by
    simp only [cQ, a, hsp_eq, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]; ring
  calc (1 - (x : ℝ) / spaceReal) * Real.exp (-((x : ℝ) / spaceReal))
      ≤ Real.exp (-((x : ℝ) / spaceReal) * (cQ : ℝ)) * Real.exp (-((x : ℝ) / spaceReal)) :=
        mul_le_mul_of_nonneg_right h1u (Real.exp_pos _).le
    _ = Real.exp (-((x : ℝ) / spaceReal) * ((cQ : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp ((x : ℝ) * (-a / (1 - a))) := by
        rw [hc1_eq]; congr 1; simp only [a]; field_simp [hsp.ne', (sub_pos.2 ha1).ne']
    _ = (Real.exp (-a / (1 - a))) ^ x := Real.exp_nat_mul _ x
    _ ≤ (1 - a) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub ha0 ha1) x

theorem wbarOf_mul_landing_le [Params] {x xHi : ℕ} (hle : x ≤ xHi)
    (hfairHi : xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi + (2 * H0.scanM - 1) ≤ 2 ^ digestBits) :
    H0.LmaxOf x ≤ H0.LmaxOf xHi ∧
    FairS (H0.wbarOf x) (x + digestAttemptLimit) (H0.LmaxOf x) ∧
    landing * H0.wbarOf x ≤ ENNReal.ofReal ((((2 * (H0.scanM : ℚ) - 1) /
      ((H0.scanM : ℚ) * ((2 : ℚ) ^ digestBits - ((xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi : ℕ) : ℚ))) : ℚ) : ℝ)) := by
  have hLm : H0.LmaxOf x ≤ H0.LmaxOf xHi := by
    unfold H0.LmaxOf
    have : (x + 64 * H0.scanM - 1) / (64 * H0.scanM) ≤ (xHi + 64 * H0.scanM - 1) / (64 * H0.scanM) :=
      Nat.div_le_div_right (by omega)
    omega
  have hfair_q : x + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf x + (2 * H0.scanM - 1) ≤ 2 ^ digestBits := by
    have : (H0.scanM - 1) * H0.LmaxOf x ≤ (H0.scanM - 1) * H0.LmaxOf xHi := Nat.mul_le_mul_left _ hLm
    omega
  refine ⟨hLm, by simpa [digestAttemptLimit] using H0.fair_of x hfair_q, ?_⟩
  rw [H0.landing_eq_M]
  unfold H0.wbarOf
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMpos : (0 : ℝ) < H0.scanM := by exact_mod_cast H0.scanM_pos
  have hdenHi_le : H0.denOf xHi ≤ H0.denOf x := by
    unfold H0.denOf
    have : (H0.scanM - 1) * H0.LmaxOf x ≤ (H0.scanM - 1) * H0.LmaxOf xHi := Nat.mul_le_mul_left _ hLm
    omega
  have hdenHi_pos : (0 : ℝ) < H0.denOf xHi := by
    unfold H0.denOf
    have hM1 : 1 ≤ H0.scanM := H0.scanM_pos
    exact_mod_cast (by omega : 0 < 2 ^ digestBits - (xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi))
  have hdenHi_eq : (H0.denOf xHi : ℝ) = (2 : ℝ) ^ digestBits - ((xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi : ℕ) : ℝ) := by
    unfold H0.denOf
    rw [Nat.cast_sub (by omega)]
    push_cast; rfl
  have hnum_nn : (0 : ℝ) ≤ 2 * (H0.scanM : ℝ) - 1 := by
    have : (1 : ℝ) ≤ H0.scanM := by exact_mod_cast H0.scanM_pos
    linarith
  have h1 : 1 / (H0.scanM : ℝ) * ((2 * (H0.scanM : ℝ) - 1) / (H0.denOf x : ℝ)) ≤
      1 / (H0.scanM : ℝ) * ((2 * (H0.scanM : ℝ) - 1) / (H0.denOf xHi : ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum_nn hdenHi_pos (by exact_mod_cast hdenHi_le)) (by positivity)
  refine h1.trans (le_of_eq ?_)
  have hdenHi_ne : (2 : ℝ) ^ digestBits - ((xHi : ℝ) + 2 ^ 32 + ((H0.scanM - 1 : ℕ) : ℝ) * (H0.LmaxOf xHi : ℝ)) ≠ 0 := by
    have h0 := hdenHi_pos.ne'
    rw [hdenHi_eq] at h0; push_cast at h0
    have h32 : (4294967296 : ℝ) = (2 : ℝ) ^ 32 := by norm_num
    rwa [h32] at h0
  rw [hdenHi_eq]; push_cast
  field_simp [hMpos.ne', hdenHi_ne]

theorem price_le_one [Params] (d : Multiset View) : price d ≤ 1 := by
  rw [price_decomp]
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  calc ∑ l : Idx, κE * yM (marksAt l d)
      ≤ ∑ _l : Idx, κE * 1 := Finset.sum_le_sum fun l _ => mul_le_mul_right (yM_le_one _) κE
    _ = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * κE := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by
        rw [hκ_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
          one_mul]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) Params.subtreeHeight_le

theorem priceNear_le_forsTrees [Params] (d : Multiset View) : priceNear d ≤ (forsTrees : ℝ≥0∞) := by
  unfold priceNear; rw [priceNearU_decomp]
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  calc ∑ l : Idx, κE * yNU (marksAt l d)
      ≤ ∑ _l : Idx, κE * (forsTrees : ℝ≥0∞) := Finset.sum_le_sum fun l _ => mul_le_mul_right (yNU_le _) κE
    _ = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * κE * (forsTrees : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (forsTrees : ℝ≥0∞) := by
        refine mul_le_mul_left ?_ _
        rw [hκ_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
          one_mul]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) Params.subtreeHeight_le
    _ = _ := one_mul _

theorem cHit_slack_absorb [Params] {x xHi Q : ℕ} (hx1 : 1 ≤ x) (hxHi : x ≤ xHi) (h2x : 2 * xHi < 2 ^ digestBits)
    (hN38 : signatureLimit < 2 ^ 38) (Pwin : ℝ≥0∞)
    (hmain : cHit * Pwin ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (((1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)) : ℚ) : ℝ) +
      lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν +
      ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail) :
    Pwin + 2 * ((Q : ℝ≥0∞) / 2 ^ 256) ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hD : digestBits = 160 := digestBits_eq
  set T : ℝ≥0∞ := ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞)
  have hT_eq : T = ENNReal.ofReal (((x : ℝ) + 1) / (2 : ℝ) ^ 159) := by
    unfold T; rw [hD, show 160 - 1 = 159 by norm_num,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 159)]
    congr 1
    · rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    · exact two_pow_eq_ofReal 159
  have h2xν_eq : 2 * (x : ℝ≥0∞) * ν * ENNReal.ofReal (((1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)) : ℚ) : ℝ) ≤
      ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
    have hνR : ν = ENNReal.ofReal (1 / (2 : ℝ) ^ 160) := by
      unfold ν; rw [hD, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1; exact two_pow_ennreal_eq_ofReal 160
    rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxle : (x : ℝ) ≤ xHi := by exact_mod_cast hxHi
    have h1 : (x : ℝ) * (1 + 1 / (xHi : ℝ)) ≤ (x : ℝ) + 1 := by
      rw [mul_add, mul_one, mul_one_div]
      have : (x : ℝ) / (xHi : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le hx_pos hxle)).2 hxle
      linarith
    have h2 : 2 * (x : ℝ) * (1 / (2 : ℝ) ^ 160) * ((1 - 1 / (2 : ℝ) ^ 40) * (1 + 1 / (xHi : ℝ))) =
        (1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) * (1 + 1 / (xHi : ℝ))) / (2 : ℝ) ^ 159) := by ring
    push_cast; rw [h2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)
  have hlam := H0.lam_start_le_pow x 512 le_rfl
  have hfail := expectedFail_le_pow 512 le_rfl
  have hcHit_eq : cHit = ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 128) := by
    unfold cHit digestAttemptLimit
    rw [GraphView.card_randomness, hD, two_pow_eq_ofReal 32, two_pow_eq_ofReal 160,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ 160 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 128 := by rw [← pow_add]
    rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 128 ≠ 0)]
  have hPwin_le : Pwin + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤ T := by
    have hc_pos : cHit ≠ 0 := by rw [hcHit_eq]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    have hc_nt : cHit ≠ ⊤ := by rw [hcHit_eq]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hc_pos hc_nt, mul_add]
    have h4x : (((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal ((2 : ℝ) ^ 162) := by
      rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 4 * (x + signatureLimit) ≤ 2 ^ 162 := by rw [hD] at h2x; omega
      exact_mod_cast h1
    have hpow512 : (2 : ℝ≥0∞)⁻¹ ^ 512 = ENNReal.ofReal (1 / (2 : ℝ) ^ 512) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow,
        two_pow_ennreal_eq_ofReal 512]
    have h256 : cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) ≤
        ENNReal.ofReal ((1 / (2 : ℝ) ^ 96) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
      calc cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256))
          ≤ 1 * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) := mul_le_mul_left cHit_le_one _
        _ = ENNReal.ofReal ((1 / (2 : ℝ) ^ 96) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
            rw [one_mul, two_pow_ennreal_eq_ofReal 256, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              show ((x + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((x : ℝ) + 1) by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl,
              ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            have hpow : (2 : ℝ) ^ 256 = 2 * (2 : ℝ) ^ 96 * (2 : ℝ) ^ 159 := by ring
            rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 96 ≠ 0), (by positivity : (2 : ℝ) ^ 159 ≠ 0)]
    have hpair : (x : ℝ≥0∞) * ν * ν ≤
        ENNReal.ofReal ((1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
      have hνR : ν = ENNReal.ofReal (1 / (2 : ℝ) ^ 160) := by
        unfold ν; rw [hD, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1; exact two_pow_ennreal_eq_ofReal 160
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (2 : ℝ) ^ 160 * (2 : ℝ) ^ 160 = (2 : ℝ) ^ 161 * (2 : ℝ) ^ 159 := by ring
      have hxle : (x : ℝ) ≤ (x : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      calc (x : ℝ) * (1 / (2 : ℝ) ^ 160) * (1 / (2 : ℝ) ^ 160)
          = (x : ℝ) / ((2 : ℝ) ^ 160 * (2 : ℝ) ^ 160) := by ring
        _ = (1 / (2 : ℝ) ^ 161) * ((x : ℝ) / (2 : ℝ) ^ 159) := by rw [hpow]; ring
        _ ≤ (1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) := by gcongr
    have hL : cHit * Pwin ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
        1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
        (2 : ℝ) ^ 162 * (1 / (2 : ℝ) ^ 512)) := by
      calc cHit * Pwin
          ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) +
            ENNReal.ofReal (1 / (2 : ℝ) ^ 512) +
            ENNReal.ofReal ((1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) +
            ENNReal.ofReal ((2 : ℝ) ^ 162) * ENNReal.ofReal (1 / (2 : ℝ) ^ 512) := by
              refine hmain.trans (add_le_add (add_le_add (add_le_add h2xν_eq ?_) hpair) ?_)
              · rwa [hpow512] at hlam
              · refine mul_le_mul' h4x ?_; rwa [hpow512] at hfail
        _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc cHit * Pwin + cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256))
        ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
            1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
            (2 : ℝ) ^ 162 * (1 / (2 : ℝ) ^ 512)) +
          ENNReal.ofReal ((1 / (2 : ℝ) ^ 96) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := add_le_add hL h256
      _ = ENNReal.ofReal (((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
            1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 161) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159) +
            (2 : ℝ) ^ 162 * (1 / (2 : ℝ) ^ 512)) +
            (1 / (2 : ℝ) ^ 96) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 128) * (((x : ℝ) + 1) / (2 : ℝ) ^ 159)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hx1R : (2 : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ x + 1)
          have hTmin : (1 : ℝ) / (2 : ℝ) ^ 158 ≤ ((x : ℝ) + 1) / (2 : ℝ) ^ 159 := by
            have : (2 : ℝ) / (2 : ℝ) ^ 159 = 1 / (2 : ℝ) ^ 158 := by norm_num
            rw [← this]; exact div_le_div_of_nonneg_right hx1R (by positivity)
          have hnum : (1 : ℝ) / (2 : ℝ) ^ 512 + (2 : ℝ) ^ 162 * (1 / (2 : ℝ) ^ 512) ≤
              (1 / (2 : ℝ) ^ 40 - 1 / (2 : ℝ) ^ 128 - 1 / (2 : ℝ) ^ 96 - 1 / (2 : ℝ) ^ 161) * (1 / (2 : ℝ) ^ 158) := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 162 := one_le_pow₀ (by norm_num)
            have h2 : (1 : ℝ) / (2 : ℝ) ^ 512 + (2 : ℝ) ^ 162 * (1 / (2 : ℝ) ^ 512) ≤
                (2 : ℝ) ^ 163 / (2 : ℝ) ^ 512 := by
              have h163 : (2 : ℝ) ^ 163 = (2 : ℝ) ^ 162 + (2 : ℝ) ^ 162 := by ring
              have hpos : (0 : ℝ) < (2 : ℝ) ^ 512 := by positivity
              rw [h163, add_div, mul_one_div]
              exact add_le_add (div_le_div_of_nonneg_right h1 hpos.le) le_rfl
            have h3 : (2 : ℝ) ^ 163 / (2 : ℝ) ^ 512 = 1 / (2 : ℝ) ^ 349 := by
              have : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 163 * (2 : ℝ) ^ 349 := by rw [← pow_add]
              rw [this]; field_simp [(by positivity : (2 : ℝ) ^ 163 ≠ 0), (by positivity : (2 : ℝ) ^ 349 ≠ 0)]
            have h4 : (1 : ℝ) / (2 : ℝ) ^ 349 ≤ 1 / (2 : ℝ) ^ 199 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            have h5 : (1 : ℝ) / (2 : ℝ) ^ 199 = (1 / (2 : ℝ) ^ 41) * (1 / (2 : ℝ) ^ 158) := by
              have : (2 : ℝ) ^ 199 = (2 : ℝ) ^ 41 * (2 : ℝ) ^ 158 := by rw [← pow_add]
              rw [this]; field_simp [(by positivity : (2 : ℝ) ^ 41 ≠ 0), (by positivity : (2 : ℝ) ^ 158 ≠ 0)]
            have h6 : (1 : ℝ) / (2 : ℝ) ^ 41 ≤ 1 / (2 : ℝ) ^ 40 - 1 / (2 : ℝ) ^ 128 - 1 / (2 : ℝ) ^ 96 - 1 / (2 : ℝ) ^ 161 := by norm_num
            have h7 : (1 / (2 : ℝ) ^ 41) * (1 / (2 : ℝ) ^ 158) ≤
                (1 / (2 : ℝ) ^ 40 - 1 / (2 : ℝ) ^ 128 - 1 / (2 : ℝ) ^ 96 - 1 / (2 : ℝ) ^ 161) * (1 / (2 : ℝ) ^ 158) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
            linarith
          nlinarith
      _ = cHit * T := by rw [hcHit_eq, hT_eq, ENNReal.ofReal_mul (by norm_num)]
  calc Pwin + 2 * ((Q : ℝ≥0∞) / 2 ^ 256)
      ≤ Pwin + (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256)) :=
        add_le_add le_rfl (seedTerm_split Q (x + 1))
    _ = (Pwin + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by ring
    _ ≤ T + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := add_le_add hPwin_le le_rfl

/-- Helper: `cellProb μ c > 0` for `μ > 0` and `cellSum c ≤ 2^b`, hence `0 ≤ env.cellP.getD i 0`. -/
theorem env_cellP_nonneg [Params] {env : PoisEnvCert} (hp : PoisEnvProps env) {i : ℕ} (hi : i < env.cells.length) :
    (0 : ℝ) ≤ env.cellP.getD i 0 := by
  set c := env.cells.getD i defUCell
  have hc_sum : cellSum c ≤ 2 ^ subtreeHeight := by
    dsimp only [c]; rw [List.getD_eq_getElem _ _ hi]; exact hp.hcells_sum _ (List.getElem_mem hi)
  have hprob_pos : 0 < cellProb (envMu env) c := by
    unfold cellProb
    have hcnt : 0 < cellCount (2 ^ subtreeHeight) c := by
      unfold cellCount; unfold cellSum at hc_sum
      have := Nat.choose_pos (by omega : n4Of c ≤ 2 ^ subtreeHeight)
      have := Nat.choose_pos (by omega : c.2.1 ≤ 2 ^ subtreeHeight - n4Of c)
      have := Nat.choose_pos (by omega : c.2.2.1 ≤ 2 ^ subtreeHeight - n4Of c - c.2.1)
      have := Nat.choose_pos (by omega : c.2.2.2.1 ≤ 2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1)
      have := Nat.choose_pos (by omega : c.2.2.2.2 ≤ 2 ^ subtreeHeight - n4Of c - c.2.1 - c.2.2.1 - c.2.2.2.1)
      positivity
    have hpw_pos : ∀ n, 0 < poisW (envMu env) n := fun n => by
      rw [poisW_eq_pR, ENNReal.ofReal_pos]; unfold pR
      have hμR : (0 : ℝ) < (envMu env : ℝ) := by rw [hp.hμ_eq]; exact_mod_cast hp.hμ_pos
      positivity
    refine pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_) ?_)
    · exact_mod_cast hcnt.ne'
    · exact pow_ne_zero _ (hpw_pos 4).ne'
    · exact pow_ne_zero _ (hpw_pos 5).ne'
    · exact pow_ne_zero _ (hpw_pos 6).ne'
    · exact pow_ne_zero _ (hpw_pos 7).ne'
    · exact pow_ne_zero _ (hpw_pos 8).ne'
    · exact pow_ne_zero _ (pSmK_pos _ (smCut_pos c)).ne'
  by_contra hlt; push Not at hlt
  have hge := hp.hcellP_ge i hi; rw [ENNReal.ofReal_eq_zero.2 hlt.le] at hge
  exact hprob_pos.not_ge hge

private theorem binTilt_ge1 (D xHi : ℕ) : 1 ≤ binTilt D xHi := by
  unfold binTilt; split_ifs <;> omega

private theorem binExp_le {r : ℕ} {x : ℝ} {u : ℚ} (hx : x ≤ (u : ℝ)) (hu : 0 ≤ u)
    (hu4096 : ((r - 1 : ℕ) : ℚ) * u < 4096) :
    Real.exp (((r - 1 : ℕ) : ℝ) * x) ≤ (expUp (((r - 1 : ℕ) : ℚ) * u) 12 64 : ℝ) := by
  refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))).trans ?_
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    exp_le_expUp (((r - 1 : ℕ) : ℚ) * u) 12 64 (mul_nonneg (Nat.cast_nonneg _) hu) (by norm_num; linarith)

theorem excCells_term_nonneg {p a0 : ℚ} (xLo : ℕ) (hp : (0 : ℝ) ≤ p) (ha0 : 0 ≤ a0) (ha1 : a0 < 1) :
    let lin := (xLo : ℚ) * a0
    let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
    (0 : ℝ) ≤ ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ) := by
  intro lin expB
  rw [Rat.cast_mul]; refine mul_nonneg hp ?_
  split_ifs with hle
  · dsimp only [lin]; rw [Rat.cast_mul, Rat.cast_natCast]; exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast ha0)
  · dsimp only [expB]
    split_ifs with hlt
    · rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one]
      have harg_nn : (0 : ℚ) ≤ (xLo : ℚ) * a0 / (1 - a0) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0) (by linarith)
      have he1 : (1 : ℝ) ≤ (expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 : ℝ) :=
        (Real.one_le_exp (by exact_mod_cast harg_nn)).trans
          (exp_le_expUp _ 12 64 harg_nn (by norm_num; linarith))
      have : 1 / (expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 : ℝ) ≤ 1 := (div_le_one (by linarith)).2 he1
      linarith
    · norm_num

/-- Bound on `startVal wbar (if isCap5 then excFnCap5 x else excFn x) x / (2 * x * ν)` from `excTab` and `envE`. -/
theorem excRat_sound [Params] (hHD : totalHeight ≤ digestBits) (isCap5 : Bool)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {excTab : HingeTableCert}
    (_htab_len : excTab.certs.length = envE.cells.length)
    (htab_ok : ∀ i < envE.cells.length,
      let ch := excTab.certs.getD i defChernoff
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu envE) (envE.cells.getD i defUCell)
        (fun d => (∑ l : Idx, varMarkCap 0 isCap5 (marksAt l d)) - ENNReal.ofReal (excTab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ))
    {xLo xHi x : ℕ} (hxLo : 1 ≤ xLo) (hleLo : xLo ≤ x) (hleHi : x ≤ xHi) (h2x : 2 * xHi < 2 ^ digestBits)
    {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1)
    {xlw : ℚ} (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw < 4096)
    (hb0 : 0 ≤ excTab.thr) (hbS : excTab.thr < (2 : ℚ) ^ digestBits)
    (hc0 : 0 ≤ excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1)
    (harg : ((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1) < 16)
    (hchk : excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1 ≤ 1 ∨
      (1 - (xLo : ℚ) / (2 : ℚ) ^ digestBits) *
      expUp (((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1)) 14 64 ≤ 1)
    (ha0lt : ∀ i < envE.cells.length,
      (excTab.certs.getD i defChernoff).val < (2 : ℚ) ^ digestBits - excTab.thr) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (xLo : ℚ) / S
    let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
    let binE : ℚ := expUp (((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits xHi : ℚ) ^ (envE.kMax + 1)
    let excCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := (excTab.certs.getD i defChernoff).val
      let a0 := h / (S - excTab.thr)
      let lin := (xLo : ℚ) * a0
      let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then
          1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    let excRest : ℚ := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
    let excRat : ℚ := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo)
    startVal wbar (if isCap5 then excFnCap5 x else excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
  intro S uLo bLoUb binE excCells excRest excRat
  set fExc : Multiset View → ℝ≥0∞ := if isCap5 then excFnCap5 x else excFn x
  set pExc : Multiset View → ℝ≥0∞ := if isCap5 then priceCap5 else price
  have hfExc_mono : Monotone' fExc := by cases isCap5 <;> [exact excFn_mono x; exact excFnCap5_mono x]
  have hfExc_le1 : ∀ d, fExc d ≤ 1 := by cases isCap5 <;> [exact excFn_le_one x; exact excFnCap5_le_one x]
  have hfExc_symm : IndexSymm fExc := by cases isCap5 <;> [exact excFn_indexSymm x; exact excFnCap5_indexSymm x]
  have hfExc_le_exc : ∀ d, fExc d ≤ excFn x d := fun d => by
    cases isCap5
    · exact le_rfl
    · unfold fExc excFnCap5 excFn
      exact tsub_le_tsub_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left (priceCap5_le_price d) 1) x) 1) _
  have hpExc_le1 : ∀ d, pExc d ≤ 1 := fun d => by
    cases isCap5
    · exact price_le_one d
    · exact (priceCap5_le_price d).trans (price_le_one d)
  have hsum_pExc : ∀ d, ∑ l : Idx, varMarkCap 0 isCap5 (marksAt l d) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * pExc d := fun d => by
    cases isCap5
    · simpa [pExc, varMarkCap_false] using sum_varMark_eq hHD 0 d
    · exact sum_varMarkCap_eq hHD d
  have hxS : (x : ℝ) < spaceReal := by
    unfold spaceReal; exact_mod_cast (by omega : x < 2 ^ digestBits)
  have hxLoS : (xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hleLo) hxS
  have hS_pos : (0 : ℝ) < S := by unfold S; positivity
  have hsp_eq : spaceReal = (S : ℝ) := by unfold spaceReal S; push_cast; rfl
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  -- Step 1: Monotone Poissonization for `fExc`
  have hpois := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits xHi) (binTilt_ge1 digestBits xHi) wbar hwbar x envE.kMax (envMu envE) hμ_pos
    hfExc_mono hfExc_le1 hpE.hpois_tail ht1
  -- Step 2: Upper bound on `budget 0 x`
  have hbUb : budget 0 x ≤ ENNReal.ofReal (bLoUb : ℝ) := by
    refine (budget_zero_anti hleLo hxS).trans ((budget_zero_le_exp xLo hxLoS).trans (ENNReal.ofReal_le_ofReal ?_))
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have he2 : (expLow uLo 16 64 : ℝ) ≤ Real.exp (uLo : ℝ) := expLow_le uLo 16 64 huLo_nn
    have huR : (xLo : ℝ) / spaceReal = (uLo : ℝ) := by simp only [uLo, hsp_eq, Rat.cast_div, Rat.cast_natCast]
    have h1u_nn : 0 ≤ 1 - (uLo : ℝ) := by rw [← huR, sub_nonneg, div_le_one spaceReal_pos]; linarith
    rw [huR, Real.exp_neg, ← div_eq_mul_inv]
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_le_div_of_nonneg_left h1u_nn (by linarith) he2
  have hbUb_nn : (0 : ℝ) ≤ bLoUb := by
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have h1u_nn : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
      have : (xLo : ℝ) < (S : ℝ) := by rw [← hsp_eq]; exact hxLoS
      simp only [uLo, Rat.cast_div, Rat.cast_natCast]; rw [sub_nonneg, div_le_one hS_pos]; linarith
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u_nn (by linarith)
  -- Step 3: Cell decomposition of `poisIID (envMu envE) (avgK fExc) 0`
  have hBpow := budget_zero_le_pow_bStar hxLo hleLo hxS hb0 hbS hc0 harg hchk
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_e_pos hS_e_nt]
  have hbStar_lt1 : ENNReal.ofReal (excTab.thr : ℝ) * ν < 1 := by
    have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
      rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
      congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    rw [hνR, ← ENNReal.ofReal_mul (by exact_mod_cast hb0), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by
      rw [mul_one_div, div_lt_one hS_pos]; unfold S; exact_mod_cast hbS)
  have hcell_bound : ∀ i < envE.cells.length,
      cellProb (envMu envE) (envE.cells.getD i defUCell) *
        cellExpect (envMu envE) (envE.cells.getD i defUCell) fExc ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
        (let p := envE.cellP.getD i 0
         let h := (excTab.certs.getD i defChernoff).val
         let a0 := h / (S - excTab.thr)
         let lin := (xLo : ℚ) * a0
         let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
         ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ))) := by
    intro i hi
    set c := envE.cells.getD i defUCell
    have hc_sum : cellSum c ≤ 2 ^ subtreeHeight := by
      rw [show c = envE.cells[i]'hi from List.getD_eq_getElem _ _ hi]
      exact hpE.hcells_sum _ (List.getElem_mem hi)
    have ⟨hh0, hch_le⟩ := htab_ok i hi
    set hQ := (excTab.certs.getD i defChernoff).val
    set a0Q : ℚ := hQ / (S - excTab.thr)
    have hSb_pos : (0 : ℝ) < (S : ℝ) - (excTab.thr : ℝ) := by
      have hltS : (excTab.thr : ℝ) < S := by unfold S; exact_mod_cast hbS
      linarith
    have ha0_nnQ : (0 : ℚ) ≤ a0Q := div_nonneg hh0 (sub_nonneg.2 hbS.le)
    have ha0_lt1Q : a0Q < 1 := (div_lt_one (sub_pos.2 hbS)).2 (ha0lt i hi)
    have ha0_nn : (0 : ℝ) ≤ a0Q := by exact_mod_cast ha0_nnQ
    have ha0_lt1 : (a0Q : ℝ) < 1 := by exact_mod_cast ha0_lt1Q
    -- Jensen on `excFn_le_budget_hinge` / `excFnCap5_le_budget_hinge`
    have hratio_le : cellExpect (envMu envE) c (fun d => (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
        (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ≤ ENNReal.ofReal (a0Q : ℝ) := by
      have h1b_eq : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν = ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν := by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (S : ℝ) * ν := by
          have : ENNReal.ofReal (S : ℝ) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
            unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
          rw [this, hS_mul_ν]
        have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
        rw [h1, ← ENNReal.sub_mul (fun _ _ => hν_nt), ← ENNReal.ofReal_sub (S : ℝ) (by exact_mod_cast hb0)]
      have hfun : (fun d => (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
            (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) =
          fun d => (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)))⁻¹ *
            ((∑ l : Idx, varMarkCap 0 isCap5 (marksAt l d)) - ENNReal.ofReal (excTab.thr : ℝ)) := by
        funext d
        rw [hsum_pExc d]
        have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_e_nt
        have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
        rw [h1b_eq]
        calc (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) / (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν)
            = (((2 ^ digestBits : ℕ) : ℝ≥0∞) * pExc d * ν - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν) := by
              rw [mul_comm (((2 ^ digestBits : ℕ) : ℝ≥0∞)) (pExc d), mul_assoc, hS_mul_ν, mul_one]
          _ = ((((2 ^ digestBits : ℕ) : ℝ≥0∞) * pExc d - ENNReal.ofReal (excTab.thr : ℝ)) * ν) /
                (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν) := by rw [ENNReal.sub_mul (fun _ _ => hν_nt)]
          _ = (((2 ^ digestBits : ℕ) : ℝ≥0∞) * pExc d - ENNReal.ofReal (excTab.thr : ℝ)) /
                ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) := ENNReal.mul_div_mul_right _ _ hν_pos hν_nt
          _ = _ := by rw [div_eq_mul_inv, mul_comm]
      rw [hfun, cellExpect_const_mul]
      calc _ ≤ (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)))⁻¹ * ENNReal.ofReal (hQ : ℝ) := mul_le_mul_right hch_le _
        _ = ENNReal.ofReal (a0Q : ℝ) := by
            rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hSb_pos]; congr 1
            simp only [a0Q, Rat.cast_div, Rat.cast_sub]
    have hjen : cellExpect (envMu envE) c fExc ≤
        budget 0 x * (1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ x) := by
      have hfExc_hinge : ∀ d, fExc d ≤ budget 0 x *
          (1 - (1 - (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
            (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ^ x) := fun d => by
        cases isCap5
        · exact excFn_le_budget_hinge hxS hbStar_lt1 hBpow d
        · exact excFnCap5_le_budget_hinge hxS hbStar_lt1 hBpow d
      calc cellExpect (envMu envE) c fExc
          ≤ cellExpect (envMu envE) c (fun d => budget 0 x *
              (1 - (1 - (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ^ x)) :=
            cellExpect_mono _ c hfExc_hinge
        _ = budget 0 x * cellExpect (envMu envE) c (fun d =>
              1 - (1 - (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ^ x) := cellExpect_const_mul _ c _ _
        _ ≤ budget 0 x * (1 - (1 - cellExpect (envMu envE) c (fun d =>
              (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν))) ^ x) := by
            have hle1 : ∀ d, (pExc d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν) ≤ 1 := fun d => by
              have hpos : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν ≠ 0 := (tsub_pos_of_lt hbStar_lt1).ne'
              have hnt : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
              rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hnt), one_mul]
              exact tsub_le_tsub_right (hpExc_le1 d) _
            exact mul_le_mul_right (cellExpect_jensen_one_sub_pow (envMu envE) c hle1 x) _
        _ ≤ budget 0 x * (1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ x) :=
            mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left hratio_le 1) x) 1) _
    -- Bound `1 - (1 - a0)^x ≤ (x / xLo) * min(lin, expB)` via `one_sub_pow_div_anti`!
    set linQ : ℚ := (xLo : ℚ) * a0Q
    set expBQ : ℚ := if (xLo : ℚ) * a0Q / (1 - a0Q) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 12 64 else 1
    have hpow_le : 1 - (1 - (a0Q : ℝ)) ^ x ≤ ((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ) := by
      have hxLo_pos : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
      have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hanti := one_sub_pow_div_anti ha0_nn ha0_lt1.le hxLo hleLo
      have h1 : 1 - (1 - (a0Q : ℝ)) ^ x ≤ ((x : ℝ) / (xLo : ℝ)) * (1 - (1 - (a0Q : ℝ)) ^ xLo) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hxLo_pos]
        have := (div_le_div_iff₀ hx_pos hxLo_pos).1 hanti; linarith
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hle_lin : 1 - (1 - (a0Q : ℝ)) ^ xLo ≤ (linQ : ℝ) := by
        have hber := one_sub_pow_le_mul (ENNReal.ofReal (a0Q : ℝ)) xLo
        have hL : 1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ xLo = ENNReal.ofReal (1 - (1 - (a0Q : ℝ)) ^ xLo) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha0_nn, ← ENNReal.ofReal_pow (by linarith),
            ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) xLo)]
        have hR : (xLo : ℝ≥0∞) * ENNReal.ofReal (a0Q : ℝ) = ENNReal.ofReal (linQ : ℝ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1
          simp only [linQ, Rat.cast_mul, Rat.cast_natCast]
        rw [hL, hR] at hber
        exact (ENNReal.ofReal_le_ofReal_iff (by simp only [linQ, Rat.cast_mul, Rat.cast_natCast]; positivity)).1 hber
      have hle_expB : 1 - (1 - (a0Q : ℝ)) ^ xLo ≤ (expBQ : ℝ) := by
        dsimp only [expBQ]
        split_ifs with hlt16
        · have harg_nn : (0 : ℚ) ≤ (xLo : ℚ) * a0Q / (1 - a0Q) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0_nnQ) (by linarith)
          have heUp : Real.exp (((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ))) ≤
              (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 12 64 : ℝ) := by
            have h := exp_le_expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 12 64 harg_nn (by norm_num; linarith)
            simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast] using h
          have hpow' : 1 / (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 12 64 : ℝ) ≤ (1 - (a0Q : ℝ)) ^ xLo := by
            calc 1 / (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 12 64 : ℝ)
                ≤ 1 / Real.exp (((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ))) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
              _ = Real.exp (-(((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ)))) := by rw [Real.exp_neg, one_div]
              _ = (Real.exp (-(a0Q : ℝ) / (1 - (a0Q : ℝ)))) ^ xLo := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ (1 - (a0Q : ℝ)) ^ xLo := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub ha0_nn ha0_lt1) xLo
          simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one]; linarith
        · simp only [Rat.cast_one]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - (a0Q : ℝ)) xLo]
      split_ifs with hle
      · exact hle_lin
      · exact hle_expB
    have hmin_nn : (0 : ℝ) ≤ ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ) := by
      have h1 : 0 ≤ 1 - (1 - (a0Q : ℝ)) ^ x := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
      have hpos : (0 : ℝ) < (x : ℝ) / (xLo : ℝ) := by
        have : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
        have : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
        positivity
      exact (mul_nonneg_iff_of_pos_left hpos).1 (h1.trans hpow_le)
    have hp_nn : (0 : ℝ) ≤ envE.cellP.getD i 0 := env_cellP_nonneg hpE hi
    have hjen2 : cellExpect (envMu envE) c fExc ≤
        ENNReal.ofReal (bLoUb : ℝ) * ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ)) := by
      refine hjen.trans (mul_le_mul' hbUb ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha0_nn, ← ENNReal.ofReal_pow (by linarith),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) x)]
      exact ENNReal.ofReal_le_ofReal hpow_le
    calc cellProb (envMu envE) c * cellExpect (envMu envE) c fExc
        ≤ ENNReal.ofReal (envE.cellP.getD i 0 : ℝ) *
            (ENNReal.ofReal (bLoUb : ℝ) * ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ))) :=
          mul_le_mul' (hpE.hcellP_ge i hi) hjen2
      _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
            ((envE.cellP.getD i 0 * (if linQ ≤ expBQ then linQ else expBQ) : ℚ) : ℝ)) := by
          rw [← ENNReal.ofReal_mul hbUb_nn, ← ENNReal.ofReal_mul hp_nn]
          congr 1; simp only [Rat.cast_mul]; ring
  -- Step 4: Rest bound
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK fExc k else 0) 0 ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (excRest : ℝ)) := by
    have h1 : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK fExc k else 0) 0 ≤
        ENNReal.ofReal ((bLoUb * envE.restProb : ℚ) : ℝ) := by
      have hB_le : ∀ d, fExc d ≤ budget 0 x := fun d => (hfExc_le_exc d).trans (by
        unfold excFn; have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hxS)
        calc (1 - (1 - price d) ^ x) - (1 - budget 0 x) ≤ 1 - (1 - budget 0 x) := tsub_le_tsub_right tsub_le_self _
          _ = budget 0 x := ENNReal.sub_sub_cancel ENNReal.one_ne_top hB1)
      refine (poisIID_rest_le_const (envMu envE) hB_le envE.cells hpE.hcells_sum hpE.hcells_disj).trans ?_
      refine (mul_le_mul' hbUb hpE.hrestProb).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hbUb_nn, Rat.cast_mul]
    have h2 : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK fExc k else 0) 0 ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((uLo * envE.restP : ℚ) : ℝ)) := by
      have hsum_nt : (∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c *
          cellExpect (envMu envE) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d)) ≠ ⊤ := by
        have hdecomp := poisIID_cell_decomp (envMu envE)
          (indexSymm_of_price_pair fun P _ => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * P) envE.cells hpE.hcells_sum hpE.hcells_disj
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_self_add.trans hdecomp.symm.le).trans hpE.hmeanPTot)
      have hlin : ∀ d, fExc d ≤ ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) := fun d => by
        calc fExc d ≤ excFn x d := hfExc_le_exc d
          _ ≤ (x : ℝ≥0∞) * price d := excFn_le_x_mul_price x d
          _ = ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) := by
              rw [mul_assoc, ← mul_assoc ν, mul_comm ν, hS_mul_ν, one_mul]
      refine (poisIID_rest_le_linear (envMu envE)
        (indexSymm_of_price_pair fun P _ => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * P) hlin envE.cells hpE.hcells_sum hpE.hcells_disj hsum_nt).trans ?_
      refine (mul_le_mul_right hpE.hrestP _).trans (le_of_eq ?_)
      have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
        rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
        congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hxLo_pos : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
      simp only [uLo, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      field_simp [hxLo_pos, hS_pos.ne']
    dsimp only [excRest]
    split_ifs with hle
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hx1 : (1 : ℝ) ≤ (x : ℝ) / (xLo : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < xLo))).2 (by exact_mod_cast hleLo)
      have hnn : (0 : ℝ) ≤ ((bLoUb * envE.restProb : ℚ) : ℝ) := by
        rw [Rat.cast_mul]; exact mul_nonneg hbUb_nn (by exact_mod_cast hpE.hrestProb_nn)
      exact le_mul_of_one_le_left hnn hx1
    · exact h2
  -- Step 5: Combine cells + rest + binTail!
  have hdecomp := poisIID_cell_decomp (envMu envE) hfExc_symm envE.cells hpE.hcells_sum hpE.hcells_disj
  have hterm_nn : ∀ i < envE.cells.length, (0 : ℝ) ≤ (let p := envE.cellP.getD i 0
      let h := (excTab.certs.getD i defChernoff).val
      let a0 := h / (S - excTab.thr)
      let lin := (xLo : ℚ) * a0
      let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
      ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ)) := fun i hi =>
    excCells_term_nonneg xLo (env_cellP_nonneg hpE hi)
      (div_nonneg (htab_ok i hi).1 (sub_nonneg.2 hbS.le)) ((div_lt_one (sub_pos.2 hbS)).2 (ha0lt i hi))
  have hexcCells_nn : (0 : ℝ) ≤ excCells := by
    simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => hterm_nn i (Finset.mem_range.1 hi)
  have hcells_sum_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c fExc ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup defUCell]
    calc _ ≤ ∑ i ∈ Finset.range envE.cells.length, ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
          (let p := envE.cellP.getD i 0
           let h := (excTab.certs.getD i defChernoff).val
           let a0 := h / (S - excTab.thr)
           let lin := (xLo : ℚ) * a0
           let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
           ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ))) :=
        Finset.sum_le_sum fun i hi => hcell_bound i (Finset.mem_range.1 hi)
      _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1; simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum, Finset.mul_sum]
        · intro i hi; exact mul_nonneg (mul_nonneg (by positivity) hbUb_nn) (hterm_nn i (Finset.mem_range.1 hi))
  have hrest_nn : (0 : ℝ) ≤ excRest := by
    dsimp only [excRest]; split_ifs
    · rw [Rat.cast_mul]; exact mul_nonneg hbUb_nn (by exact_mod_cast hpE.hrestProb_nn)
    · rw [Rat.cast_mul]; exact mul_nonneg (by unfold uLo S; positivity) (by exact_mod_cast hpE.hrestP_nn)
  have hpois_le : poisIID (envMu envE) (avgK fExc) 0 ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * excCells + excRest : ℚ) : ℝ)) := by
    rw [hdecomp]
    calc _ ≤ ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) +
          ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (excRest : ℝ)) := add_le_add hcells_sum_le hrest_le
      _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) hbUb_nn) hexcCells_nn) (mul_nonneg (by positivity) hrest_nn)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul]; ring
  have hbin_le : 1 * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (binE : ℝ)) := by
    rw [one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxlw_nn : (0 : ℚ) ≤ xlw := by
      have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
      exact Rat.cast_nonneg.1 (this.trans hxlw)
    have hexp := binExp_le hxlw hxlw_nn hxlw16
    have hx1 : (1 : ℝ) ≤ (x : ℝ) / (xLo : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < xLo))).2 (by exact_mod_cast hleLo)
    have hbin_nn : (0 : ℝ) ≤ binE := by
      simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
    have h1 : Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1) ≤ (binE : ℝ) := by
      simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_le_div_of_nonneg_right hexp (by positivity)
    exact h1.trans (le_mul_of_one_le_left hbin_nn hx1)
  calc startVal wbar fExc x
      ≤ poisIID (envMu envE) (avgK fExc) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
          1 * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) := hpois
    _ ≤ ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * excCells + excRest : ℚ) : ℝ)) /
          ENNReal.ofReal (1 - (envE.tail : ℝ)) +
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (binE : ℝ)) := by
        refine add_le_add (ENNReal.div_le_div_right hpois_le _ |>.trans (le_of_eq ?_)) hbin_le
        rw [ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
    _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (((bLoUb * excCells + excRest) / (1 - envE.tail) + binE : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_div_of_pos h1t_pos, ← ENNReal.ofReal_add]
        · congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; ring
        · exact div_nonneg (mul_nonneg (by positivity) (by
            rw [Rat.cast_add, Rat.cast_mul]; exact add_nonneg (mul_nonneg hbUb_nn hexcCells_nn) hrest_nn)) h1t_pos.le
        · refine mul_nonneg (by positivity) ?_
          have hxlw_nn : (0 : ℚ) ≤ xlw := by
            have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
            exact Rat.cast_nonneg.1 (this.trans hxlw)
          simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
          exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
    _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
        have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
          rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
          congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
        rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hxLo_ne : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
        simp only [excRat, uLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
        field_simp [hxLo_ne, hS_pos.ne']

/-- Indicator of `∃ l, 6 ≤ (marksAt l d).card` times `excFn x d`: monotone and bounded by `1`. -/
noncomputable def excFnGe6 [Params] (x : ℕ) (d : Multiset View) : ℝ≥0∞ :=
  if ∃ l : Idx, 6 ≤ (marksAt l d).card then excFn x d else 0

theorem excFn_le_cap5_add_ge6' [Params] (x : ℕ) (d : Multiset View) :
    excFn x d ≤ excFnCap5 x d + excFnGe6 x d := by
  by_cases hex : ∃ l : Idx, 6 ≤ (marksAt l d).card
  · unfold excFnGe6; rw [ite_eq_left hex]; exact le_add_self
  · push Not at hex
    have hle5 : ∀ l : Idx, (marksAt l d).card ≤ 5 := fun l => Nat.lt_succ_iff.1 (hex l)
    have heq : excFn x d = excFnCap5 x d := by unfold excFn excFnCap5; rw [priceCap5_eq_price_of_le5 d hle5]
    rw [heq]; exact le_self_add

theorem excFnGe6_mono [Params] (x : ℕ) : Monotone' (excFnGe6 x) := fun d₁ d₂ hle => by
  unfold excFnGe6
  split_ifs with h1 h2
  · exact excFn_mono x d₁ d₂ hle
  · obtain ⟨l, hl⟩ := h1
    have hcard : (marksAt l d₁).card ≤ (marksAt l d₂).card := by
      unfold marksAt; exact Multiset.card_le_card (Multiset.map_le_map (Multiset.filter_le_filter _ hle))
    exact absurd ⟨l, hl.trans hcard⟩ h2
  · exact bot_le
  · exact le_rfl

theorem excFnGe6_le_one [Params] (x : ℕ) (d : Multiset View) : excFnGe6 x d ≤ 1 := by
  unfold excFnGe6; split_ifs; exact excFn_le_one x d; exact bot_le

theorem excFnGe6_le_sum [Params] (x : ℕ) (d : Multiset View) :
    excFnGe6 x d ≤ ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0 := by
  unfold excFnGe6
  split_ifs with hex
  · obtain ⟨l, hl⟩ := hex
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ l))
    rw [ite_eq_left hl]
  · exact bot_le

/-- Soundness of `checkExactN6`: exact Multinomial bounds on `binW`, `meanRest`, and `price8Ge`. -/
theorem checkExactN6_sound [Params] (hHD : totalHeight ≤ digestBits) (kMax : ℕ) (n6 : ExactN6Cert)
    (hok : checkExactN6 digestBits totalHeight subtreeHeight forsTrees forsHeight signatureLimit kMax n6 = true) :
    let S := signatureLimit + kMax
    let pM := ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))
    let l0 : Idx := ⟨0, Nat.two_pow_pos _⟩
    let U0 : Finset Idx := Finset.univ.erase l0
    2 ≤ subtreeHeight ∧ 50 ≤ S ∧
    (0 : ℚ) ≤ n6.pBin6 ∧ binW pM S 6 ≤ ENNReal.ofReal (n6.pBin6 : ℝ) ∧
    (0 : ℚ) ≤ n6.pBin7 ∧ binW pM S 7 ≤ ENNReal.ofReal (n6.pBin7 : ℝ) ∧
    (0 : ℚ) ≤ n6.pBin8Ge ∧
      (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k) ≤ ENNReal.ofReal (n6.pBin8Ge : ℝ) ∧
    (0 : ℚ) ≤ n6.meanRest ∧
      ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
        fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0 ≤
        ENNReal.ofReal (n6.meanRest : ℝ) ∧
    (0 : ℚ) ≤ n6.price8Ge ∧
      ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
        (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
          binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - k) 0)) ≤
        ENNReal.ofReal (n6.price8Ge : ℝ) := by
  intro S pM l0 U0
  unfold checkExactN6 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb2, hS50⟩, hS32⟩, hp6_0⟩, hp6_le⟩, hp7_0⟩, hp7_le⟩, hr8_lt1⟩, hp8_0⟩, hp8_le⟩, hr44_lt1⟩, hmr_0⟩, hmr_le⟩, hr44M_lt1⟩, hp8g_0⟩, hp8g_le⟩
  have hM4 : 4 ≤ 2 ^ subtreeHeight := Nat.le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hb2)
  have hpow_nn : ∀ (M_n : ℕ) (e : ℕ), 2 ≤ M_n → e < 2 ^ 32 →
      (0 : ℝ) ≤ (powUpQ 128 (((M_n - 1 : ℕ) : ℚ) / (M_n : ℚ)) e : ℝ) := fun M_n e hM2 he32 =>
    (pow_nonneg (by positivity) e).trans
      (powUpQ_ge 128 (x := ((M_n - 1 : ℕ) : ℚ) / (M_n : ℚ)) (y := ((M_n - 1 : ℕ) : ℝ) / (M_n : ℝ))
        (e := e) (by positivity) (by push_cast; rfl) he32)
  have hbin_pow : ∀ (M_n : ℕ) (hM2 : 2 ≤ M_n) (R_n j : ℕ) (hjR : j ≤ R_n) (hR32 : R_n < 2 ^ 32),
      binW (ENNReal.ofReal (1 / (M_n : ℝ))) R_n j ≤
        ENNReal.ofReal (((chooseFast R_n j : ℚ) * (1 / (M_n : ℚ)) ^ j *
          powUpQ 128 (((M_n - 1 : ℕ) : ℚ) / (M_n : ℚ)) (R_n - j) : ℚ) : ℝ) := by
    intro M_n hM2 R_n j hjR hR32
    unfold binW
    have hM_pos : (0 : ℝ) < M_n := by exact_mod_cast (by omega : 0 < M_n)
    have hq_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / (M_n : ℝ)) = ENNReal.ofReal (((M_n - 1 : ℕ) : ℝ) / (M_n : ℝ)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ M_n), Nat.cast_one]; field_simp [hM_pos.ne']
    rw [hq_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [chooseFast_eq_choose]
    have hpow := powUpQ_ge 128 (x := ((M_n - 1 : ℕ) : ℚ) / (M_n : ℚ)) (y := ((M_n - 1 : ℕ) : ℝ) / (M_n : ℝ))
      (e := R_n - j) (by positivity) (by push_cast; rfl) (by omega)
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hp6_bd : binW pM S 6 ≤ ENNReal.ofReal (n6.pBin6 : ℝ) :=
    (hbin_pow (2 ^ subtreeHeight) (by omega) S 6 (by omega) hS32).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hp6_le))
  have hp7_bd : binW pM S 7 ≤ ENNReal.ofReal (n6.pBin7 : ℝ) :=
    (hbin_pow (2 ^ subtreeHeight) (by omega) S 7 (by omega) hS32).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hp7_le))
  have hpM_lt1 : pM < 1 := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ?_
    rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 ^ subtreeHeight)
  have hpM_toR : pM.toReal = 1 / ((2 ^ subtreeHeight : ℕ) : ℝ) := ENNReal.toReal_ofReal (by positivity)
  have h1pM_eq : pM.toReal / (1 - pM.toReal) = 1 / (((2 ^ subtreeHeight - 1 : ℕ) : ℝ)) := by
    rw [hpM_toR]
    have hMp : (0 : ℝ) < (2 ^ subtreeHeight : ℕ) := by positivity
    have hM1p : (0 : ℝ) < ((2 ^ subtreeHeight - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ subtreeHeight - 1)
    have hsub : ((2 ^ subtreeHeight - 1 : ℕ) : ℝ) = ((2 ^ subtreeHeight : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ subtreeHeight), Nat.cast_one]
    rw [hsub]; field_simp [hMp.ne', (show ((2 ^ subtreeHeight : ℕ) : ℝ) - 1 ≠ 0 by linarith)]
  set r8Q : ℚ := ((S - 8 : ℕ) : ℚ) / (9 * ((2 ^ subtreeHeight - 1 : ℕ) : ℚ))
  have hp8_bd : (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k) ≤ ENNReal.ofReal (n6.pBin8Ge : ℝ) := by
    have hr8_nn : (0 : ℝ) ≤ (r8Q : ℝ) := by unfold r8Q; positivity
    have hr8_lt1R : (r8Q : ℝ) < 1 := by exact_mod_cast hr8_lt1
    have hgeom := binW_tail_geom_le pM hpM_lt1 S 8 (by omega) hr8_nn hr8_lt1R fun k hk8 hkS => by
      rw [h1pM_eq]
      simp only [r8Q, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
      have hM1p : (0 : ℝ) < ((2 ^ subtreeHeight - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ subtreeHeight - 1)
      have hnum : ((S - k : ℕ) : ℝ) ≤ ((S - 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : S - k ≤ S - 8)
      have hden : (9 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ k + 1)
      rw [div_mul_div_comm, mul_one]
      exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hden hM1p.le)
    refine hgeom.trans ?_
    have h8_le := hbin_pow (2 ^ subtreeHeight) (by omega) S 8 (by omega) hS32
    refine (mul_le_mul_left h8_le _).trans ?_
    have hnn8 : (0 : ℝ) ≤ (((chooseFast S 8 : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ 8 *
        powUpQ 128 (((2 ^ subtreeHeight - 1 : ℕ) : ℚ) / ((2 ^ subtreeHeight : ℕ) : ℚ)) (S - 8) : ℚ) : ℝ) := by
      have hpow0 := hpow_nn (2 ^ subtreeHeight) (S - 8) (by omega) (by omega)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      exact mul_nonneg (by positivity) hpow0
    rw [← ENNReal.ofReal_mul hnn8]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrew8 : (((chooseFast S 8 : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ 8 *
        powUpQ 128 (((2 ^ subtreeHeight - 1 : ℕ) : ℚ) / ((2 ^ subtreeHeight : ℕ) : ℚ)) (S - 8) : ℚ) : ℝ) * (1 / (1 - (r8Q : ℝ))) =
        (((chooseFast S 8 : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ 8 *
        powUpQ 128 (((2 ^ subtreeHeight - 1 : ℕ) : ℚ) / ((2 ^ subtreeHeight : ℕ) : ℚ)) (S - 8) / (1 - r8Q) : ℚ) : ℝ) := by
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; ring
    rw [hrew8]; exact_mod_cast hp8_le
  -- Now prove `meanRest` bound via `fresh_price_eq_bin`!
  have hU0_card : U0.card = 2 ^ subtreeHeight - 1 := by
    simp only [U0, Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ, Fintype.card_fin]
  have hU0_ne : U0.Nonempty := Finset.card_pos.1 (by omega)
  have h2D_mul : ∀ j, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * avgN (fun Xs => κE * yM Xs) j 0 = avgN (varMark 0) j 0 := fun j => by
    rw [← avgN_const_mul]
    congr 1; funext Xs
    unfold varMark κE landing; simp only [↓reduceIte, Fintype.card_fin, ← mul_assoc]
    congr 1
    have h2H_pos : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have h2H_nt : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul : ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞)⁻¹ =
        ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
      congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
    rw [mul_assoc ((2 ^ digestBits : ℕ) : ℝ≥0∞), hmul,
      show ((2 ^ digestBits : ℕ) : ℝ≥0∞) = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * ((2 ^ totalHeight : ℕ) : ℝ≥0∞) by
        norm_cast; rw [← pow_add, Nat.sub_add_cancel hHD],
      mul_assoc, ENNReal.mul_inv_cancel h2H_pos h2H_nt, mul_one]
  have hbd_y : ∀ j, avgN (varMark 0) j 0 ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) := fun j => by
    calc avgN (varMark 0) j 0 ≤ avgN (fun _ => ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞)) j 0 :=
          avgN_mono (fun Xs => by unfold varMark; simp only [↓reduceIte]; exact mul_le_of_le_one_right' (yM_le_one Xs)) j 0
      _ = _ := avgN_const _ j 0
  have hmean_bd : ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0 ≤
      ENNReal.ofReal (n6.meanRest : ℝ) := by
    rw [fresh_price_eq_bin U0 hU0_ne (S - 6), hU0_card]
    set R := S - 6
    set M1 := 2 ^ subtreeHeight - 1
    set p0 : ℝ≥0∞ := ENNReal.ofReal (1 / (M1 : ℝ))
    have hM1_ge3 : 3 ≤ M1 := by omega
    have hrw : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ((M1 : ℝ≥0∞) * ∑ j ∈ Finset.range (R + 1), binW p0 R j * avgN (fun Xs => κE * yM Xs) j 0) =
        (M1 : ℝ≥0∞) * ∑ j ∈ Finset.range (R + 1), binW p0 R j * avgN (varMark 0) j 0 := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, h2D_mul j]
    rw [hrw]
    -- Split `j ∈ range (R + 1)` at `j < 44` vs `44 ≤ j`
    have hsplit44 : ∑ j ∈ Finset.range (R + 1), binW p0 R j * avgN (varMark 0) j 0 =
        (∑ j ∈ Finset.range 44, binW p0 R j * avgN (varMark 0) j 0) +
        (∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j * avgN (varMark 0) j 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (R + 1)) (· < 44)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_range, not_lt]
    rw [hsplit44]
    have hbin_le1 : ∀ j ≤ R, binW p0 R j ≤ ENNReal.ofReal (((chooseFast R j : ℚ) * (1 / (M1 : ℚ)) ^ j : ℚ) : ℝ) := fun j _ => by
      unfold binW
      have hq1 : (1 - p0) ^ (R - j) ≤ 1 := pow_le_one' tsub_le_self _
      refine (mul_le_of_le_one_right' hq1).trans (le_of_eq ?_)
      rw [chooseFast_eq_choose, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    -- Head `j < 44`
    set sumRestQ : ℚ := ((List.range 44).map fun j =>
      let w := (chooseFast R j : ℚ) * (1 / (M1 : ℚ)) ^ j * (if j < 8 then powUpQ 128 (((M1 - 1 : ℕ) : ℚ) / (M1 : ℚ)) (R - j) else 1)
      w * yM1Hi digestBits totalHeight forsTrees forsHeight j).sum
    have hhead : ∑ j ∈ Finset.range 44, binW p0 R j * avgN (varMark 0) j 0 ≤ ENNReal.ofReal (sumRestQ : ℝ) := by
      have hw_nn : ∀ j < 44, (0 : ℝ) ≤ (((chooseFast R j : ℚ) * (1 / (M1 : ℚ)) ^ j *
          (if j < 8 then powUpQ 128 (((M1 - 1 : ℕ) : ℚ) / (M1 : ℚ)) (R - j) else 1) : ℚ) : ℝ) := fun j _ => by
        simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
        refine mul_nonneg (by positivity) ?_
        split_ifs
        · exact hpow_nn M1 (R - j) (by omega) (by omega)
        · norm_num
      simp only [sumRestQ, list_sum_range_eq_finset, Rat.cast_sum]
      rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => by
        rw [Rat.cast_mul]
        exact mul_nonneg (hw_nn j (Finset.mem_range.1 hj)) (by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 j))]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj44 : j < 44 := Finset.mem_range.1 hj
      have hw_le : binW p0 R j ≤ ENNReal.ofReal (((chooseFast R j : ℚ) * (1 / (M1 : ℚ)) ^ j *
          (if j < 8 then powUpQ 128 (((M1 - 1 : ℕ) : ℚ) / (M1 : ℚ)) (R - j) else 1) : ℚ) : ℝ) := by
        split_ifs
        · exact hbin_pow M1 (by omega) R j (by omega) (by omega)
        · simpa using hbin_le1 j (by omega)
      refine (mul_le_mul' hw_le (avgN_varMark_le 0 j (by omega))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (hw_nn j hj44), ← Rat.cast_mul]; congr 2
    -- Tail `44 ≤ j`
    set r44Q : ℚ := ((R - 44 : ℕ) : ℚ) / (45 * ((2 ^ subtreeHeight - 2 : ℕ) : ℚ))
    set tailRestQ : ℚ := (chooseFast R 44 : ℚ) * (1 / (M1 : ℚ)) ^ 44 / (1 - r44Q) * (2 : ℚ) ^ (digestBits - totalHeight)
    have htail : ∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j * avgN (varMark 0) j 0 ≤
        ENNReal.ofReal (tailRestQ : ℝ) := by
      have hp0_lt1 : p0 < 1 := by
        rw [← ENNReal.ofReal_one]
        refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ?_
        rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < M1)
      have hp0_toR : p0.toReal = 1 / (M1 : ℝ) := ENNReal.toReal_ofReal (by positivity)
      have h1p0_eq : p0.toReal / (1 - p0.toReal) = 1 / ((2 ^ subtreeHeight - 2 : ℕ) : ℝ) := by
        rw [hp0_toR]
        have hM1p : (0 : ℝ) < M1 := by exact_mod_cast (by omega : 0 < M1)
        have hM2p : (0 : ℝ) < ((2 ^ subtreeHeight - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ subtreeHeight - 2)
        have hsub : ((2 ^ subtreeHeight - 2 : ℕ) : ℝ) = (M1 : ℝ) - 1 := by
          have : 2 ^ subtreeHeight - 2 = M1 - 1 := by omega
          rw [this, Nat.cast_sub (by omega : 1 ≤ M1), Nat.cast_one]
        rw [hsub]; field_simp [hM1p.ne', (show (M1 : ℝ) - 1 ≠ 0 by linarith)]
      have hr44_nn : (0 : ℝ) ≤ (r44Q : ℝ) := by unfold r44Q; positivity
      have hr44_lt1R : (r44Q : ℝ) < 1 := by exact_mod_cast hr44_lt1
      have hgeom44 := binW_tail_geom_le p0 hp0_lt1 R 44 (by omega) hr44_nn hr44_lt1R fun k hk44 hkR => by
        rw [h1p0_eq]
        simp only [r44Q, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        have hM2p : (0 : ℝ) < ((2 ^ subtreeHeight - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ subtreeHeight - 2)
        have hnum : ((R - k : ℕ) : ℝ) ≤ ((R - 44 : ℕ) : ℝ) := by exact_mod_cast (by omega : R - k ≤ R - 44)
        have hden : (45 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 45 ≤ k + 1)
        rw [div_mul_div_comm, mul_one]
        exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hden hM2p.le)
      calc ∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j * avgN (varMark 0) j 0
          ≤ ∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_right (hbd_y j) _
        _ = (∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            (Finset.sum_mul ..).symm
        _ ≤ (binW p0 R 44 * ENNReal.ofReal (1 / (1 - (r44Q : ℝ)))) * ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) := by
            rw [← two_pow_eq_ofReal]; exact mul_le_mul_left hgeom44 _
        _ ≤ (ENNReal.ofReal (((chooseFast R 44 : ℚ) * (1 / (M1 : ℚ)) ^ 44 : ℚ) : ℝ) * ENNReal.ofReal (1 / (1 - (r44Q : ℝ)))) *
              ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul_left (mul_le_mul_left (hbin_le1 44 (by omega)) _) _
        _ = ENNReal.ofReal (tailRestQ : ℝ) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
              have : 0 < 1 - (r44Q : ℝ) := by linarith
              positivity)]
            congr 1; simp only [tailRestQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
              Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hsum_nn : (0 : ℝ) ≤ (sumRestQ : ℝ) := by
      simp only [sumRestQ, list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun j hj => ?_
      have hj44 : j < 44 := Finset.mem_range.1 hj
      rw [Rat.cast_mul]; refine mul_nonneg ?_ (by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 j)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact hpow_nn M1 (R - j) (by omega) (by omega)
      · norm_num
    have htail_nn : (0 : ℝ) ≤ (tailRestQ : ℝ) := by
      have hr44_lt1R : (r44Q : ℝ) < 1 := by exact_mod_cast hr44_lt1
      have : (0 : ℝ) < 1 - (r44Q : ℝ) := by linarith
      simp only [tailRestQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]
      positivity
    calc (M1 : ℝ≥0∞) * (∑ j ∈ Finset.range 44, binW p0 R j * avgN (varMark 0) j 0 +
            ∑ j ∈ (Finset.range (R + 1)).filter (44 ≤ ·), binW p0 R j * avgN (varMark 0) j 0)
        ≤ ENNReal.ofReal (M1 : ℝ) * (ENNReal.ofReal (sumRestQ : ℝ) + ENNReal.ofReal (tailRestQ : ℝ)) := by
          rw [ENNReal.ofReal_natCast]; exact mul_le_mul_right (add_le_add hhead htail) _
      _ = ENNReal.ofReal (((M1 : ℚ) * (sumRestQ + tailRestQ) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add hsum_nn htail_nn, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast]
      _ ≤ ENNReal.ofReal (n6.meanRest : ℝ) := ENNReal.ofReal_le_ofReal (by
          have hcast : ((M1 : ℚ) * (sumRestQ + tailRestQ) : ℚ) ≤ n6.meanRest := hmr_le
          exact_mod_cast hcast)
  -- Now prove `price8Ge` bound!
  have hprice8_bd : ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
        binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
          fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - k) 0)) ≤
      ENNReal.ofReal (n6.price8Ge : ℝ) := by
    have hmono_r : Monotone' (fun d => ∑ l ∈ U0, κE * yM (marksAt l d)) := fun d₁ d₂ hle =>
      Finset.sum_le_sum fun l _ => mul_le_mul_right (yM_mono (by unfold marksAt; exact Multiset.map_le_map (Multiset.filter_le_filter _ hle))) _
    have hbinM_le1 : ∀ j ≤ S, binW pM S j ≤ ENNReal.ofReal (((chooseFast S j : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ j : ℚ) : ℝ) := fun j _ => by
      unfold binW
      have hq1 : (1 - pM) ^ (S - j) ≤ 1 := pow_le_one' tsub_le_self _
      refine (mul_le_of_le_one_right' hq1).trans (le_of_eq ?_)
      rw [chooseFast_eq_choose, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hrange' : ∀ (a n : ℕ) (g : ℕ → ℚ), ((List.range' a n).map g).sum = ∑ j ∈ Finset.Ico a (a + n), g j := by
      intro a n g; induction n generalizing a with
      | zero => simp
      | succ n ih =>
          rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1),
            show a + (n + 1) = (a + 1) + n by omega,
            Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a + 1 + n)]
    set sum8MQ : ℚ := ((List.range' 8 36).map fun j =>
      (chooseFast S j : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ j * yM1Hi digestBits totalHeight forsTrees forsHeight j).sum
    set r44MQ : ℚ := ((S - 44 : ℕ) : ℚ) / (45 * ((2 ^ subtreeHeight - 1 : ℕ) : ℚ))
    set tail44MQ : ℚ := (chooseFast S 44 : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ 44 / (1 - r44MQ) * (2 : ℚ) ^ (digestBits - totalHeight)
    have hsplit8 : ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k * avgN (varMark 0) k 0 =
        (∑ k ∈ Finset.Ico 8 44, binW pM S k * avgN (varMark 0) k 0) +
        (∑ k ∈ (Finset.range (S + 1)).filter (44 ≤ ·), binW pM S k * avgN (varMark 0) k 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (S + 1)).filter (8 ≤ ·)) (· < 44)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_filter, Finset.mem_range, not_lt]; omega
    have hhead8 : ∑ k ∈ Finset.Ico 8 44, binW pM S k * avgN (varMark 0) k 0 ≤ ENNReal.ofReal (sum8MQ : ℝ) := by
      rw [show sum8MQ = ∑ j ∈ Finset.Ico 8 44, (chooseFast S j : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ j *
          yM1Hi digestBits totalHeight forsTrees forsHeight j from hrange' 8 36 _]
      rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => by
        rw [Rat.cast_mul]; exact mul_nonneg (by positivity) (by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 j))]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj44 : j < 44 := (Finset.mem_Ico.1 hj).2
      refine (mul_le_mul' (hbinM_le1 j (by omega)) (avgN_varMark_le 0 j (by omega))).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), ← Rat.cast_mul]; congr 2
    have htail44 : ∑ k ∈ (Finset.range (S + 1)).filter (44 ≤ ·), binW pM S k * avgN (varMark 0) k 0 ≤
        ENNReal.ofReal (tail44MQ : ℝ) := by
      have hr44M_nn : (0 : ℝ) ≤ (r44MQ : ℝ) := by unfold r44MQ; positivity
      have hr44M_lt1R : (r44MQ : ℝ) < 1 := by exact_mod_cast hr44M_lt1
      have hgeom44M := binW_tail_geom_le pM hpM_lt1 S 44 (by omega) hr44M_nn hr44M_lt1R fun k hk44 hkS => by
        rw [h1pM_eq]
        simp only [r44MQ, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
        have hM1p : (0 : ℝ) < ((2 ^ subtreeHeight - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ subtreeHeight - 1)
        have hnum : ((S - k : ℕ) : ℝ) ≤ ((S - 44 : ℕ) : ℝ) := by exact_mod_cast (by omega : S - k ≤ S - 44)
        have hden : (45 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 45 ≤ k + 1)
        rw [div_mul_div_comm, mul_one]
        exact div_le_div₀ (by positivity) hnum (by positivity) (mul_le_mul_of_nonneg_right hden hM1p.le)
      calc ∑ k ∈ (Finset.range (S + 1)).filter (44 ≤ ·), binW pM S k * avgN (varMark 0) k 0
          ≤ ∑ k ∈ (Finset.range (S + 1)).filter (44 ≤ ·), binW pM S k * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_right (hbd_y k) _
        _ = (∑ k ∈ (Finset.range (S + 1)).filter (44 ≤ ·), binW pM S k) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            (Finset.sum_mul ..).symm
        _ ≤ (binW pM S 44 * ENNReal.ofReal (1 / (1 - (r44MQ : ℝ)))) * ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) := by
            rw [← two_pow_eq_ofReal]; exact mul_le_mul_left hgeom44M _
        _ ≤ (ENNReal.ofReal (((chooseFast S 44 : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ 44 : ℚ) : ℝ) *
              ENNReal.ofReal (1 / (1 - (r44MQ : ℝ)))) * ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul_left (mul_le_mul_left (hbinM_le1 44 (by omega)) _) _
        _ = ENNReal.ofReal (tail44MQ : ℝ) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
              have : 0 < 1 - (r44MQ : ℝ) := by linarith
              positivity)]
            congr 1; simp only [tail44MQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
              Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]; ring
    have hsum8M_nn : (0 : ℝ) ≤ (sum8MQ : ℝ) := by
      rw [show sum8MQ = ∑ j ∈ Finset.Ico 8 44, (chooseFast S j : ℚ) * (1 / ((2 ^ subtreeHeight : ℕ) : ℚ)) ^ j *
          yM1Hi digestBits totalHeight forsTrees forsHeight j from hrange' 8 36 _]
      rw [Rat.cast_sum]
      exact Finset.sum_nonneg fun j _ => by
        rw [Rat.cast_mul]; exact mul_nonneg (by positivity) (by exact_mod_cast varM1Hi_nonneg _ _ _ _ 0 j)
    have htail44M_nn : (0 : ℝ) ≤ (tail44MQ : ℝ) := by
      have hr44M_lt1R : (r44MQ : ℝ) < 1 := by exact_mod_cast hr44M_lt1
      have : (0 : ℝ) < 1 - (r44MQ : ℝ) := by linarith
      simp only [tail44MQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat]
      positivity
    have hinner_sum : ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
        (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
          binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
            fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - k) 0)) ≤
        ENNReal.ofReal ((sum8MQ + tail44MQ + n6.pBin8Ge * n6.meanRest : ℚ) : ℝ) := by
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
            (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
              binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
                fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - k) 0))
          ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
            (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
              binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
                fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0)) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun k hk => ?_) _
            have hk8 : 8 ≤ k := (Finset.mem_filter.1 hk).2
            exact mul_le_mul_right (add_le_add le_rfl (fresh_mono_n U0 hU0_ne (avgMs_mono hmono_r) (by omega : S - k ≤ S - 6) 0)) _
        _ = (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k * avgN (varMark 0) k 0) +
            (∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·), binW pM S k) *
              (((2 ^ digestBits : ℕ) : ℝ≥0∞) * fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
                    fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0))
                = binW pM S k * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * avgN (fun Xs => κE * yM Xs) k 0) +
                  binW pM S k * (((2 ^ digestBits : ℕ) : ℝ≥0∞) *
                    fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - 6) 0) := by ring
              _ = _ := by rw [h2D_mul k]
        _ ≤ (ENNReal.ofReal (sum8MQ : ℝ) + ENNReal.ofReal (tail44MQ : ℝ)) +
            ENNReal.ofReal (n6.pBin8Ge : ℝ) * ENNReal.ofReal (n6.meanRest : ℝ) := by
            rw [hsplit8]; exact add_le_add (add_le_add hhead8 htail44) (mul_le_mul' hp8_bd hmean_bd)
        _ = ENNReal.ofReal ((sum8MQ + tail44MQ + n6.pBin8Ge * n6.meanRest : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_add hsum8M_nn htail44M_nn,
              ← ENNReal.ofReal_mul (by exact_mod_cast hp8_0),
              ← ENNReal.ofReal_add (add_nonneg hsum8M_nn htail44M_nn) (mul_nonneg (by exact_mod_cast hp8_0) (by exact_mod_cast hmr_0))]
            congr 1; simp only [Rat.cast_add, Rat.cast_mul]
    rw [mul_assoc]
    calc ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) *
          (((2 ^ digestBits : ℕ) : ℝ≥0∞) *
            ∑ k ∈ (Finset.range (S + 1)).filter (8 ≤ ·),
              binW pM S k * (avgN (fun Xs => κE * yM Xs) k 0 +
                fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (S - k) 0))
        ≤ ENNReal.ofReal (((2 ^ subtreeHeight : ℕ) : ℚ) : ℝ) *
          ENNReal.ofReal ((sum8MQ + tail44MQ + n6.pBin8Ge * n6.meanRest : ℚ) : ℝ) := by
          rw [Rat.cast_natCast, ENNReal.ofReal_natCast]; exact mul_le_mul_right hinner_sum _
      _ = ENNReal.ofReal ((((2 ^ subtreeHeight : ℕ) : ℚ) * (sum8MQ + tail44MQ + n6.pBin8Ge * n6.meanRest) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; simp only [Rat.cast_mul]
      _ ≤ ENNReal.ofReal (n6.price8Ge : ℝ) := ENNReal.ofReal_le_ofReal (by
          have hcast : (((2 ^ subtreeHeight : ℕ) : ℚ) * (sum8MQ + tail44MQ + n6.pBin8Ge * n6.meanRest) : ℚ) ≤ n6.price8Ge := hp8g_le
          exact_mod_cast hcast)
  exact ⟨hb2, hS50, hp6_0, hp6_bd, hp7_0, hp7_bd, hp8_0, hp8_bd, hmr_0, hmean_bd, hp8g_0, hprice8_bd⟩

theorem lawStates_mem_le {T : ℕ} {p : ℕ × ℕ} (hp : p ∈ lawStates T) : p.2 ≤ p.1 ∧ p.1 < T := by
  unfold lawStates at hp
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
  rcases hp with ⟨w, hw, v, hv, rfl⟩
  omega

theorem classLawExc_nonneg (D H k a n xLo : ℕ) (hk4 : 4 ≤ k)
    {bStar meanRest : ℚ} (hb0 : 0 ≤ bStar) (hbS : bStar < (2 : ℚ) ^ D) (hmr0 : 0 ≤ meanRest)
    (hlt : (lawY k n 0 0 : ℚ) * ((2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k) + meanRest < (2 : ℚ) ^ D - bStar) :
    (0 : ℝ) ≤ (classLawExc D H k a n xLo bStar meanRest : ℝ) := by
  unfold classLawExc
  dsimp only
  set S : ℚ := (2 : ℚ) ^ D
  set sc : ℚ := (2 : ℚ) ^ (D - H) / (2 ^ a : ℚ) ^ k
  have hsc_nn : (0 : ℚ) ≤ sc := by unfold sc; positivity
  have hf_nn : ∀ w v : ℕ, v ≤ w → w ≤ 4 →
      (0 : ℝ) ≤ (let y := (lawY k n w v : ℚ) * sc
        let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
        let a0 := h / (S - bStar)
        let lin := (xLo : ℚ) * a0
        let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
        if lin ≤ expB then lin else expB : ℚ) := fun w v hvw hw4 => by
    set y : ℚ := (lawY k n w v : ℚ) * sc
    set h : ℚ := (if y ≤ bStar then 0 else y - bStar) + meanRest
    set a0 : ℚ := h / (S - bStar)
    have hh_nn : (0 : ℚ) ≤ h := add_nonneg (by split_ifs <;> linarith) hmr0
    have hy_le : y ≤ (lawY k n 0 0 : ℚ) * sc :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast lawY_le_zero k n w v (by omega) hvw) hsc_nn
    have hh_lt : h < S - bStar := by
      have h1 : (if y ≤ bStar then (0 : ℚ) else y - bStar) ≤ y := by
        have hy0 : (0 : ℚ) ≤ y := mul_nonneg (Nat.cast_nonneg _) hsc_nn
        split_ifs <;> linarith
      linarith
    have ha0_nn : (0 : ℚ) ≤ a0 := div_nonneg hh_nn (sub_nonneg.2 hbS.le)
    have ha0_lt1 : a0 < 1 := (div_lt_one (sub_pos.2 hbS)).2 hh_lt
    have h1 := excCells_term_nonneg (p := 1) xLo (by norm_num) ha0_nn ha0_lt1
    simpa only [one_mul] using h1
  have hs1_nn : (0 : ℝ) ≤ (((lawStates 4).map fun p =>
      (lawWt k a n p.1 p.2 : ℚ) *
        (let y := (lawY k n p.1 p.2 : ℚ) * sc
         let h := (if y ≤ bStar then 0 else y - bStar) + meanRest
         let a0 := h / (S - bStar)
         let lin := (xLo : ℚ) * a0
         let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
         if lin ≤ expB then lin else expB)).sum : ℚ) := by
    rw [Rat.cast_list_sum]
    refine List.sum_nonneg fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨q, hq, rfl⟩
    rcases List.mem_map.1 hq with ⟨p, hp, rfl⟩
    have ⟨hvw, hw4⟩ := lawStates_mem_le hp
    rw [Rat.cast_mul]
    exact mul_nonneg (by positivity) (hf_nn p.1 p.2 hvw (by omega))
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  exact div_nonneg (add_nonneg hs1_nn (mul_nonneg (Nat.cast_nonneg _) (hf_nn 4 0 (by omega) le_rfl))) (by positivity)

/-- Soundness of the `excN6` term when `exactN6 = some n6`: bounds `startVal wbar (excFnGe6 x) x`. -/
theorem excN6_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (kMax : ℕ) {n6 : ExactN6Cert}
    (hn6 : checkExactN6 digestBits totalHeight subtreeHeight forsTrees forsHeight signatureLimit kMax n6 = true)
    {xLo xHi x : ℕ} (hxLo : 1 ≤ xLo) (hleLo : xLo ≤ x) (hleHi : x ≤ xHi) (h2x : 2 * xHi < 2 ^ digestBits)
    {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1)
    {xlw : ℚ} (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw < 4096)
    {bStar : ℚ} (hb0 : 0 ≤ bStar) (hbS : bStar < (2 : ℚ) ^ digestBits)
    (hc0 : 0 ≤ bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)
    (harg : ((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1) < 16)
    (hchk : bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1 ≤ 1 ∨
      (1 - (xLo : ℚ) / (2 : ℚ) ^ digestBits) *
      expUp (((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)) 14 64 ≤ 1)
    (hh6_lt : (lawY forsTrees 6 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) + n6.meanRest < (2 : ℚ) ^ digestBits - bStar)
    (hh7_lt : (lawY forsTrees 7 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) + n6.meanRest < (2 : ℚ) ^ digestBits - bStar) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (xLo : ℚ) / S
    let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
    let binE : ℚ := expUp (((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits xHi : ℚ) ^ (kMax + 1)
    startVal wbar (excFnGe6 x) x ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excN6Val digestBits totalHeight subtreeHeight forsTrees forsHeight xLo bStar bLoUb uLo binE (some n6) : ℝ) := by
  intro S uLo bLoUb binE
  unfold excN6Val
  dsimp only
  set f6 : ℚ := classLawExc digestBits totalHeight forsTrees forsHeight 6 xLo bStar n6.meanRest
  set f7 : ℚ := classLawExc digestBits totalHeight forsTrees forsHeight 7 xLo bStar n6.meanRest
  set t8 : ℚ :=
    if bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
      bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge
    else uLo * n6.price8Ge
  set excN6 : ℚ := (bLoUb * (2 ^ subtreeHeight : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 + binE) / (2 * uLo)
  have ⟨hb2, hS50, hp6_0, hp6_bd, hp7_0, hp7_bd, hp8_0, hp8_bd, hmr_0, hmean_bd, hp8g_0, hprice8_bd⟩ :=
    checkExactN6_sound hHD kMax n6 hn6
  have hxS : (x : ℝ) < spaceReal := by unfold spaceReal; exact_mod_cast (by omega : x < 2 ^ digestBits)
  have hxLoS : (xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hleLo) hxS
  have hS_pos : (0 : ℝ) < S := by unfold S; positivity
  have hsp_eq : spaceReal = (S : ℝ) := by unfold spaceReal S; push_cast; rfl
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_e_pos hS_e_nt]
  have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
    rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
    congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
  have hBpow := budget_zero_le_pow_bStar hxLo hleLo hxS hb0 hbS hc0 harg hchk
  have hbStar_lt1 : ENNReal.ofReal (bStar : ℝ) * ν < 1 := by
    rw [hνR, ← ENNReal.ofReal_mul (by exact_mod_cast hb0), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by
      rw [mul_one_div, div_lt_one hS_pos]; unfold S; exact_mod_cast hbS)
  have h1b_eq : 1 - ENNReal.ofReal (bStar : ℝ) * ν = ENNReal.ofReal ((S : ℝ) - (bStar : ℝ)) * ν := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (S : ℝ) * ν := by
      have : ENNReal.ofReal (S : ℝ) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
        unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      rw [this, hS_mul_ν]
    have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
    rw [h1, ← ENNReal.sub_mul (fun _ _ => hν_nt), ← ENNReal.ofReal_sub (S : ℝ) (by exact_mod_cast hb0)]
  have hSb_pos : (0 : ℝ) < (S : ℝ) - (bStar : ℝ) := by
    have : (bStar : ℝ) < S := by unfold S; exact_mod_cast hbS
    linarith
  -- Step 1: `startVal_le_fresh_add_binTail_tilt (binTilt digestBits xHi) (binTilt_ge1 digestBits xHi)` + `fresh_ge6_excFn_le_exact`
  have hstep1 : startVal wbar (excFnGe6 x) x ≤
      fresh Finset.univ (avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0)) (signatureLimit + kMax) 0 +
        1 * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (kMax + 1)) :=
    (startVal_le_fresh_add_binTail_tilt (binTilt digestBits xHi) (binTilt_ge1 digestBits xHi) wbar hwbar x kMax (excFnGe6_mono x) (excFnGe6_le_one x)).trans
      (add_le_add (fresh_mono_fn Finset.univ (fun e => avgMs_mono_fn (excFnGe6_le_sum x) e) _ 0) le_rfl)
  set l0 : Idx := ⟨0, Nat.two_pow_pos _⟩
  set U0 : Finset Idx := Finset.univ.erase l0
  have hU0_ne : U0.Nonempty := Finset.card_pos.1 (by
    simp only [U0, Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ, Fintype.card_fin]
    have : 4 ≤ 2 ^ subtreeHeight := Nat.le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hb2)
    omega)
  have hrest_scale : fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - 6) 0 ≤
      ENNReal.ofReal (n6.meanRest : ℝ) * ν := by
    calc fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - 6) 0
        = (((2 ^ digestBits : ℕ) : ℝ≥0∞) * fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - 6) 0) * ν := by
          rw [mul_comm (((2 ^ digestBits : ℕ) : ℝ≥0∞)), mul_assoc, hS_mul_ν, mul_one]
      _ ≤ ENNReal.ofReal (n6.meanRest : ℝ) * ν := mul_le_mul_left hmean_bd _
  have hrest7_scale : fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - 7) 0 ≤
      ENNReal.ofReal (n6.meanRest : ℝ) * ν := by
    have hmono_r : Monotone' (fun d => ∑ l ∈ U0, κE * yM (marksAt l d)) := fun d₁ d₂ hle =>
      Finset.sum_le_sum fun l _ => mul_le_mul_right (yM_mono (by unfold marksAt; exact Multiset.map_le_map (Multiset.filter_le_filter _ hle))) _
    exact (fresh_mono_n U0 hU0_ne (avgMs_mono hmono_r) (by omega : signatureLimit + kMax - 7 ≤ signatureLimit + kMax - 6) 0).trans hrest_scale
  have hge6 := fresh_ge6_excFn_le_exact (by omega) hxS hbStar_lt1 hBpow (signatureLimit + kMax) (by omega)
    hrest_scale hrest7_scale
  -- Helper: `1 - (1 - aQ)^x ≤ (x / xLo) * f(aQ)`
  have hpow_bd : ∀ (aQ : ℚ), 0 ≤ aQ → aQ < 1 →
      1 - (1 - (aQ : ℝ)) ^ x ≤
        ((x : ℝ) / (xLo : ℝ)) *
          ((let lin := (xLo : ℚ) * aQ
            let expB := if (xLo : ℚ) * aQ / (1 - aQ) < 16 then 1 - 1 / expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 else 1
            if lin ≤ expB then lin else expB : ℚ) : ℝ) := by
    intro aQ ha0 ha1
    have ha0R : (0 : ℝ) ≤ aQ := by exact_mod_cast ha0
    have ha1R : (aQ : ℝ) < 1 := by exact_mod_cast ha1
    have hxLo_pos : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hanti := one_sub_pow_div_anti ha0R ha1R.le hxLo hleLo
    have h1 : 1 - (1 - (aQ : ℝ)) ^ x ≤ ((x : ℝ) / (xLo : ℝ)) * (1 - (1 - (aQ : ℝ)) ^ xLo) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hxLo_pos]
      have := (div_le_div_iff₀ hx_pos hxLo_pos).1 hanti; linarith
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hber_le : 1 - (1 - (aQ : ℝ)) ^ xLo ≤ (((xLo : ℚ) * aQ : ℚ) : ℝ) := by
      have hber := one_sub_pow_le_mul (ENNReal.ofReal (aQ : ℝ)) xLo
      have hL : 1 - (1 - ENNReal.ofReal (aQ : ℝ)) ^ xLo = ENNReal.ofReal (1 - (1 - (aQ : ℝ)) ^ xLo) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha0R, ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) xLo)]
      have hR : (xLo : ℝ≥0∞) * ENNReal.ofReal (aQ : ℝ) = ENNReal.ofReal (((xLo : ℚ) * aQ : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1
        simp only [Rat.cast_mul, Rat.cast_natCast]
      rw [hL, hR] at hber
      exact (ENNReal.ofReal_le_ofReal_iff (by simp only [Rat.cast_mul, Rat.cast_natCast]; positivity)).1 hber
    have hexp_le : (xLo : ℚ) * aQ / (1 - aQ) < 16 →
        1 - (1 - (aQ : ℝ)) ^ xLo ≤ ((1 - 1 / expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 : ℚ) : ℝ) := fun hlt16 => by
      have harg_nn : (0 : ℚ) ≤ (xLo : ℚ) * aQ / (1 - aQ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0) (by linarith)
      have heUp : Real.exp (((xLo : ℝ) * (aQ : ℝ)) / (1 - (aQ : ℝ))) ≤
          (expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 : ℝ) := by
        have h := exp_le_expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 harg_nn (by linarith)
        simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast] using h
      have hpow' : 1 / (expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 : ℝ) ≤ (1 - (aQ : ℝ)) ^ xLo := by
        calc 1 / (expUp ((xLo : ℚ) * aQ / (1 - aQ)) 12 64 : ℝ)
            ≤ 1 / Real.exp (((xLo : ℝ) * (aQ : ℝ)) / (1 - (aQ : ℝ))) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
          _ = Real.exp (-(((xLo : ℝ) * (aQ : ℝ)) / (1 - (aQ : ℝ)))) := by rw [Real.exp_neg, one_div]
          _ = (Real.exp (-(aQ : ℝ) / (1 - (aQ : ℝ)))) ^ xLo := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - (aQ : ℝ)) ^ xLo := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub ha0R ha1R) xLo
      simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one]; linarith
    have hone_le : 1 - (1 - (aQ : ℝ)) ^ xLo ≤ ((1 : ℚ) : ℝ) := by
      simp only [Rat.cast_one]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - (aQ : ℝ)) xLo]
    dsimp only
    by_cases h16 : (xLo : ℚ) * aQ / (1 - aQ) < 16
    · simp only [h16, ↓reduceIte]
      split_ifs
      · exact hber_le
      · exact hexp_le h16
    · simp only [h16, ↓reduceIte]
      split_ifs
      · exact hber_le
      · exact hone_le
  -- Bound `avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - bStar * ν) + meanRest * ν) / (1 - bStar * ν)))^x) n 0` via `avgN_classLaw`!
  have h2D_κy : ∀ Xs, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (κE * yM Xs) = varMark 0 Xs := fun Xs => by
    unfold varMark κE landing; simp only [↓reduceIte, Fintype.card_fin, ← mul_assoc]
    congr 1
    have h2H_pos : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have h2H_nt : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul : ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞)⁻¹ =
        ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
      congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
    rw [mul_assoc ((2 ^ digestBits : ℕ) : ℝ≥0∞), hmul,
      show ((2 ^ digestBits : ℕ) : ℝ≥0∞) = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * ((2 ^ totalHeight : ℕ) : ℝ≥0∞) by
        norm_cast; rw [← pow_add, Nat.sub_add_cancel hHD],
      mul_assoc, ENNReal.mul_inv_cancel h2H_pos h2H_nt, mul_one]
  have hclass_bd : ∀ (n : ℕ), 2 ≤ n →
      (lawY forsTrees n 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) + n6.meanRest < S - bStar →
      avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
          (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) n 0 ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (classLawExc digestBits totalHeight forsTrees forsHeight n xLo bStar n6.meanRest : ℝ)) := by
    intro n hn2 hn_lt
    set F : ℝ → ℝ := fun u =>
      1 - (1 - min 1 ((max 0 ((2 : ℝ) ^ digestBits * u - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)))) ^ x
    have hF0 : ∀ u, 0 ≤ F u := fun u => by
      dsimp only [F]
      have harg_nn : 0 ≤ (max 0 ((2 : ℝ) ^ digestBits * u - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)) :=
        div_nonneg (add_nonneg (le_max_left _ _) (by exact_mod_cast hmr_0)) hSb_pos.le
      have hm0 : 0 ≤ min 1 ((max 0 ((2 : ℝ) ^ digestBits * u - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ))) :=
        le_min zero_le_one harg_nn
      have hm1 : min 1 ((max 0 ((2 : ℝ) ^ digestBits * u - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ))) ≤ 1 :=
        min_le_left _ _
      have hp1 : (1 - min 1 ((max 0 ((2 : ℝ) ^ digestBits * u - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)))) ^ x ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      linarith
    have hFm : Monotone F := fun u₁ u₂ hle => by
      dsimp only [F]
      have harg_le : (max 0 ((2 : ℝ) ^ digestBits * u₁ - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)) ≤
          (max 0 ((2 : ℝ) ^ digestBits * u₂ - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)) :=
        div_le_div_of_nonneg_right (add_le_add (max_le_max_left 0
          (sub_le_sub_right (mul_le_mul_of_nonneg_left hle (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) digestBits)) _)) le_rfl) hSb_pos.le
      have hmin_le := min_le_min_left (1 : ℝ) harg_le
      have h1sub_nn : 0 ≤ 1 - min 1 ((max 0 ((2 : ℝ) ^ digestBits * u₂ - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ))) :=
        sub_nonneg.2 (min_le_left _ _)
      have hpow_le := pow_le_pow_left₀ h1sub_nn (sub_le_sub_left hmin_le 1) x
      linarith
    have hfun : (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
          (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) =
        fun Xs => ENNReal.ofReal (F (κE.toReal * (yM Xs).toReal)) := by
      funext Xs
      have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_e_nt
      have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
      have hnt := varMark_ne_top 0 Xs
      have htoR : (varMark 0 Xs).toReal = (2 : ℝ) ^ digestBits * (κE.toReal * (yM Xs).toReal) := by
        unfold varMark; simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast]
        push_cast; rw [← two_pow_mul_κE_toReal hHD]; ring
      have hhinge_eq : κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν =
          ENNReal.ofReal (max 0 ((2 : ℝ) ^ digestBits * (κE.toReal * (yM Xs).toReal) - (bStar : ℝ))) * ν := by
        have h1 : κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν = (varMark 0 Xs - ENNReal.ofReal (bStar : ℝ)) * ν := by
          rw [ENNReal.sub_mul (fun _ _ => hν_nt), ← h2D_κy Xs, mul_assoc, mul_comm (κE * yM Xs), ← mul_assoc,
            hS_mul_ν, one_mul]
        rw [h1]; congr 1
        rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_sub _ (by exact_mod_cast hb0), htoR]
        by_cases hle : (2 : ℝ) ^ digestBits * (κE.toReal * (yM Xs).toReal) - (bStar : ℝ) ≤ 0
        · rw [max_eq_left hle, ENNReal.ofReal_eq_zero.2 hle, ENNReal.ofReal_zero]
        · rw [max_eq_right (le_of_not_ge hle)]
      have hfrac_eq : ((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
            (1 - ENNReal.ofReal (bStar : ℝ) * ν) =
          ENNReal.ofReal ((max 0 ((2 : ℝ) ^ digestBits * (κE.toReal * (yM Xs).toReal) - (bStar : ℝ)) + (n6.meanRest : ℝ)) /
            ((S : ℝ) - (bStar : ℝ))) := by
        rw [hhinge_eq, ← add_mul, ← ENNReal.ofReal_add (le_max_left _ _) (by exact_mod_cast hmr_0), h1b_eq,
          ENNReal.mul_div_mul_right _ _ hν_pos hν_nt, ← ENNReal.ofReal_div_of_pos hSb_pos]
      rw [hfrac_eq]
      set r := (max 0 ((2 : ℝ) ^ digestBits * (κE.toReal * (yM Xs).toReal) - (bStar : ℝ)) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ))
      have hr_nn : 0 ≤ r := div_nonneg (add_nonneg (le_max_left _ _) (by exact_mod_cast hmr_0)) hSb_pos.le
      have hmin_eq : min (1 : ℝ≥0∞) (ENNReal.ofReal r) = ENNReal.ofReal (min 1 r) := by
        rw [← ENNReal.ofReal_one]
        by_cases h1 : 1 ≤ r
        · rw [min_eq_left (ENNReal.ofReal_le_ofReal h1), min_eq_left h1]
        · have h1' := le_of_not_ge h1
          rw [min_eq_right (ENNReal.ofReal_le_ofReal h1'), min_eq_right h1']
      rw [hmin_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (le_min zero_le_one hr_nn),
        ← ENNReal.ofReal_pow (sub_nonneg.2 (min_le_left _ _)),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.2 (min_le_left _ _)) x)]
    rw [hfun]
    refine (avgN_classLaw forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFm).trans (ENNReal.ofReal_le_ofReal ?_)
    set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
    set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
    have hsc_nn : (0 : ℚ) ≤ scQ := by unfold scQ; positivity
    have hscR : ∀ y : ℕ, (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (((y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
      have h2 := two_pow_mul_κE_toReal hHD
      simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
      have h1 : (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
          (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
      rw [h1, h2]
    have hF_bd : ∀ w v : ℕ, v ≤ w → w ≤ 4 →
        F (κE.toReal * (lawY forsTrees n w v : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) ≤
          ((x : ℝ) / (xLo : ℝ)) *
            ((let y := (lawY forsTrees n w v : ℚ) * scQ
              let h := (if y ≤ bStar then 0 else y - bStar) + n6.meanRest
              let a0 := h / (S - bStar)
              let lin := (xLo : ℚ) * a0
              let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
              if lin ≤ expB then lin else expB : ℚ) : ℝ) := fun w v hvw hw4 => by
      set yQ : ℚ := (lawY forsTrees n w v : ℚ) * scQ
      set hQ : ℚ := (if yQ ≤ bStar then 0 else yQ - bStar) + n6.meanRest
      set aQ : ℚ := hQ / (S - bStar)
      have hhQ_nn : (0 : ℚ) ≤ hQ := add_nonneg (by split_ifs <;> linarith) hmr_0
      have hyQ_nn : (0 : ℚ) ≤ yQ := mul_nonneg (Nat.cast_nonneg _) hsc_nn
      have hyQ_le : yQ ≤ (lawY forsTrees n 0 0 : ℚ) * scQ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast lawY_le_zero forsTrees n w v (by omega) hvw) hsc_nn
      have hhQ_lt : hQ < S - bStar := by
        have h1 : (if yQ ≤ bStar then (0 : ℚ) else yQ - bStar) ≤ yQ := by split_ifs <;> linarith
        linarith
      have haQ_nn : (0 : ℚ) ≤ aQ := div_nonneg hhQ_nn (sub_nonneg.2 hbS.le)
      have haQ_lt1 : aQ < 1 := (div_lt_one (sub_pos.2 hbS)).2 hhQ_lt
      have hhingeR : max 0 ((2 : ℝ) ^ digestBits * (κE.toReal * (lawY forsTrees n w v : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) - (bStar : ℝ)) =
          ((if yQ ≤ bStar then (0 : ℚ) else yQ - bStar : ℚ) : ℝ) := by
        rw [hscR]
        split_ifs with hle
        · have hleR : (yQ : ℝ) ≤ (bStar : ℝ) := by exact_mod_cast hle
          rw [Rat.cast_zero, max_eq_left (by linarith)]
        · have hltR : (bStar : ℝ) < (yQ : ℝ) := by exact_mod_cast lt_of_not_ge hle
          rw [Rat.cast_sub, max_eq_right (by linarith)]
      have hFeq : F (κE.toReal * (lawY forsTrees n w v : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) =
          1 - (1 - (aQ : ℝ)) ^ x := by
        dsimp only [F]
        rw [hhingeR]
        have haR : (((if yQ ≤ bStar then (0 : ℚ) else yQ - bStar : ℚ) : ℝ) + (n6.meanRest : ℝ)) / ((S : ℝ) - (bStar : ℝ)) = (aQ : ℝ) := by
          simp only [aQ, hQ, Rat.cast_div, Rat.cast_add, Rat.cast_sub]
        rw [haR, min_eq_right (by exact_mod_cast haQ_lt1.le)]
      rw [hFeq]
      exact hpow_bd aQ haQ_nn haQ_lt1
    have hs1_le : ((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℝ) *
          F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum ≤
        ((x : ℝ) / (xLo : ℝ)) *
          (((lawStates 4).map fun p =>
            (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) *
              (let y := (lawY forsTrees n p.1 p.2 : ℚ) * scQ
               let h := (if y ≤ bStar then 0 else y - bStar) + n6.meanRest
               let a0 := h / (S - bStar)
               let lin := (xLo : ℚ) * a0
               let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
               if lin ≤ expB then lin else expB)).sum : ℚ) := by
      have hmul_list : ∀ (c : ℝ) (L : List ℝ), c * L.sum = (L.map (c * ·)).sum := by
        intro c L; induction L with
        | nil => simp
        | cons a t ih => simp [mul_add, ih]
      have hsum_map_le : ∀ (L : List (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ), (∀ p ∈ L, f p ≤ g p) → (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hle; induction L with
        | nil => simp
        | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hle a (List.mem_cons_self ..)) (ih fun p hp => hle p (List.mem_cons_of_mem _ hp))
      rw [Rat.cast_list_sum, hmul_list, List.map_map, List.map_map]
      refine hsum_map_le (lawStates 4) _ _ fun p hp => ?_
      simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]
      have hple := lawStates_mem_le hp
      calc ((lawWt forsTrees forsHeight n p.1 p.2 : ℕ) : ℝ) *
              F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)
          ≤ ((lawWt forsTrees forsHeight n p.1 p.2 : ℕ) : ℝ) *
              (((x : ℝ) / (xLo : ℝ)) * _) :=
            mul_le_mul_of_nonneg_left (hF_bd p.1 p.2 hple.1 (by omega)) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hrem_le : (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℝ) *
          F (κE.toReal * (lawY forsTrees n 4 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) ≤
        ((x : ℝ) / (xLo : ℝ)) *
          ((((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℝ) *
            ((let y := (lawY forsTrees n 4 0 : ℚ) * scQ
              let h := (if y ≤ bStar then 0 else y - bStar) + n6.meanRest
              let a0 := h / (S - bStar)
              let lin := (xLo : ℚ) * a0
              let expB := if lin / (1 - a0) < 16 then 1 - 1 / expUp (lin / (1 - a0)) 12 64 else 1
              if lin ≤ expB then lin else expB : ℚ) : ℝ)) := by
      calc _ ≤ (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℝ) *
            (((x : ℝ) / (xLo : ℝ)) * _) :=
          mul_le_mul_of_nonneg_left (hF_bd 4 0 (by omega) le_rfl) (Nat.cast_nonneg _)
        _ = _ := by ring
    have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
    have hden_pos : (0 : ℝ) < (denQ : ℝ) := by unfold denQ; positivity
    rw [hdenR]
    calc _ ≤ (((x : ℝ) / (xLo : ℝ)) * _ + ((x : ℝ) / (xLo : ℝ)) * _) / (denQ : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add hs1_le hrem_le) hden_pos.le
      _ = ((x : ℝ) / (xLo : ℝ)) * (classLawExc digestBits totalHeight forsTrees forsHeight n xLo bStar n6.meanRest : ℝ) := by
          unfold classLawExc; dsimp only
          simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, denQ, scQ, S]
          ring
  -- Upper bound on `budget 0 x`
  have hbUb : budget 0 x ≤ ENNReal.ofReal (bLoUb : ℝ) := by
    refine (budget_zero_anti hleLo hxS).trans ((budget_zero_le_exp xLo hxLoS).trans (ENNReal.ofReal_le_ofReal ?_))
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have he2 : (expLow uLo 16 64 : ℝ) ≤ Real.exp (uLo : ℝ) := expLow_le uLo 16 64 huLo_nn
    have huR : (xLo : ℝ) / spaceReal = (uLo : ℝ) := by simp only [uLo, hsp_eq, Rat.cast_div, Rat.cast_natCast]
    have h1u_nn : 0 ≤ 1 - (uLo : ℝ) := by rw [← huR, sub_nonneg, div_le_one spaceReal_pos]; linarith
    rw [huR, Real.exp_neg, ← div_eq_mul_inv]
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_le_div_of_nonneg_left h1u_nn (by linarith) he2
  have hbUb_nn : (0 : ℝ) ≤ bLoUb := by
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have h1u_nn : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
      have : (xLo : ℝ) < (S : ℝ) := by rw [← hsp_eq]; exact hxLoS
      simp only [uLo, Rat.cast_div, Rat.cast_natCast]; rw [sub_nonneg, div_le_one hS_pos]; linarith
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u_nn (by linarith)
  have hf6_nn : (0 : ℝ) ≤ f6 := classLawExc_nonneg digestBits totalHeight forsTrees forsHeight 6 xLo hk4 hb0 hbS hmr_0 hh6_lt
  have hf7_nn : (0 : ℝ) ≤ f7 := classLawExc_nonneg digestBits totalHeight forsTrees forsHeight 7 xLo hk4 hb0 hbS hmr_0 hh7_lt
  have hx1 : (1 : ℝ) ≤ (x : ℝ) / (xLo : ℝ) :=
    (one_le_div (by exact_mod_cast (by omega : 0 < xLo))).2 (by exact_mod_cast hleLo)
  have ht8_nn : (0 : ℝ) ≤ t8 := by
    dsimp only [t8]
    split_ifs
    · simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
      exact mul_nonneg (mul_nonneg hbUb_nn (by positivity)) (by exact_mod_cast hp8_0)
    · simp only [uLo, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) (by exact_mod_cast hp8g_0)
  have hge6_le : fresh Finset.univ (avgMs (fun d => ∑ l : Idx, if 6 ≤ (marksAt l d).card then excFn x d else 0)) (signatureLimit + kMax) 0 ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * (2 ^ subtreeHeight : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 : ℚ) : ℝ)) := by
    refine hge6.trans ?_
    rw [mul_add]
    have ht6 : binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 6 *
          avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
            (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 6 0 ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((n6.pBin6 * f6 : ℚ) : ℝ)) := by
      refine (mul_le_mul' hp6_bd (hclass_bd 6 (by norm_num) hh6_lt)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by exact_mod_cast hp6_0)]
      congr 1; rw [Rat.cast_mul]; ring
    have ht7 : binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 7 *
          avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
            (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 7 0 ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((n6.pBin7 * f7 : ℚ) : ℝ)) := by
      refine (mul_le_mul' hp7_bd (hclass_bd 7 (by norm_num) hh7_lt)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by exact_mod_cast hp7_0)]
      congr 1; rw [Rat.cast_mul]; ring
    have h67_le : (2 ^ subtreeHeight : ℝ≥0∞) *
        (budget 0 x * (binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 6 *
            avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
              (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 6 0 +
          binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 7 *
            avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
              (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 7 0)) ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * (2 ^ subtreeHeight : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) : ℚ) : ℝ)) := by
      have h6nn : (0 : ℝ) ≤ ((x : ℝ) / (xLo : ℝ)) * ((n6.pBin6 * f6 : ℚ) : ℝ) := by
        rw [Rat.cast_mul]; exact mul_nonneg (by positivity) (mul_nonneg (by exact_mod_cast hp6_0) hf6_nn)
      have h7nn : (0 : ℝ) ≤ ((x : ℝ) / (xLo : ℝ)) * ((n6.pBin7 * f7 : ℚ) : ℝ) := by
        rw [Rat.cast_mul]; exact mul_nonneg (by positivity) (mul_nonneg (by exact_mod_cast hp7_0) hf7_nn)
      have hsum2 : binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 6 *
              avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
                (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 6 0 +
            binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) 7 *
              avgN (fun Xs => 1 - (1 - min 1 (((κE * yM Xs - ENNReal.ofReal (bStar : ℝ) * ν) + ENNReal.ofReal (n6.meanRest : ℝ) * ν) /
                (1 - ENNReal.ofReal (bStar : ℝ) * ν))) ^ x) 7 0 ≤
          ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((n6.pBin6 * f6 + n6.pBin7 * f7 : ℚ) : ℝ)) := by
        refine (add_le_add ht6 ht7).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_add h6nn h7nn]
        congr 1; simp only [Rat.cast_add, Rat.cast_mul]; ring
      refine (mul_le_mul_right (mul_le_mul' hbUb hsum2) _).trans (le_of_eq ?_)
      rw [two_pow_ennreal_eq_ofReal, ← ENNReal.ofReal_mul hbUb_nn, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]; ring
    have ht8_le : (2 ^ subtreeHeight : ℝ≥0∞) *
        min (budget 0 x * ∑ k ∈ (Finset.range (signatureLimit + kMax + 1)).filter (8 ≤ ·),
              binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) k)
            ((x : ℝ≥0∞) * ∑ k ∈ (Finset.range (signatureLimit + kMax + 1)).filter (8 ≤ ·),
              binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) k *
                (avgN (fun Xs => κE * yM Xs) k 0 +
                  fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - k) 0)) ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (t8 : ℝ)) := by
      dsimp only [t8]
      split_ifs
      · refine (mul_le_mul_right (min_le_left _ _) _).trans ?_
        refine (mul_le_mul_right (mul_le_mul' hbUb hp8_bd) _).trans ?_
        rw [two_pow_ennreal_eq_ofReal, ← ENNReal.ofReal_mul hbUb_nn, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnn : (0 : ℝ) ≤ ((bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge : ℚ) : ℝ) := by
          simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
          exact mul_nonneg (mul_nonneg hbUb_nn (by positivity)) (by exact_mod_cast hp8_0)
        calc (2 : ℝ) ^ subtreeHeight * ((bLoUb : ℝ) * (n6.pBin8Ge : ℝ))
            = ((bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge : ℚ) : ℝ) := by
              simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]; ring
          _ ≤ ((x : ℝ) / (xLo : ℝ)) * ((bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge : ℚ) : ℝ) :=
              le_mul_of_one_le_left hnn hx1
      · refine (mul_le_mul_right (min_le_right _ _) _).trans ?_
        have h2b_eq : (2 ^ subtreeHeight : ℝ≥0∞) = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) := by push_cast; rfl
        have hrew : (2 ^ subtreeHeight : ℝ≥0∞) *
            ((x : ℝ≥0∞) * ∑ k ∈ (Finset.range (signatureLimit + kMax + 1)).filter (8 ≤ ·),
              binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) k *
                (avgN (fun Xs => κE * yM Xs) k 0 +
                  fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - k) 0)) =
            ((x : ℝ≥0∞) * ν) *
              (((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
                ∑ k ∈ (Finset.range (signatureLimit + kMax + 1)).filter (8 ≤ ·),
                  binW (ENNReal.ofReal (1 / ((2 ^ subtreeHeight : ℕ) : ℝ))) (signatureLimit + kMax) k *
                    (avgN (fun Xs => κE * yM Xs) k 0 +
                      fresh U0 (avgMs (fun d => ∑ l ∈ U0, κE * yM (marksAt l d))) (signatureLimit + kMax - k) 0)) := by
          rw [h2b_eq]
          have h1 : (x : ℝ≥0∞) * ν * (((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) =
              ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * (x : ℝ≥0∞) := by
            calc (x : ℝ≥0∞) * ν * (((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * ((2 ^ digestBits : ℕ) : ℝ≥0∞))
                = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * (x : ℝ≥0∞) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν) := by ring
              _ = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * (x : ℝ≥0∞) := by rw [hS_mul_ν, mul_one]
          rw [← mul_assoc, ← h1, mul_assoc]
        rw [hrew]
        refine (mul_le_mul_right hprice8_bd _).trans (le_of_eq ?_)
        rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hxLo_ne : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
        simp only [uLo, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
        field_simp [hxLo_ne, hS_pos.ne']
    have h67_nn : (0 : ℝ) ≤ ((x : ℝ) / (xLo : ℝ)) * ((bLoUb * (2 ^ subtreeHeight : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) : ℚ) : ℝ) := by
      simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hbUb_nn (by positivity))
        (add_nonneg (mul_nonneg (by exact_mod_cast hp6_0) hf6_nn) (mul_nonneg (by exact_mod_cast hp7_0) hf7_nn)))
    refine (add_le_add h67_le ht8_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add h67_nn (mul_nonneg (by positivity) ht8_nn)]
    congr 1; simp only [Rat.cast_add]; ring
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw)
  have hbin_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  have hbin_le : 1 * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (kMax + 1)) ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (binE : ℝ)) := by
    rw [one_mul]; refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (kMax + 1) ≤ (binE : ℝ) := by
      simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_le_div_of_nonneg_right (binExp_le hxlw hxlw_nn hxlw16) (by positivity)
    exact h1.trans (le_mul_of_one_le_left hbin_nn hx1)
  refine hstep1.trans ((add_le_add hge6_le hbin_le).trans (le_of_eq ?_))
  have h1nn : (0 : ℝ) ≤ ((x : ℝ) / (xLo : ℝ)) * ((bLoUb * (2 ^ subtreeHeight : ℚ) * (n6.pBin6 * f6 + n6.pBin7 * f7) + t8 : ℚ) : ℝ) := by
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (mul_nonneg hbUb_nn (by positivity))
      (add_nonneg (mul_nonneg (by exact_mod_cast hp6_0) hf6_nn) (mul_nonneg (by exact_mod_cast hp7_0) hf7_nn))) ht8_nn)
  rw [← ENNReal.ofReal_add h1nn (mul_nonneg (by positivity) hbin_nn),
    hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hxLo_ne : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
  simp only [excN6, uLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  field_simp [hxLo_ne, hS_pos.ne']

/-- Bound on `2^D * startVal wbar (price - thr*ν) x` (or `priceNear - thr*ν`) from a `HingeTableCert`. -/
theorem hingeTab_startVal_le [Params] (hHD : totalHeight ≤ digestBits)
    (var : ℕ) (hvar : var = 0 ∨ var = 1)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {tab : HingeTableCert}
    (_htab0 : 0 ≤ tab.thr)
    (htab_ok : ∀ i < envE.cells.length,
      let ch := tab.certs.getD i defChernoff
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu envE) (envE.cells.getD i defUCell)
        (fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ))
    {xHi x : ℕ} {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1)
    {xlw : ℚ} (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw < 4096) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let binE : ℚ := expUp (((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits xHi : ℚ) ^ (envE.kMax + 1)
    let cellsSum : ℚ := ((List.range envE.cells.length).map fun i =>
      envE.cellP.getD i 0 * (tab.certs.getD i defChernoff).val).sum
    let restQ : ℚ := if var = 0 then envE.restP else envE.restC
    let capQ : ℚ := if var = 0 then S else (forsTrees : ℚ) * S
    ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      startVal wbar (fun d => (if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) * ν) x ≤
      ENNReal.ofReal (((cellsSum + restQ) / (1 - envE.tail) + capQ * binE : ℚ) : ℝ) := by
  intro S binE cellsSum restQ capQ
  have hS_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_pos hS_nt]
  set f : Multiset View → ℝ≥0∞ := fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)
  have hf_eq : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      ((if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) * ν)) = f := by
    funext d
    rw [ENNReal.mul_sub (fun _ _ => hS_nt), ← mul_assoc, mul_comm (((2 ^ digestBits : ℕ) : ℝ≥0∞)) (ENNReal.ofReal (tab.thr : ℝ)),
      mul_assoc, hS_mul_ν, mul_one]
    dsimp only [f]; congr 1
    rw [sum_varMark_eq hHD var d]
    rcases hvar with rfl | rfl <;> simp
  rw [← startVal_const_mul, hf_eq]
  have hf_mono : Monotone' f := by
    intro d₁ d₂ hle; dsimp only [f]
    refine tsub_le_tsub_right ?_ _
    rw [sum_varMark_eq hHD var d₁, sum_varMark_eq hHD var d₂]
    rcases hvar with rfl | rfl
    · simp only [↓reduceIte]; exact mul_le_mul_right (price_mono d₁ d₂ hle) _
    · simp only [one_ne_zero, ↓reduceIte]; exact mul_le_mul_right (priceNear_mono hle) _
  have hf_symm : IndexSymm f := by
    have h1 : f = fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) := by
      funext d; dsimp only [f]; rw [sum_varMark_eq hHD var d]; rcases hvar with rfl | rfl <;> simp
    rw [h1]
    exact indexSymm_of_price_pair fun P C => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then P else C) - ENNReal.ofReal (tab.thr : ℝ)
  have hf_cap : ∀ d, f d ≤ ENNReal.ofReal (capQ : ℝ) := fun d => by
    dsimp only [f]
    refine tsub_le_self.trans ?_
    rw [sum_varMark_eq hHD var d]
    rcases hvar with rfl | rfl
    · simp only [↓reduceIte, capQ, S]
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) * 1 := mul_le_mul_right (price_le_one d) _
        _ = ENNReal.ofReal (((2 : ℚ) ^ digestBits : ℚ) : ℝ) := by rw [mul_one, ← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    · simp only [one_ne_zero, ↓reduceIte, capQ, S]
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞) :=
            mul_le_mul_right (priceNear_le_forsTrees d) _
        _ = ENNReal.ofReal (((forsTrees : ℚ) * (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  have hpois := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits xHi) (binTilt_ge1 digestBits xHi) wbar hwbar x envE.kMax (envMu envE) hμ_pos hf_mono hf_cap hpE.hpois_tail ht1
  have hdecomp := poisIID_cell_decomp (envMu envE) hf_symm envE.cells hpE.hcells_sum hpE.hcells_disj
  have hcells_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c f ≤
      ENNReal.ofReal (cellsSum : ℝ) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup defUCell]
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1))]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Rat.cast_mul, ENNReal.ofReal_mul (env_cellP_nonneg hpE hi')]
    exact mul_le_mul' (hpE.hcellP_ge i hi') (htab_ok i hi').2
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      ENNReal.ofReal (restQ : ℝ) := by
    set g : Multiset View → ℝ≥0∞ := fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then price d else priceNear d)
    have hg_symm : IndexSymm g := indexSymm_of_price_pair fun P C => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then P else C)
    have hfg : ∀ d, f d ≤ 1 * g d := fun d => by
      rw [one_mul]; dsimp only [f, g]; refine tsub_le_self.trans (le_of_eq ?_)
      rw [sum_varMark_eq hHD var d]; rcases hvar with rfl | rfl <;> simp
    have hsum_nt : (∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c g) ≠ ⊤ := by
      have hd := poisIID_cell_decomp (envMu envE) hg_symm envE.cells hpE.hcells_sum hpE.hcells_disj
      have htot : poisIID (envMu envE) (avgK g) 0 ≠ ⊤ := by
        rcases hvar with rfl | rfl
        · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [g] using hpE.hmeanPTot)
        · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [g] using hpE.hmeanCTot)
      exact ne_top_of_le_ne_top htot (le_self_add.trans hd.symm.le)
    refine (poisIID_rest_le_linear (envMu envE) hg_symm hfg envE.cells hpE.hcells_sum hpE.hcells_disj hsum_nt).trans ?_
    rw [one_mul]
    rcases hvar with rfl | rfl
    · simpa [g, restQ] using hpE.hrestP
    · simpa [g, restQ] using hpE.hrestC
  have hcells_nn : (0 : ℝ) ≤ cellsSum := by
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
  have hrest_nn : (0 : ℝ) ≤ restQ := by
    rcases hvar with rfl | rfl
    · simpa [restQ] using (by exact_mod_cast hpE.hrestP_nn : (0 : ℝ) ≤ envE.restP)
    · simpa [restQ] using (by exact_mod_cast hpE.hrestC_nn : (0 : ℝ) ≤ envE.restC)
  have hcap_nn : (0 : ℝ) ≤ capQ := by rcases hvar with rfl | rfl <;> simp [capQ, S]
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw)
  have hbin_le : ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (binExp_le hxlw hxlw_nn hxlw16) (by positivity)
  have hbin_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  calc startVal wbar f x
      ≤ poisIID (envMu envE) (avgK f) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
          ENNReal.ofReal (capQ : ℝ) * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) := hpois
    _ ≤ ENNReal.ofReal ((cellsSum + restQ : ℚ) : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal (capQ : ℝ) * ENNReal.ofReal (binE : ℝ) := by
        refine add_le_add ?_ (mul_le_mul_right hbin_le _)
        rw [hdecomp, ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
        refine ENNReal.div_le_div_right ?_ _
        calc _ ≤ ENNReal.ofReal (cellsSum : ℝ) + ENNReal.ofReal (restQ : ℝ) := add_le_add hcells_le hrest_le
          _ = ENNReal.ofReal ((cellsSum + restQ : ℚ) : ℝ) := by rw [Rat.cast_add, ENNReal.ofReal_add hcells_nn hrest_nn]
    _ = ENNReal.ofReal (((cellsSum + restQ) / (1 - envE.tail) + capQ * binE : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1t_pos, ← ENNReal.ofReal_mul hcap_nn,
          ← ENNReal.ofReal_add (div_nonneg (by rw [Rat.cast_add]; exact add_nonneg hcells_nn hrest_nn) h1t_pos.le)
            (mul_nonneg hcap_nn hbin_nn)]
        congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]

/-- Bound `startVal wbar (fun d => if thr * ν < price d then 1 else 0) x` via a `checkProbTable` over `envE`. -/
theorem probTab_startVal_le [Params] (hHD : totalHeight ≤ digestBits)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE) {tab : HingeTableCert}
    (_hthr0 : 0 ≤ tab.thr)
    (htab_ok : ∀ i < envE.cells.length,
      let ch := tab.certs.getD i defChernoff
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu envE) (envE.cells.getD i defUCell)
        (fun d => if ENNReal.ofReal (tab.thr : ℝ) < ∑ l : Idx, varMark 0 (marksAt l d) then 1 else 0) ≤
        ENNReal.ofReal (ch.val : ℝ))
    {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1) {xHi x : ℕ} {xlw : ℚ}
    (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw < 4096) :
    let cellsSum : ℚ := ((List.range envE.cells.length).map fun i =>
      envE.cellP.getD i 0 * (tab.certs.getD i defChernoff).val).sum
    let binE : ℚ := expUp (((binTilt digestBits xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits xHi : ℚ) ^ (envE.kMax + 1)
    startVal wbar (fun d => if ENNReal.ofReal (tab.thr : ℝ) * ν < price d then 1 else 0) x ≤
      ENNReal.ofReal (((cellsSum + envE.restProb) / (1 - envE.tail) + binE : ℚ) : ℝ) := by
  intro cellsSum binE
  have hS_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_pos hS_nt]
  set f : Multiset View → ℝ≥0∞ := fun d =>
    if ENNReal.ofReal (tab.thr : ℝ) < ∑ l : Idx, varMark 0 (marksAt l d) then 1 else 0
  have hf_eq : (fun d => if ENNReal.ofReal (tab.thr : ℝ) * ν < price d then (1 : ℝ≥0∞) else 0) = f := by
    funext d; dsimp only [f]
    rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
    have hiff : ENNReal.ofReal (tab.thr : ℝ) * ν < price d ↔
        ENNReal.ofReal (tab.thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d := by
      rw [← ENNReal.mul_lt_mul_iff_right hS_pos hS_nt]
      have hL : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (tab.thr : ℝ) * ν) = ENNReal.ofReal (tab.thr : ℝ) := by
        rw [mul_comm ((2 ^ digestBits : ℕ) : ℝ≥0∞), mul_assoc, mul_comm ν, hS_mul_ν, mul_one]
      rw [hL]
    simp only [hiff]
  rw [hf_eq]
  have hf_mono : Monotone' f := by
    intro d₁ d₂ hle; dsimp only [f]
    rw [sum_varMark_eq hHD 0 d₁, sum_varMark_eq hHD 0 d₂]; simp only [↓reduceIte]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 (mul_le_mul_right (price_mono d₁ d₂ hle) _)) h2
    · exact bot_le
    · exact le_rfl
  have hf_symm : IndexSymm f := by
    have h1 : f = fun d => if ENNReal.ofReal (tab.thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d then 1 else 0 := by
      funext d; dsimp only [f]; rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
    rw [h1]
    exact indexSymm_of_price_pair fun P _ => if ENNReal.ofReal (tab.thr : ℝ) < ((2 ^ digestBits : ℕ) : ℝ≥0∞) * P then 1 else 0
  have hf_cap : ∀ d, f d ≤ 1 := fun d => by dsimp only [f]; split_ifs <;> norm_num
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  have hpois := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits xHi) (binTilt_ge1 digestBits xHi) wbar hwbar x envE.kMax (envMu envE) hμ_pos hf_mono hf_cap hpE.hpois_tail ht1
  have hdecomp := poisIID_cell_decomp (envMu envE) hf_symm envE.cells hpE.hcells_sum hpE.hcells_disj
  have hcells_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c f ≤
      ENNReal.ofReal (cellsSum : ℝ) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup defUCell]
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1))]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Rat.cast_mul, ENNReal.ofReal_mul (env_cellP_nonneg hpE hi')]
    exact mul_le_mul' (hpE.hcellP_ge i hi') (htab_ok i hi').2
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      ENNReal.ofReal (envE.restProb : ℝ) := by
    refine (poisIID_rest_le_const (envMu envE) hf_cap envE.cells hpE.hcells_sum hpE.hcells_disj).trans ?_
    rw [one_mul]; exact hpE.hrestProb
  have hcells_nn : (0 : ℝ) ≤ cellsSum := by
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw)
  have hbin_le : ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (binExp_le hxlw hxlw_nn hxlw16) (by positivity)
  have hbin_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  calc startVal wbar f x
      ≤ poisIID (envMu envE) (avgK f) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
          1 * ENNReal.ofReal (Real.exp (((binTilt digestBits xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * wbar).toReal)) / (binTilt digestBits xHi : ℝ) ^ (envE.kMax + 1)) := hpois
    _ ≤ ENNReal.ofReal ((cellsSum + envE.restProb : ℚ) : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal (binE : ℝ) := by
        rw [one_mul]
        refine add_le_add ?_ hbin_le
        rw [hdecomp, ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
        refine ENNReal.div_le_div_right ?_ _
        calc _ ≤ ENNReal.ofReal (cellsSum : ℝ) + ENNReal.ofReal (envE.restProb : ℝ) := add_le_add hcells_le hrest_le
          _ = ENNReal.ofReal ((cellsSum + envE.restProb : ℚ) : ℝ) := by
              rw [Rat.cast_add, ENNReal.ofReal_add hcells_nn (by exact_mod_cast hpE.hrestProb_nn)]
    _ = ENNReal.ofReal (((cellsSum + envE.restProb) / (1 - envE.tail) + binE : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1t_pos,
          ← ENNReal.ofReal_add (div_nonneg (by rw [Rat.cast_add]; exact add_nonneg hcells_nn (by exact_mod_cast hpE.hrestProb_nn)) h1t_pos.le) hbin_nn]
        congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]

/-- Pointwise unconditional quadratic upper bound on `covFnW x Lmax d` using the exact
`∑ (x - 1 - k) ≤ x^2 / 2` and `∑ k * (x - 1 - k) ≤ x^3 / 6` averages (no threshold `T` needed!). -/
theorem covFnW_le_quad [Params] (x Lmax : ℕ) (d : Multiset View) :
    covFnW x Lmax d ≤
      ((2 : ℝ≥0∞)⁻¹ * covA x Lmax + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν))) *
        ((x : ℝ≥0∞) * price d) + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * price d) ^ 2 := by
  by_cases hx0 : x = 0
  · subst hx0; unfold covFnW FCovW; simp
  have hx_ne0 : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx0
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h6_ne0 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
  have hsum1 : (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
      (2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) := by
    rw [Finset.sum_range_reflect (fun k : ℕ => (k : ℝ≥0∞)) x]
    rw [show (2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) = (x : ℝ≥0∞) / 2 by rw [div_eq_mul_inv, mul_comm],
      ENNReal.le_div_iff_mul_le (Or.inl h2_ne0) (Or.inl ENNReal.ofNat_ne_top)]
    have hcast : 2 * (∑ k ∈ Finset.range x, (k : ℝ≥0∞)) ≤ (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
      have h := Nat.cast_le (α := ℝ≥0∞).2 (sum_range_id_mul_two_le x); push_cast at h; exact h
    calc (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞)) * 2
        = (x : ℝ≥0∞)⁻¹ * (2 * ∑ k ∈ Finset.range x, (k : ℝ≥0∞)) := by ring
      _ ≤ (x : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) := mul_le_mul_right hcast _
      _ = (x : ℝ≥0∞) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hx_ne0 (ENNReal.natCast_ne_top x), one_mul]
  have hsum2 : (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
      (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) := by
    rw [show (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞)) = ((x : ℝ≥0∞) * (x : ℝ≥0∞)) / 6 by rw [div_eq_mul_inv, mul_comm],
      ENNReal.le_div_iff_mul_le (Or.inl h6_ne0) (Or.inl ENNReal.ofNat_ne_top)]
    have hcast : 6 * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) ≤
        (x : ℝ≥0∞) * (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
      have h := Nat.cast_le (α := ℝ≥0∞).2 (sum_range_mul_rev_mul_six_le x)
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h
      exact h
    calc (x : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * 6
        = (x : ℝ≥0∞)⁻¹ * (6 * ∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) := by ring
      _ ≤ (x : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞) * (x : ℝ≥0∞)) := mul_le_mul_right hcast _
      _ = (x : ℝ≥0∞) * (x : ℝ≥0∞) := by
          rw [mul_assoc (x : ℝ≥0∞), ← mul_assoc (x : ℝ≥0∞)⁻¹,
            ENNReal.inv_mul_cancel hx_ne0 (ENNReal.natCast_ne_top x), one_mul]
  have hpt : ∀ k ∈ Finset.range x,
      covW x Lmax k d * FCov (x - 1 - k) [] d ≤
        covA x Lmax * ((x - 1 - k : ℕ) : ℝ≥0∞) * price d +
        ((1 - landing) * ν + ν) * ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * price d +
        ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * (price d) ^ 2 := fun k _ => by
    have hw : covW x Lmax k d ≤ covA x Lmax + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + price d) :=
      min_le_right _ _
    have hf : FCov (x - 1 - k) [] d ≤ ((x - 1 - k : ℕ) : ℝ≥0∞) * price d := by
      unfold FCov SCov CoverAny; simp only [List.not_mem_nil, false_and, exists_false, ite_false, one_mul]
      exact one_sub_pow_le_mul (price d) (x - 1 - k)
    calc covW x Lmax k d * FCov (x - 1 - k) [] d
        ≤ (covA x Lmax + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + price d)) * (((x - 1 - k : ℕ) : ℝ≥0∞) * price d) :=
          mul_le_mul' hw hf
      _ = _ := by ring
  unfold covFnW FCovW
  calc (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, covW x Lmax k d * FCov (x - 1 - k) [] d
      ≤ (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x,
          (covA x Lmax * ((x - 1 - k : ℕ) : ℝ≥0∞) * price d +
           ((1 - landing) * ν + ν) * ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * price d +
           ((k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * (price d) ^ 2) :=
        mul_le_mul_right (Finset.sum_le_sum hpt) _
    _ = covA x Lmax * ((x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, ((x - 1 - k : ℕ) : ℝ≥0∞)) * price d +
        ((1 - landing) * ν + ν) * ((x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * price d +
        ((x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x, (k : ℝ≥0∞) * ((x - 1 - k : ℕ) : ℝ≥0∞)) * (price d) ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ covA x Lmax * ((2 : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞)) * price d +
        ((1 - landing) * ν + ν) * ((6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞))) * price d +
        ((6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * (x : ℝ≥0∞))) * (price d) ^ 2 := by
        gcongr
    _ = _ := by ring

theorem covA_le_ofReal [Params] {x xHi : ℕ} (hxHi : x ≤ xHi) (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf xHi)
    (hS_pos : (0 : ℝ) < ((2 : ℚ) ^ digestBits : ℚ))
    (hνR : ν = ENNReal.ofReal (1 / (((2 : ℚ) ^ digestBits : ℚ) : ℝ))) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight xHi
    let covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    covA x (H0.LmaxOf x) ≤ ENNReal.ofReal (covAQ : ℝ) := by
  intro S Mscan lmaxHi covAQ
  have h1 : (signatureLimit : ℝ≥0∞) * idxRate = ENNReal.ofReal ((signatureLimit : ℝ) / (2 : ℝ) ^ subtreeHeight) := by
    unfold idxRate
    rw [← ENNReal.ofReal_natCast signatureLimit, ENNReal.ofReal_div_of_pos (by positivity)]
    rw [div_eq_mul_inv]; congr 1
    rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
  have h2 : ν * ((x : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (H0.LmaxOf x : ℝ≥0∞)) ≤
      ENNReal.ofReal ((((xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S : ℚ) : ℝ) := by
    have htot : ν * ((x : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (H0.LmaxOf x : ℝ≥0∞)) =
        (((x + (H0.scanM - 1) * H0.LmaxOf x : ℕ) : ℝ≥0∞)) * ν := by push_cast; ring
    rw [htot, hνR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, Rat.cast_div, Rat.cast_natCast]
    refine div_le_div_of_nonneg_right ?_ hS_pos.le
    have hmul : (H0.scanM - 1) * H0.LmaxOf x ≤ (Mscan - 1) * lmaxHi := Nat.mul_le_mul_left _ hLmax_le
    exact_mod_cast (by omega : x + (H0.scanM - 1) * H0.LmaxOf x ≤ xHi + (Mscan - 1) * lmaxHi)
  unfold covA
  calc _ ≤ ENNReal.ofReal ((signatureLimit : ℝ) / (2 : ℝ) ^ subtreeHeight) +
        ENNReal.ofReal ((((xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S : ℚ) : ℝ) := add_le_add (le_of_eq h1) h2
    _ = ENNReal.ofReal (covAQ : ℝ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by rw [Rat.cast_div]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le)]
        congr 1; simp only [covAQ, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]

theorem one_sub_landing_add_nu_eq [Params] (_hS_pos : (0 : ℝ) < ((2 : ℚ) ^ digestBits : ℚ))
    (hνR : ν = ENNReal.ofReal (1 / (((2 : ℚ) ^ digestBits : ℚ) : ℝ))) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
    (1 - landing) * ν + ν = ENNReal.ofReal ((c1Q : ℝ) / (S : ℝ)) := by
  intro S c1Q
  have hMpos : (0 : ℝ) < H0.scanM := by exact_mod_cast H0.scanM_pos
  have hM1 : (1 : ℝ) ≤ H0.scanM := by exact_mod_cast H0.scanM_pos
  have hMeq : (H0.scanM : ℝ) = (2 : ℝ) ^ (totalHeight - subtreeHeight) := by
    unfold H0.scanM; push_cast; rfl
  have h1l : 1 - landing = ENNReal.ofReal (1 - 1 / (H0.scanM : ℝ)) := by
    rw [H0.landing_eq_M, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  have h1l_nn : (0 : ℝ) ≤ 1 - 1 / (H0.scanM : ℝ) := by rw [sub_nonneg, div_le_one hMpos]; exact hM1
  rw [h1l, hνR, ← ENNReal.ofReal_mul h1l_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [c1Q, S, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, ← hMeq]
  ring

/-- `cellMeanHi` for `var = 0` is non-negative under `PoisEnvProps`. -/
theorem cellMeanHi_nonneg [Params] {envE : PoisEnvCert} (hpE : PoisEnvProps envE) (c : UCell) :
    (0 : ℝ) ≤ (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c : ℚ) := by
  unfold cellMeanHi
  have hK5 : smCutQ c ≤ 5 := by unfold smCutQ; split_ifs <;> norm_num
  have hsm_pos : (0 : ℝ) < envPSmLo envE c := by exact_mod_cast envPSmLo_pos_raw hpE.hpSmLo_pos hpE.hpSm3Lo_pos c
  have hym_nn : ∀ n, (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight 0 n :=
    fun n => by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n
  have hsm : (0 : ℝ) ≤ (((List.range (smCutQ c)).map fun n =>
      (envE.pW.getD n 0 / envPSmLo envE c) * varM1Hi digestBits totalHeight forsTrees forsHeight 0 n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn5 : n < 5 := lt_of_lt_of_le (Finset.mem_range.1 hn) hK5
    push_cast
    exact mul_nonneg (div_nonneg (by exact_mod_cast hpE.hpW_nn n (by omega)) hsm_pos.le) (hym_nn n)
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hym_nn 4)) (mul_nonneg (Nat.cast_nonneg _) (hym_nn 5)))
    (mul_nonneg (Nat.cast_nonneg _) (hym_nn 6))) (mul_nonneg (Nat.cast_nonneg _) (hym_nn 7)))
    (mul_nonneg (Nat.cast_nonneg _) (hym_nn 8))) (mul_nonneg (Nat.cast_nonneg _) hsm)

/-- Soundness of per-cell quadratic moment bound on `(x * ν) * startVal wbar (covFnW x Lmax) x ≤ (2 * x * ν) * covRat`. -/
theorem covQuad_startVal_le [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi) (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf iv.xHi)
    (hwbar1 : H0.wbarOf x ≤ 1) {xlw : ℚ}
    (hxlw : (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw < 4096)
    (hS_pos : (0 : ℝ) < ((2 : ℚ) ^ digestBits : ℚ))
    (hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1)
    (hνR : ν = ENNReal.ofReal (1 / (((2 : ℚ) ^ digestBits : ℚ) : ℝ))) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let binE : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envE.kMax + 1)
    let covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
    let covCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    let covRat : ℚ := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
    (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (covFnW x (H0.LmaxOf x)) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) := by
  intro S uHi Mscan lmaxHi binE covAQ c1Q covCells covRat
  have hk2 : 2 ≤ forsTrees := by omega
  set f : Multiset View → ℝ≥0∞ := covFnW x (H0.LmaxOf x) with hf_def
  have hf_mono : Monotone' f := fun d₁ d₂ hle => (FCovW_monoP x (H0.LmaxOf x) x le_rfl).monoD [] d₁ d₂ hle
  have hf_cap : ∀ d, f d ≤ 1 := fun d => (FCovW_monoP x (H0.LmaxOf x) x le_rfl).le_one [] d
  have hf_symm : IndexSymm f := by
    have hrew : f = fun d => (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x,
        min 1 (covA x (H0.LmaxOf x) + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + price d)) * (1 - (1 - price d) ^ (x - 1 - k)) := by
      funext d; unfold f covFnW FCovW covW covB FCov SCov CoverAny
      simp only [List.not_mem_nil, false_and, exists_false, ite_false, one_mul]
    rw [hrew]
    exact indexSymm_of_price_pair fun P _ => (x : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range x,
      min 1 (covA x (H0.LmaxOf x) + (k : ℝ≥0∞) * ((1 - landing) * ν + ν + P)) * (1 - (1 - P) ^ (x - 1 - k))
  have hcovA_le : covA x (H0.LmaxOf x) ≤ ENNReal.ofReal (covAQ : ℝ) := covA_le_ofReal hxHi hLmax_le hS_pos hνR
  have hc1_eq : (1 - landing) * ν + ν = ENNReal.ofReal ((c1Q : ℝ) / (S : ℝ)) := one_sub_landing_add_nu_eq hS_pos hνR
  have hcovA_nn : (0 : ℝ) ≤ covAQ := by
    simp only [covAQ, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
  have hc1_nn : (0 : ℝ) ≤ c1Q := by
    simp only [c1Q, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (totalHeight - subtreeHeight) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (totalHeight - subtreeHeight) ≤ 1 := (div_le_one (by positivity)).2 h1
    linarith
  have huHi_nn : (0 : ℝ) ≤ uHi := by
    simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
  have hxν_le : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
    rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
  have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h6inv : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hcoef_le : (2 : ℝ≥0∞)⁻¹ * covA x (H0.LmaxOf x) +
        (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν)) ≤
      ENNReal.ofReal ((covAQ / 2 + uHi * c1Q / 6 : ℚ) : ℝ) := by
    have hxc1 : (x : ℝ≥0∞) * ((1 - landing) * ν + ν) ≤ ENNReal.ofReal ((uHi * c1Q : ℚ) : ℝ) := by
      rw [hc1_eq, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      have h1 : (x : ℝ) * ((c1Q : ℝ) / (S : ℝ)) = ((x : ℝ) / (S : ℝ)) * (c1Q : ℝ) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) hc1_nn
    calc (2 : ℝ≥0∞)⁻¹ * covA x (H0.LmaxOf x) + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν))
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (covAQ : ℝ) +
          ENNReal.ofReal (1 / 6) * ENNReal.ofReal ((uHi * c1Q : ℚ) : ℝ) :=
          add_le_add (by rw [h2inv]; exact mul_le_mul_right hcovA_le _) (by rw [h6inv]; exact mul_le_mul_right hxc1 _)
      _ = ENNReal.ofReal ((covAQ / 2 + uHi * c1Q / 6 : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num) (by rw [Rat.cast_mul]; exact mul_nonneg huHi_nn hc1_nn))]
          congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; ring
  have hcell_bd : ∀ i < envE.cells.length,
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      (0 : ℝ) ≤ (if lin ≤ 1 then lin else (1 : ℚ) : ℚ) ∧
      cellExpect (envMu envE) c f ≤ ENNReal.ofReal ((if lin ≤ 1 then lin else (1 : ℚ) : ℚ) : ℝ) := by
    intro i hi
    dsimp only
    set c := envE.cells.getD i defUCell
    set m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
    set v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
    set lin : ℚ := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
    have hmem : c ∈ envE.cells := by rw [show c = envE.cells[i]'hi from List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hcsum := hpE.hcells_sum c hmem
    have hmean_bd : cellExpect (envMu envE) c (fun d => ∑ l : Idx, varMark 0 (marksAt l d)) ≤ ENNReal.ofReal (m : ℝ) :=
      cellExpect_varMark_le hpE 0 hcsum
    have hm_nn : (0 : ℝ) ≤ m := cellMeanHi_nonneg hpE c
    have hv_nn : (0 : ℝ) ≤ v := by exact_mod_cast cellVarHi_nonneg 0 envE c
    have hsq_bd : cellExpect (envMu envE) c (fun d => (∑ l : Idx, varMark 0 (marksAt l d)) ^ 2) ≤
        ENNReal.ofReal ((m * m + v : ℚ) : ℝ) := by
      refine (cellExpect_sum_sq_le_mean_sq_add_var hk2 hpE 0 hcsum).trans ?_
      refine (add_le_add (pow_le_pow_left' hmean_bd 2) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_pow hm_nn, ← ENNReal.ofReal_add (sq_nonneg _) hv_nn]
      congr 1; simp only [Rat.cast_add, Rat.cast_mul]; ring
    have hc_nn : (0 : ℝ) ≤ ((covAQ / 2 + uHi * c1Q / 6 : ℚ) : ℝ) := by
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
      exact add_nonneg (div_nonneg hcovA_nn (by norm_num)) (div_nonneg (mul_nonneg huHi_nn hc1_nn) (by norm_num))
    have hlin_nn : (0 : ℝ) ≤ lin := by
      simp only [lin, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
      exact add_nonneg (mul_nonneg (add_nonneg (div_nonneg hcovA_nn (by norm_num))
          (div_nonneg (mul_nonneg huHi_nn hc1_nn) (by norm_num))) (mul_nonneg huHi_nn hm_nn))
        (mul_nonneg (div_nonneg (mul_nonneg huHi_nn huHi_nn) (by norm_num)) (add_nonneg (mul_nonneg hm_nn hm_nn) hv_nn))
    refine ⟨by split_ifs; exact hlin_nn; norm_num, ?_⟩
    split_ifs with hle
    · have hpw := covFnW_le_quad x (H0.LmaxOf x)
      have hxp_eq : ∀ d, (x : ℝ≥0∞) * price d = ((x : ℝ≥0∞) * ν) * ∑ l : Idx, varMark 0 (marksAt l d) := fun d => by
        rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
        calc (x : ℝ≥0∞) * price d = (x : ℝ≥0∞) * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * price d) := by
              rw [mul_comm ν, hS_mul_ν, one_mul]
          _ = _ := by ring
      have hxp2_eq : ∀ d, ((x : ℝ≥0∞) * price d) ^ 2 = ((x : ℝ≥0∞) * ν) ^ 2 * (∑ l : Idx, varMark 0 (marksAt l d)) ^ 2 := fun d => by
        rw [hxp_eq d, mul_pow]
      have hq2_le : (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ν) ^ 2 ≤ ENNReal.ofReal ((uHi * uHi / 6 : ℚ) : ℝ) := by
        rw [h6inv]
        calc ENNReal.ofReal (1 / 6) * ((x : ℝ≥0∞) * ν) ^ 2
            ≤ ENNReal.ofReal (1 / 6) * ENNReal.ofReal (uHi : ℝ) ^ 2 :=
              mul_le_mul_right (pow_le_pow_left' hxν_le 2) _
          _ = ENNReal.ofReal ((uHi * uHi / 6 : ℚ) : ℝ) := by
              rw [← ENNReal.ofReal_pow huHi_nn, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; ring
      calc cellExpect (envMu envE) c f
          ≤ cellExpect (envMu envE) c (fun d =>
              ((2 : ℝ≥0∞)⁻¹ * covA x (H0.LmaxOf x) + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν))) *
                ((x : ℝ≥0∞) * price d) + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * price d) ^ 2) := cellExpect_mono _ _ hpw
        _ = ((2 : ℝ≥0∞)⁻¹ * covA x (H0.LmaxOf x) + (6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ((1 - landing) * ν + ν))) *
              (((x : ℝ≥0∞) * ν) * cellExpect (envMu envE) c (fun d => ∑ l : Idx, varMark 0 (marksAt l d))) +
              ((6 : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ν) ^ 2) *
                cellExpect (envMu envE) c (fun d => (∑ l : Idx, varMark 0 (marksAt l d)) ^ 2) := by
            simp_rw [hxp2_eq, hxp_eq, ← mul_assoc ((6 : ℝ≥0∞)⁻¹)]
            rw [cellExpect_add, cellExpect_const_mul, cellExpect_const_mul, cellExpect_const_mul]
        _ ≤ ENNReal.ofReal ((covAQ / 2 + uHi * c1Q / 6 : ℚ) : ℝ) *
              (ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (m : ℝ)) +
              ENNReal.ofReal ((uHi * uHi / 6 : ℚ) : ℝ) * ENNReal.ofReal ((m * m + v : ℚ) : ℝ) :=
            add_le_add (mul_le_mul' hcoef_le (mul_le_mul' hxν_le hmean_bd)) (mul_le_mul' hq2_le hsq_bd)
        _ = ENNReal.ofReal (lin : ℝ) := by
            have hu2_nn : (0 : ℝ) ≤ ((uHi * uHi / 6 : ℚ) : ℝ) := by
              simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; positivity
            have hmv_nn : (0 : ℝ) ≤ ((m * m + v : ℚ) : ℝ) := by
              simp only [Rat.cast_add, Rat.cast_mul]; exact add_nonneg (mul_nonneg hm_nn hm_nn) hv_nn
            rw [← ENNReal.ofReal_mul huHi_nn, ← ENNReal.ofReal_mul hc_nn,
              ← ENNReal.ofReal_mul hu2_nn,
              ← ENNReal.ofReal_add (mul_nonneg hc_nn (mul_nonneg huHi_nn hm_nn)) (mul_nonneg hu2_nn hmv_nn)]
            congr 1; simp only [lin, Rat.cast_add, Rat.cast_mul]
    · rw [Rat.cast_one, ENNReal.ofReal_one]
      exact (cellExpect_mono _ _ hf_cap).trans (le_of_eq (cellExpect_const _ _ 1))
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  have hpois := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits iv.xHi) (binTilt_ge1 digestBits iv.xHi) (H0.wbarOf x) hwbar1 x envE.kMax (envMu envE) hμ_pos hf_mono hf_cap hpE.hpois_tail ht1
  have hdecomp := poisIID_cell_decomp (envMu envE) hf_symm envE.cells hpE.hcells_sum hpE.hcells_disj
  have hcells_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c f ≤
      ENNReal.ofReal (covCells : ℝ) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup defUCell]
    simp only [covCells, list_sum_range_eq_finset, Rat.cast_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (hcell_bd i (Finset.mem_range.1 hi)).1)]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Rat.cast_mul, ENNReal.ofReal_mul (env_cellP_nonneg hpE hi')]
    exact mul_le_mul' (hpE.hcellP_ge i hi') (hcell_bd i hi').2
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      ENNReal.ofReal (envE.restProb : ℝ) := by
    refine (poisIID_rest_le_const (envMu envE) hf_cap envE.cells hpE.hcells_sum hpE.hcells_disj).trans ?_
    rw [one_mul]; exact hpE.hrestProb
  have hcells_nn : (0 : ℝ) ≤ covCells := by
    simp only [covCells, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (hcell_bd i (Finset.mem_range.1 hi)).1
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * H0.wbarOf x).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw)
  have hbin_le : ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right (binExp_le hxlw hxlw_nn hxlw16) (by positivity)
  have hbin_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  have hstart_le : startVal (H0.wbarOf x) f x ≤
      ENNReal.ofReal (((covCells + envE.restProb) / (1 - envE.tail) + binE : ℚ) : ℝ) := by
    calc startVal (H0.wbarOf x) f x
        ≤ poisIID (envMu envE) (avgK f) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
            1 * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envE.kMax + 1)) := hpois
      _ ≤ ENNReal.ofReal ((covCells + envE.restProb : ℚ) : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
            ENNReal.ofReal (binE : ℝ) := by
          rw [one_mul]; refine add_le_add ?_ hbin_le
          rw [hdecomp, ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
          refine ENNReal.div_le_div_right ?_ _
          calc _ ≤ ENNReal.ofReal (covCells : ℝ) + ENNReal.ofReal (envE.restProb : ℝ) := add_le_add hcells_le hrest_le
            _ = ENNReal.ofReal ((covCells + envE.restProb : ℚ) : ℝ) := by
                rw [Rat.cast_add, ENNReal.ofReal_add hcells_nn (by exact_mod_cast hpE.hrestProb_nn)]
      _ = ENNReal.ofReal (((covCells + envE.restProb) / (1 - envE.tail) + binE : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_div_of_pos h1t_pos,
            ← ENNReal.ofReal_add (div_nonneg (by rw [Rat.cast_add]; exact add_nonneg hcells_nn (by exact_mod_cast hpE.hrestProb_nn)) h1t_pos.le) hbin_nn]
          congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
  calc (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (covFnW x (H0.LmaxOf x)) x)
      ≤ ((x : ℝ≥0∞) * ν) * ENNReal.ofReal (((covCells + envE.restProb) / (1 - envE.tail) + binE : ℚ) : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_right hstart_le _
    _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) := by
        rw [mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
        congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; simp only [covRat, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]; ring

/-- Lower bound on `wMinOf x` over an interval certificate (a step of `checkInterval_sound`). -/
theorem checkInterval_wMin_ge [Params] {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi)
    (hxS : (x : ℝ) < spaceReal) (h2xHi : 2 * iv.xHi < 2 ^ digestBits) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 10 64
    wMinArg < 16 → ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x → (0 : ℝ) ≤ pfLo →
    ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x := by
  intro S pfLo wMinArg wMinLo hwMin16 hpf_ge hpf_nn
  unfold wMinOf
  have h2x_le : 2 * x ≤ 2 * iv.xHi := by omega
  have hpf1 : probeFactor x ≤ 1 := by
    unfold probeFactor; rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 1 / (spaceReal - (x : ℝ)) := div_nonneg zero_le_one (by linarith)
    linarith
  have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
    have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
    have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
    push_cast at hR; linarith
  have hwArg_nn : (0 : ℚ) ≤ wMinArg := by
    refine div_nonneg (by positivity) ?_
    have : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := hden1
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1)
  have heUp : Real.exp (wMinArg : ℝ) ≤ (expUp wMinArg 10 64 : ℝ) :=
    exp_le_expUp wMinArg 10 64 hwArg_nn (by norm_num at hwMin16 ⊢; linarith)
  have hbase : Real.exp (-(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1))) ≤ (pfLo : ℝ) := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ 1 / ((S : ℝ) - (iv.xHi : ℝ)))
      ((div_lt_one (by linarith)).2 hden1)
    have heq : -(1 / ((S : ℝ) - (iv.xHi : ℝ))) / (1 - 1 / ((S : ℝ) - (iv.xHi : ℝ))) =
        -(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1)) := by
      field_simp [(by linarith : (S : ℝ) - (iv.xHi : ℝ) ≠ 0), (by linarith : (S : ℝ) - (iv.xHi : ℝ) - 1 ≠ 0)]
    rw [heq] at h1; simpa [pfLo] using h1
  calc ENNReal.ofReal (wMinLo : ℝ)
      ≤ ENNReal.ofReal ((pfLo : ℝ) ^ (2 * iv.xHi)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [wMinLo, Rat.cast_div, Rat.cast_one]
        calc 1 / (expUp wMinArg 10 64 : ℝ)
            ≤ 1 / Real.exp (wMinArg : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
          _ = Real.exp (-(wMinArg : ℝ)) := by rw [Real.exp_neg, one_div]
          _ = (Real.exp (-(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1)))) ^ (2 * iv.xHi) := by
              rw [← Real.exp_nat_mul]; congr 1
              simp only [wMinArg, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
              push_cast; ring
          _ ≤ (pfLo : ℝ) ^ (2 * iv.xHi) := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
    _ = ENNReal.ofReal (pfLo : ℝ) ^ (2 * iv.xHi) := ENNReal.ofReal_pow hpf_nn _
    _ ≤ probeFactor x ^ (2 * iv.xHi) := pow_le_pow_left' hpf_ge _
    _ ≤ probeFactor x ^ (2 * x) := pow_le_pow_of_le_one bot_le hpf1 h2x_le

/-- Lower bound on `ccStep ^ x` over an interval certificate (a step of `checkInterval_sound`). -/
theorem checkInterval_cc_ge [Params] {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits)
    {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo : ℚ := 1 / expUp ccArg 10 64
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) → ccArg < 16 →
    ENNReal.ofReal (ccLo : ℝ) ≤ ccStep ^ x := by
  intro S ccArg ccLo hS_pos hνR hccArg16
  have hcc_le1 : ccStep ≤ 1 := tsub_le_self
  have hcc_base : ENNReal.ofReal (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ≤ ccStep := by
    unfold ccStep
    rw [hνR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((numChains + 1 : ℕ) : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : numChains + 1 ≤ v + 1)
    have : ((numChains + 1 : ℕ) : ℝ) * (1 / (S : ℝ)) ≤ ((v + 1 : ℕ) : ℝ) / (S : ℝ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right this hS_pos.le
    linarith
  have hv_ltS : ((v + 1 : ℕ) : ℝ) < (S : ℝ) := by unfold S; exact_mod_cast hvS
  have hSv_pos : (0 : ℝ) < (S : ℝ) - ((v + 1 : ℕ) : ℝ) := by linarith
  have hccArg_nn : (0 : ℚ) ≤ ccArg :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by exact_mod_cast hSv_pos.le)
  have heUp : Real.exp (ccArg : ℝ) ≤ (expUp ccArg 10 64 : ℝ) :=
    exp_le_expUp ccArg 10 64 hccArg_nn (by norm_num at hccArg16 ⊢; linarith)
  have hbase : Real.exp (-(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ)))) ≤ 1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ) := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (S : ℝ))
      ((div_lt_one hS_pos).2 hv_ltS)
    have heq : -(((v + 1 : ℕ) : ℝ) / (S : ℝ)) / (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) =
        -(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ))) := by
      field_simp [hS_pos.ne', hSv_pos.ne']
    rwa [heq] at h1
  calc ENNReal.ofReal (ccLo : ℝ)
      ≤ ENNReal.ofReal ((1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [ccLo, Rat.cast_div, Rat.cast_one]
        calc 1 / (expUp ccArg 10 64 : ℝ)
            ≤ 1 / Real.exp (ccArg : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
          _ = Real.exp (-(ccArg : ℝ)) := by rw [Real.exp_neg, one_div]
          _ = (Real.exp (-(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ))))) ^ iv.xHi := by
              rw [← Real.exp_nat_mul]; congr 1
              simp only [ccArg, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]; ring
          _ ≤ (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
    _ = ENNReal.ofReal (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi :=
        ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one hS_pos]; exact hv_ltS.le) _
    _ ≤ ccStep ^ iv.xHi := pow_le_pow_left' hcc_base _
    _ ≤ ccStep ^ x := pow_le_pow_of_le_one bot_le hcc_le1 hxHi

/-- Rational final level of a `staircaseVal` chain. -/
def stairEndQ (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) (prev : ℚ) : List ℕ → ℚ
  | [] => prev
  | j :: rest =>
      let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) jDel 64
      stairEndQ uHi1 jDel deltaCands (if prev ≤ expF then expF else prev) rest

/-- Rational bad-probability penalty sum complementary to `staircaseVal`. -/
def stairBadQ (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) (prev : ℚ) : List ℕ → ℚ
  | [] => 0
  | j :: rest =>
      let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) jDel 64
      let step := if prev ≤ expF then expF - prev else 0
      let bad := if dc.pCut.val ≤ 1 then dc.pCut.val else 1
      step * bad + stairBadQ uHi1 jDel deltaCands (if prev ≤ expF then expF else prev) rest

theorem staircaseVal_nonneg (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) :
    ∀ (prev : ℚ) (js : List ℕ), 0 ≤ staircaseVal uHi1 jDel deltaCands prev js
  | _, [] => le_rfl
  | prev, j :: rest => by
      simp only [staircaseVal]
      have hstep : 0 ≤ (if prev ≤ 1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64
          then 1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64 - prev else 0) := by
        split_ifs with h <;> linarith
      have hkeep : 0 ≤ (if (deltaCands.getD j ⟨0, 0, defChernoff⟩).pCut.val ≤ 1
          then 1 - (deltaCands.getD j ⟨0, 0, defChernoff⟩).pCut.val else 0) := by
        split_ifs with h <;> linarith
      exact add_nonneg (mul_nonneg hstep hkeep) (staircaseVal_nonneg uHi1 jDel deltaCands _ rest)

theorem stairBadQ_nonneg (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) :
    ∀ (prev : ℚ) (js : List ℕ),
      (∀ j ∈ js, 0 ≤ (deltaCands.getD j ⟨0, 0, defChernoff⟩).pCut.val) →
      0 ≤ stairBadQ uHi1 jDel deltaCands prev js
  | _, [], _ => le_rfl
  | prev, j :: rest, hnn => by
      simp only [stairBadQ]
      have hstep : 0 ≤ (if prev ≤ 1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64
          then 1 - 1 / expLow (uHi1 * (1561 * (deltaCands.getD j ⟨0, 0, defChernoff⟩).rEff)) jDel 64 - prev else 0) := by
        split_ifs with h <;> linarith
      have hbad : 0 ≤ (if (deltaCands.getD j ⟨0, 0, defChernoff⟩).pCut.val ≤ 1
          then (deltaCands.getD j ⟨0, 0, defChernoff⟩).pCut.val else 1) := by
        split_ifs with h
        · exact hnn j (List.mem_cons_self ..)
        · norm_num
      exact add_nonneg (mul_nonneg hstep hbad)
        (stairBadQ_nonneg uHi1 jDel deltaCands _ rest fun j' hj' => hnn j' (List.mem_cons_of_mem _ hj'))

theorem staircaseVal_add_stairBadQ (uHi1 : ℚ) (jDel : ℕ) (deltaCands : List DeltaCandCert) :
    ∀ (prev : ℚ) (js : List ℕ),
      staircaseVal uHi1 jDel deltaCands prev js + stairBadQ uHi1 jDel deltaCands prev js =
        stairEndQ uHi1 jDel deltaCands prev js - prev
  | prev, [] => by simp [staircaseVal, stairBadQ, stairEndQ]
  | prev, j :: rest => by
      simp only [staircaseVal, stairBadQ, stairEndQ]
      set dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      set expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) jDel 64
      set next := if prev ≤ expF then expF else prev
      have hih := staircaseVal_add_stairBadQ uHi1 jDel deltaCands next rest
      have hkb : (if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0) + (if dc.pCut.val ≤ 1 then dc.pCut.val else 1) = 1 := by
        split_ifs <;> ring
      have hstep : (if prev ≤ expF then expF - prev else 0) = next - prev := by
        dsimp only [next]; split_ifs <;> ring
      calc ((if prev ≤ expF then expF - prev else 0) * (if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0) +
              staircaseVal uHi1 jDel deltaCands next rest) +
            ((if prev ≤ expF then expF - prev else 0) * (if dc.pCut.val ≤ 1 then dc.pCut.val else 1) +
              stairBadQ uHi1 jDel deltaCands next rest)
          = (if prev ≤ expF then expF - prev else 0) *
              ((if dc.pCut.val ≤ 1 then 1 - dc.pCut.val else 0) + (if dc.pCut.val ≤ 1 then dc.pCut.val else 1)) +
            (staircaseVal uHi1 jDel deltaCands next rest + stairBadQ uHi1 jDel deltaCands next rest) := by ring
        _ = (next - prev) * 1 + (stairEndQ uHi1 jDel deltaCands next rest - next) := by rw [hkb, hstep, hih]
        _ = stairEndQ uHi1 jDel deltaCands next rest - prev := by ring

/-- The Poissonized lower bound on `bellmanDelta` over the cells of `envD` via staircase cuts (a step of `checkInterval_sound`). -/
theorem checkInterval_poisDelta_ge [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) (hnb : neighborBound + 1 = 1561)
    {envD : PoisEnvCert} (hpD : PoisEnvProps envD) {deltaCands : List DeltaCandCert}
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert} {x : ℕ} (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi) (hxLo2 : 2 ≤ iv.xLo) (hx1 : 1 ≤ x)
    (hxS : (x : ℝ) < spaceReal) (hbHi0 : 0 ≤ iv.bHi) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let sCap : ℚ := iv.rCap * iv.bHi
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * uHi1))
    let B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
    let s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) →
    2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) → B_min ≤ budget 0 x →
    (iv.candChoices.length = envD.cells.length ∧
      ((List.range envD.cells.length).all fun i =>
        (iv.candChoices.getD i []).all fun j =>
          let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
          decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap)) = true) →
    (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 := by
  intro S sCap uHi1 dlbPois dlbPosRat B_min s_cap hS_pos hνR h2xν_eq hB_le_bud hokCands
  rcases hokCands with ⟨hclen, hcall⟩
  have hdecompD := poisIID_cell_decomp (envMu envD)
    (indexSymm_of_price_pair fun P _ => bellmanDelta s_cap B_min x P ((forsTrees : ℝ≥0∞) * P)) envD.cells hpD.hcells_sum hpD.hcells_disj
  refine le_trans ?_ (le_self_add.trans hdecompD.symm.le)
  rw [sum_toFinset_of_nodup envD.cells hpD.hcells_nodup defUCell]
  have hterm_nn : ∀ i ∈ Finset.range envD.cells.length,
      (0 : ℝ) ≤ ((envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i []) : ℚ) : ℝ) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
    exact mul_nonneg (mul_nonneg (by exact_mod_cast hpD.hcellPLo_nn i hi')
      (div_nonneg (by exact_mod_cast hbHi0) (by norm_num)))
      (by exact_mod_cast staircaseVal_nonneg uHi1 iv.jDel deltaCands 0 _)
  have hdlbPois_nn : (0 : ℝ) ≤ dlbPois := by
    simp only [dlbPois, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg hterm_nn
  set scaleR : ℝ := ((x - 1 : ℕ) : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ)
  have hscale_nn : 0 ≤ scaleR := by positivity
  have hfac_eq : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      ENNReal.ofReal scaleR * ENNReal.ofReal (dlbPois : ℝ) := by
    rw [h2xν_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hscale_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxHi1_pos : (0 : ℝ) < ((iv.xHi - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < iv.xHi - 1)
    have hratio : ((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ) ≤ ((x - 1 : ℕ) : ℝ) / (x : ℝ) := by
      rw [div_le_div_iff₀ hxLo_pos hx_pos]
      have h1 : ((iv.xLo - 1 : ℕ) : ℝ) = (iv.xLo : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hleR : (iv.xLo : ℝ) ≤ x := by exact_mod_cast hxLo
      rw [h1, h2]
      have hL : ((iv.xLo : ℝ) - 1) * (x : ℝ) = (iv.xLo : ℝ) * (x : ℝ) - (x : ℝ) := by ring
      have hR : ((x : ℝ) - 1) * (iv.xLo : ℝ) = (iv.xLo : ℝ) * (x : ℝ) - (iv.xLo : ℝ) := by ring
      linarith
    have halg : (2 * (x : ℝ) / (S : ℝ)) * ((((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) *
        ((dlbPois : ℝ) / (2 * (((iv.xHi - 1 : ℕ) : ℝ) / (S : ℝ))))) =
        (((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) * (x : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) * (dlbPois : ℝ) := by
      field_simp [hS_pos.ne', hxLo_pos.ne', hxHi1_pos.ne']
    simp only [dlbPosRat, uHi1, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    rw [halg]
    have hstep : (((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) * (x : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by
      have := (le_div_iff₀ hx_pos).1 hratio; linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hstep hxHi1_pos.le) hdlbPois_nn
  refine hfac_eq.trans ?_
  simp only [dlbPois, list_sum_range_eq_finset, Rat.cast_sum]
  rw [ENNReal.ofReal_sum_of_nonneg hterm_nn, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  set c := envD.cells.getD i defUCell
  set js := iv.candChoices.getD i []
  have hjs_ok : ∀ j ∈ js,
      let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
      j < deltaCands.length ∧ dc.cellIdx = i ∧ dc.rEff ≤ iv.rCap := by
    have hci := list_all_range_iff.1 hcall i hi'
    rw [List.all_eq_true] at hci
    intro j hj
    have h := hci j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  set M0 : ℝ≥0∞ := B_min / ((neighborBound + 1 : ℕ) : ℝ≥0∞)
  have hM0_eq : M0 = ENNReal.ofReal ((iv.bHi / 1561 : ℚ) : ℝ) := by
    dsimp only [M0, B_min]; rw [hnb, Rat.cast_div, Rat.cast_ofNat, ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; norm_num
  have hM0_nt : M0 ≠ ⊤ := by rw [hM0_eq]; exact ENNReal.ofReal_ne_top
  -- Build per-step levels and prove staircase expectation bound!
  let defDC : DeltaCandCert := ⟨0, 0, defChernoff⟩
  let levels : Multiset View → List ℕ → List (Prop × ℝ≥0∞) := fun d ks =>
    ks.map fun j =>
      let dc := deltaCands.getD j defDC
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) iv.jDel 64
      (2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d, ENNReal.ofReal (scaleR * (expF : ℝ)))
  have hcand_props : ∀ j ∈ js,
      let dc := deltaCands.getD j defDC
      let expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) iv.jDel 64
      (0 : ℚ) ≤ dc.pCut.val ∧ (0 : ℝ) ≤ (expF : ℝ) ∧
      cellExpect (envMu envD) c (fun d => if 2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d then 1 else 0) ≤
        ENNReal.ofReal ((if dc.pCut.val ≤ 1 then dc.pCut.val else 1 : ℚ) : ℝ) ∧
      ∀ d, ¬(2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d) →
        M0 * ENNReal.ofReal (scaleR * (expF : ℝ)) ≤
          bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) := by
    intro j hj
    have ⟨hjlt, hjcell, hjrcap⟩ := hjs_ok j hj
    set dc := deltaCands.getD j defDC
    have hdc_mem : dc ∈ deltaCands := by
      rw [show dc = deltaCands[j]'hjlt from List.getD_eq_getElem _ _ hjlt]
      exact List.getElem_mem hjlt
    have ⟨_, hrLo, hrHi, hr1561, hpCut0, htermCut, hstep_bd⟩ :=
      checkDeltaCand_sound hHD hk4 hb32 hnb hpD dc (hdeltaCands dc hdc_mem)
    have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
    set argQ : ℚ := uHi1 * (1561 * dc.rEff)
    set expFHiQ : ℚ := 1 - 1 / expLow argQ iv.jDel 64
    have harg_nn : (0 : ℚ) ≤ argQ :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold S; positivity)) (mul_nonneg (by norm_num) hr_nn)
    have he1 : (1 : ℝ) ≤ (expLow argQ iv.jDel 64 : ℝ) := by exact_mod_cast one_le_expLow argQ iv.jDel 64 harg_nn
    have he2 : (expLow argQ iv.jDel 64 : ℝ) ≤ Real.exp (argQ : ℝ) := expLow_le argQ iv.jDel 64 harg_nn
    have hexpFHi_nn : (0 : ℝ) ≤ expFHiQ := by
      simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
      have : 1 / (expLow argQ iv.jDel 64 : ℝ) ≤ 1 := (div_le_one (by linarith)).2 he1
      linarith
    have hexpFHi_le1 : (expFHiQ : ℝ) ≤ 1 := by
      simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
      have : 0 ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := div_nonneg zero_le_one (by linarith)
      linarith
    have hcut_cap : cellExpect (envMu envD) c (fun d => if 2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d then 1 else 0) ≤
        ENNReal.ofReal ((if dc.pCut.val ≤ 1 then dc.pCut.val else 1 : ℚ) : ℝ) := by
      split_ifs with hle1
      · simpa [c, hjcell] using htermCut
      · rw [Rat.cast_one, ENNReal.ofReal_one]
        exact (cellExpect_mono _ c fun d => by split_ifs <;> norm_num).trans (le_of_eq (cellExpect_const _ c 1))
    refine ⟨hpCut0, hexpFHi_nn, hcut_cap, fun d hgood => ?_⟩
    have hexpFx_le1 : ENNReal.ofReal (scaleR * (expFHiQ : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      have hle1 : scaleR ≤ 1 :=
        (div_le_one (by exact_mod_cast (by omega : 0 < iv.xHi - 1))).2 (by exact_mod_cast (by omega : x - 1 ≤ iv.xHi - 1))
      exact (mul_le_mul_of_nonneg_right hle1 hexpFHi_nn).trans (by linarith)
    have hexpFx_le_pow : ENNReal.ofReal (scaleR * (expFHiQ : ℝ)) ≤
        1 - (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (dc.rEff : ℝ) * ν)) ^ (x - 1) := by
      set α : ℝ := ((1561 * dc.rEff : ℚ) : ℝ) / (S : ℝ)
      have hα0 : 0 ≤ α := div_nonneg (by rw [Rat.cast_mul, Rat.cast_ofNat]; exact mul_nonneg (by norm_num) (by exact_mod_cast hr_nn)) hS_pos.le
      have hα1 : α ≤ 1 := (div_le_one hS_pos).2 (by unfold S; exact_mod_cast hr1561)
      have hR_eq : 1 - (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (dc.rEff : ℝ) * ν)) ^ (x - 1) =
          ENNReal.ofReal (1 - (1 - α) ^ (x - 1)) := by
        rw [hnb, hνR, show ((1561 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 1561 by norm_num,
          ← ENNReal.ofReal_mul (by exact_mod_cast hr_nn), ← ENNReal.ofReal_mul (by norm_num),
          show (1561 : ℝ) * ((dc.rEff : ℝ) * (1 / (S : ℝ))) = α by simp only [α, Rat.cast_mul, Rat.cast_ofNat]; ring,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα0,
          ← ENNReal.ofReal_pow (by linarith),
          ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) _)]
      rw [hR_eq]; refine ENNReal.ofReal_le_ofReal ?_
      have hanti := one_sub_pow_div_anti hα0 hα1 (by omega : 1 ≤ x - 1) (by omega : x - 1 ≤ iv.xHi - 1)
      have hhi_exp : (expFHiQ : ℝ) ≤ 1 - (1 - α) ^ (iv.xHi - 1) := by
        have hpow : (1 - α) ^ (iv.xHi - 1) ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := by
          have h1 : 1 - α ≤ Real.exp (-α) := by have := Real.add_one_le_exp (-α); linarith
          calc (1 - α) ^ (iv.xHi - 1) ≤ (Real.exp (-α)) ^ (iv.xHi - 1) := pow_le_pow_left₀ (by linarith) h1 _
            _ = Real.exp (-((iv.xHi - 1 : ℕ) : ℝ) * α) := by rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-(argQ : ℝ)) := by
                congr 1; simp only [argQ, uHi1, α, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring
            _ = 1 / Real.exp (argQ : ℝ) := by rw [Real.exp_neg, one_div]
            _ ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := one_div_le_one_div_of_le (by linarith) he2
        simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]; linarith
      have hx1_pos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - 1)
      have hxHi1_pos : (0 : ℝ) < ((iv.xHi - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < iv.xHi - 1)
      have hdiv_le : (expFHiQ : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) ≤ (1 - (1 - α) ^ (x - 1)) / ((x - 1 : ℕ) : ℝ) :=
        (div_le_div_of_nonneg_right hhi_exp hxHi1_pos.le).trans hanti
      rw [le_div_iff₀ hx1_pos] at hdiv_le
      have heq : scaleR * (expFHiQ : ℝ) = (expFHiQ : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) * ((x - 1 : ℕ) : ℝ) := by
        dsimp only [scaleR]; ring
      linarith
    have hrcap : ENNReal.ofReal (dc.rEff : ℝ) * B_min ≤ s_cap := by
      rw [← ENNReal.ofReal_mul (by exact_mod_cast hr_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [sCap, Rat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjrcap) (by exact_mod_cast hbHi0)
    exact hstep_bd d hx1 hxS hB_le_bud hrcap hexpFx_le1 hexpFx_le_pow hgood
  have hstairEnd_eq : ∀ (d : Multiset View) (ks : List ℕ), (∀ j ∈ ks, j ∈ js) → ∀ prev : ℚ, (0 : ℝ) ≤ prev →
      stairEnd (ENNReal.ofReal (scaleR * (prev : ℝ))) (levels d ks) =
        ENNReal.ofReal (scaleR * (stairEndQ uHi1 iv.jDel deltaCands prev ks : ℝ)) := by
    intro d ks; induction ks with
    | nil => intro _ _ _; rfl
    | cons j rest ih =>
        intro hsub prev hprev
        simp only [levels, List.map_cons, stairEnd, stairEndQ]
        set dc := deltaCands.getD j defDC
        set expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) iv.jDel 64
        have hexp_nn : (0 : ℝ) ≤ (expF : ℝ) := (hcand_props j (hsub j (List.mem_cons_self ..))).2.1
        have hmax_eq : max (ENNReal.ofReal (scaleR * (prev : ℝ))) (ENNReal.ofReal (scaleR * (expF : ℝ))) =
            ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF else prev : ℚ) : ℝ)) := by
          split_ifs with hle
          · exact max_eq_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hscale_nn))
          · exact max_eq_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hle)) hscale_nn))
        have hnext_nn : (0 : ℝ) ≤ ((if prev ≤ expF then expF else prev : ℚ) : ℝ) := by
          split_ifs <;> assumption
        rw [hmax_eq]
        exact ih (fun j' hj' => hsub j' (List.mem_cons_of_mem _ hj')) _ hnext_nn
  have hstairSum_le : ∀ (ks : List ℕ), (∀ j ∈ ks, j ∈ js) → ∀ prev : ℚ, (0 : ℝ) ≤ prev →
      cellExpect (envMu envD) c (fun d => stairSum (ENNReal.ofReal (scaleR * (prev : ℝ))) (levels d ks)) ≤
        ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands prev ks : ℝ)) := by
    intro ks; induction ks with
    | nil =>
        intro _ _ _
        simp only [levels, List.map_nil, stairSum, stairBadQ, Rat.cast_zero, mul_zero, ENNReal.ofReal_zero]
        exact le_of_eq (cellExpect_const _ c 0)
    | cons j rest ih =>
        intro hsub prev hprev
        set dc := deltaCands.getD j defDC
        set expF := 1 - 1 / expLow (uHi1 * (1561 * dc.rEff)) iv.jDel 64
        have ⟨_, hexp_nn, hcut_cap, _⟩ := hcand_props j (hsub j (List.mem_cons_self ..))
        have hmax_eq : max (ENNReal.ofReal (scaleR * (prev : ℝ))) (ENNReal.ofReal (scaleR * (expF : ℝ))) =
            ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF else prev : ℚ) : ℝ)) := by
          split_ifs with hle
          · exact max_eq_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hscale_nn))
          · exact max_eq_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hle)) hscale_nn))
        have hsub_eq : ENNReal.ofReal (scaleR * (expF : ℝ)) - ENNReal.ofReal (scaleR * (prev : ℝ)) =
            ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF - prev else 0 : ℚ) : ℝ)) := by
          split_ifs with hle
          · rw [← ENNReal.ofReal_sub _ (mul_nonneg hscale_nn hprev)]
            congr 1; simp only [Rat.cast_sub]; ring
          · rw [Rat.cast_zero, mul_zero, ENNReal.ofReal_zero, tsub_eq_zero_iff_le]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hle)) hscale_nn)
        have hnext_nn : (0 : ℝ) ≤ ((if prev ≤ expF then expF else prev : ℚ) : ℝ) := by split_ifs <;> assumption
        have hstep_nn : (0 : ℝ) ≤ ((if prev ≤ expF then expF - prev else 0 : ℚ) : ℝ) := by
          split_ifs with hle
          · rw [Rat.cast_sub]; exact sub_nonneg.2 (by exact_mod_cast hle)
          · simp
        have hbad_nn : (0 : ℝ) ≤ ((if dc.pCut.val ≤ 1 then dc.pCut.val else 1 : ℚ) : ℝ) := by
          split_ifs
          · exact_mod_cast (hcand_props j (hsub j (List.mem_cons_self ..))).1
          · norm_num
        have hrest_nn : (0 : ℝ) ≤ (stairBadQ uHi1 iv.jDel deltaCands (if prev ≤ expF then expF else prev) rest : ℝ) := by
          exact_mod_cast stairBadQ_nonneg uHi1 iv.jDel deltaCands _ rest fun j' hj' =>
            (hcand_props j' (hsub j' (List.mem_cons_of_mem _ hj'))).1
        have hih := ih (fun j' hj' => hsub j' (List.mem_cons_of_mem _ hj')) _ hnext_nn
        simp only [levels, List.map_cons, stairSum, stairBadQ]
        rw [cellExpect_add, cellExpect_const_mul, hsub_eq, hmax_eq]
        calc ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF - prev else 0 : ℚ) : ℝ)) *
              cellExpect (envMu envD) c (fun d => if 2 * ν - ENNReal.ofReal (dc.rEff : ℝ) * ν < price d then 1 else 0) +
              cellExpect (envMu envD) c (fun d => stairSum (ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF else prev : ℚ) : ℝ))) (levels d rest))
            ≤ ENNReal.ofReal (scaleR * ((if prev ≤ expF then expF - prev else 0 : ℚ) : ℝ)) *
                ENNReal.ofReal ((if dc.pCut.val ≤ 1 then dc.pCut.val else 1 : ℚ) : ℝ) +
              ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands (if prev ≤ expF then expF else prev) rest : ℝ)) :=
              add_le_add (mul_le_mul_right hcut_cap _) hih
          _ = ENNReal.ofReal (scaleR * (((if prev ≤ expF then expF - prev else 0) * (if dc.pCut.val ≤ 1 then dc.pCut.val else 1) +
                stairBadQ uHi1 iv.jDel deltaCands (if prev ≤ expF then expF else prev) rest : ℚ) : ℝ)) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg hscale_nn hstep_nn),
                ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hscale_nn hstep_nn) hbad_nn) (mul_nonneg hscale_nn hrest_nn)]
              congr 1; simp only [Rat.cast_add, Rat.cast_mul]; ring
  have hcell_bd : M0 * ENNReal.ofReal (scaleR * (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ)) ≤
      cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) := by
    have hpw : ∀ d : Multiset View,
        M0 * ENNReal.ofReal (scaleR * (stairEndQ uHi1 iv.jDel deltaCands 0 js : ℝ)) ≤
          bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) +
            M0 * stairSum 0 (levels d js) := fun d => by
      have hst := stairEnd_le_add_stairSum M0 (bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 (levels d js) (by
        intro p hp hnbad
        simp only [levels, List.mem_map] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact (hcand_props j hj).2.2.2 d hnbad)
      have h0eq : (0 : ℝ≥0∞) = ENNReal.ofReal (scaleR * ((0 : ℚ) : ℝ)) := by simp
      rw [mul_zero, max_eq_right zero_le] at hst
      conv_lhs at hst => rw [h0eq, hstairEnd_eq d js (fun _ h => h) 0 (by simp)]
      exact hst
    have hexp_st := (cellExpect_const (envMu envD) c (M0 * ENNReal.ofReal (scaleR * (stairEndQ uHi1 iv.jDel deltaCands 0 js : ℝ)))).symm.trans_le
      ((cellExpect_mono (envMu envD) c hpw).trans (le_of_eq (by rw [cellExpect_add, cellExpect_const_mul])))
    have hsum_st := hstairSum_le js (fun _ h => h) 0 (by simp)
    have h0eq : (0 : ℝ≥0∞) = ENNReal.ofReal (scaleR * ((0 : ℚ) : ℝ)) := by simp
    rw [← h0eq] at hsum_st
    have htel : ENNReal.ofReal (scaleR * (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ)) +
        ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ)) =
        ENNReal.ofReal (scaleR * (stairEndQ uHi1 iv.jDel deltaCands 0 js : ℝ)) := by
      have hsc_nn : (0 : ℝ) ≤ (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ) := by
        exact_mod_cast staircaseVal_nonneg uHi1 iv.jDel deltaCands 0 js
      have hsb_nn : (0 : ℝ) ≤ (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ) := by
        exact_mod_cast stairBadQ_nonneg uHi1 iv.jDel deltaCands 0 js fun j hj => (hcand_props j hj).1
      rw [← ENNReal.ofReal_add (mul_nonneg hscale_nn hsc_nn) (mul_nonneg hscale_nn hsb_nn)]
      congr 1
      have hq := staircaseVal_add_stairBadQ uHi1 iv.jDel deltaCands 0 js
      have hqR : (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ) + (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ) =
          (stairEndQ uHi1 iv.jDel deltaCands 0 js : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hq
        simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_zero, sub_zero] at this
        exact this
      rw [← mul_add, hqR]
    have hfin : M0 * ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top hM0_nt ENNReal.ofReal_ne_top
    have htot : M0 * ENNReal.ofReal (scaleR * (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ)) +
        M0 * ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ)) ≤
        cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) +
          M0 * ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ)) := by
      calc _ = M0 * (ENNReal.ofReal (scaleR * (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ)) +
                ENNReal.ofReal (scaleR * (stairBadQ uHi1 iv.jDel deltaCands 0 js : ℝ))) := (mul_add _ _ _).symm
        _ = M0 * ENNReal.ofReal (scaleR * (stairEndQ uHi1 iv.jDel deltaCands 0 js : ℝ)) := by rw [htel]
        _ ≤ cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) +
              M0 * cellExpect (envMu envD) c (fun d => stairSum 0 (levels d js)) := hexp_st
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hsum_st M0)
    exact (ENNReal.add_le_add_iff_right hfin).1 htot
  calc ENNReal.ofReal scaleR * ENNReal.ofReal ((envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
          staircaseVal uHi1 iv.jDel deltaCands 0 js : ℚ) : ℝ)
      = ENNReal.ofReal (envD.cellPLo.getD i 0 : ℝ) * (M0 * ENNReal.ofReal (scaleR * (staircaseVal uHi1 iv.jDel deltaCands 0 js : ℝ))) := by
        have hbdiv_nn : (0 : ℝ) ≤ ((iv.bHi / 1561 : ℚ) : ℝ) := by
          rw [Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg (by exact_mod_cast hbHi0) (by norm_num)
        rw [hM0_eq, ← ENNReal.ofReal_mul hscale_nn,
          ← ENNReal.ofReal_mul hbdiv_nn,
          ← ENNReal.ofReal_mul (by exact_mod_cast hpD.hcellPLo_nn i hi')]
        congr 1; simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring
    _ ≤ cellProb (envMu envD) c *
          cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) :=
        mul_le_mul' (hpD.hcellPLo_le i hi') hcell_bd

/-- `startVal` of `bellmanUFn` plus the Poissonized `bellmanDelta` credit is at most the loss and excess terms
(a step of `checkInterval_sound`). -/
theorem checkInterval_startBellman_add [Params] {envD : PoisEnvCert} (hpD : PoisEnvProps envD)
    {iv : IntervalCert} {x : ℕ} (hxS : (x : ℝ) < spaceReal) (hwbar1 : H0.wbarOf x ≤ 1)
    {s_cap B_min Dcap : ℝ≥0∞} {dcap sCap binD dlbPosRat lossRat excRat : ℚ}
    (hDcap_le : ∀ d, bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) ≤ Dcap) (hDcap_nt : Dcap ≠ ⊤)
    (hdcap_nn : (0 : ℝ) ≤ dcap) (hsCap_nn : (0 : ℝ) ≤ sCap) (h1tD_pos : (0 : ℝ) < 1 - (envD.tail : ℝ))
    (hbinD_nn : (0 : ℝ) ≤ binD)
    (hbinD_le : ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)) ≤
      ENNReal.ofReal (binD : ℝ))
    (hμD_pos : (0 : ℝ≥0) < envMu envD) (htD1 : ENNReal.ofReal (envD.tail : ℝ) < 1)
    (hdcap_sub_mono : Monotone' (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)))
    (hpoisDelta_ge : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0)
    (hpois_sub : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 = Dcap)
    (hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ))
    (hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    Dcap ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ) → 0 ≤ dlbRat →
    startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
  intro S uLo dcapRatHi dlbRat hDcap_rat hdlb0
  have hfun := funext (bellmanUFn_add_cap hxS hDcap_le)
  have h1 : startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + Dcap =
      (1 - budget 0 x) + startVal (H0.wbarOf x) (excFn x) x +
        startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) x := by
    conv_lhs => rw [← startVal_const (H0.wbarOf x) hwbar1 Dcap x]
    rw [← startVal_add, hfun, startVal_add, startVal_add, startVal_const (H0.wbarOf x) hwbar1 (1 - budget 0 x) x]
  have hsub_le : startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) x +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤ Dcap := by
    have hdcapRat_nn : (0 : ℝ) ≤ dcapRatHi := by
      dsimp only [dcapRatHi]; split_ifs
      · rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; exact div_nonneg hdcap_nn (by unfold uLo S; positivity)
      · rw [Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg hsCap_nn (by norm_num)
    have hdlbPos_nn : (0 : ℝ) ≤ dlbPosRat := by
      by_contra hlt; push Not at hlt
      have h0 : (0 : ℝ) ≤ dlbRat := by exact_mod_cast hdlb0
      dsimp only [dlbRat] at h0
      split_ifs at h0
      · simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one] at h0
        have hpen_nn : 0 ≤ (dcapRatHi : ℝ) * ((envD.tail : ℝ) / (1 - (envD.tail : ℝ)) + (binD : ℝ)) :=
          mul_nonneg hdcapRat_nn (add_nonneg (div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn)
        have : (dlbPosRat : ℝ) / (1 - (envD.tail : ℝ)) < 0 := div_neg_of_neg_of_pos hlt h1tD_pos
        linarith
      · simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add] at h0
        have hpen_nn : 0 ≤ (dcapRatHi : ℝ) * ((envD.tail : ℝ) + (binD : ℝ)) :=
          mul_nonneg hdcapRat_nn (add_nonneg (by exact_mod_cast hpD.htail_pos.le) hbinD_nn)
        linarith
    cases hmul : iv.useMulDelta
    · -- Additive Poissonization
      have hpa := startVal_le_poisIID_mono_add_tilt (binTilt digestBits iv.xHi) (binTilt_ge1 digestBits iv.xHi) (H0.wbarOf x) hwbar1 x envD.kMax (envMu envD) hμD_pos
        hdcap_sub_mono (fun _ => tsub_le_self) hpD.hpois_tail
      have hdlb_add : ENNReal.ofReal (dlbRat : ℝ) +
          ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) = ENNReal.ofReal (dlbPosRat : ℝ) := by
        rw [← ENNReal.ofReal_add (by exact_mod_cast hdlb0) (by
          simp only [Rat.cast_mul, Rat.cast_add]
          exact mul_nonneg hdcapRat_nn (add_nonneg (by exact_mod_cast hpD.htail_pos.le) hbinD_nn))]
        congr 1; simp only [dlbRat, hmul, Bool.false_eq_true, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, Rat.cast_add]; ring
      have hpen_le : Dcap * ENNReal.ofReal (envD.tail : ℝ) +
          Dcap * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) := by
        calc _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (envD.tail : ℝ) +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (binD : ℝ) :=
            add_le_add (mul_le_mul_left hDcap_rat _) (mul_le_mul' hDcap_rat hbinD_le)
          _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dcapRatHi : ℝ) * (ENNReal.ofReal (envD.tail : ℝ) + ENNReal.ofReal (binD : ℝ))) := by ring
          _ = _ := by
              rw [← ENNReal.ofReal_add (by exact_mod_cast hpD.htail_pos.le) hbinD_nn,
                ← ENNReal.ofReal_mul hdcapRat_nn]
              congr 2; simp only [Rat.cast_mul, Rat.cast_add]
      calc startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) x +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)
          ≤ (poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
              (Dcap * ENNReal.ofReal (envD.tail : ℝ) +
                Dcap * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)))) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by
            refine add_le_add (hpa.trans (le_of_eq (by ring))) le_rfl
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) +
                (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) := by
            rw [add_assoc]; exact add_le_add le_rfl (add_le_add hpen_le le_rfl)
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) := by
            rw [← mul_add, add_comm (ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ)), hdlb_add]
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
              poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 :=
            add_le_add le_rfl hpoisDelta_ge
        _ = Dcap := hpois_sub
    · -- Multiplicative Poissonization
      have hpm := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits iv.xHi) (binTilt_ge1 digestBits iv.xHi) (H0.wbarOf x) hwbar1 x envD.kMax (envMu envD) hμD_pos
        hdcap_sub_mono (fun _ => tsub_le_self) hpD.hpois_tail htD1
      have h1tD_eq : 1 - ENNReal.ofReal (envD.tail : ℝ) = ENNReal.ofReal (1 - (envD.tail : ℝ)) := by
        rw [ENNReal.ofReal_sub 1 (by exact_mod_cast hpD.htail_pos.le), ENNReal.ofReal_one]
      have h1tD_posE : ENNReal.ofReal (1 - (envD.tail : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 h1tD_pos).ne'
      have hdlb_add : ENNReal.ofReal (dlbRat : ℝ) +
          ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ) =
          ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ)) := by
        rw [← ENNReal.ofReal_add (by exact_mod_cast hdlb0) (by
          simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
          exact mul_nonneg hdcapRat_nn (add_nonneg (div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn)),
          ← ENNReal.ofReal_div_of_pos h1tD_pos]
        congr 1; simp only [dlbRat, hmul, ↓reduceIte, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one]; ring
      have hDcap_split : Dcap / ENNReal.ofReal (1 - (envD.tail : ℝ)) =
          Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
        rw [← ENNReal.mul_left_inj h1tD_posE ENNReal.ofReal_ne_top, ENNReal.div_mul_cancel h1tD_posE ENNReal.ofReal_ne_top,
          add_mul, mul_assoc, ← ENNReal.ofReal_mul (by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le)]
        have h1 : ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) * (1 - (envD.tail : ℝ)) = (envD.tail : ℝ) := by
          simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; field_simp [h1tD_pos.ne']
        rw [h1, ← mul_add, ← ENNReal.ofReal_add h1tD_pos.le (by exact_mod_cast hpD.htail_pos.le)]
        have : (1 - (envD.tail : ℝ)) + (envD.tail : ℝ) = 1 := by ring
        rw [this, ENNReal.ofReal_one, mul_one]
      have hpois_div : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 /
          ENNReal.ofReal (1 - (envD.tail : ℝ)) +
          (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ))) ≤
          Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
        conv_rhs => rw [← hDcap_split, ← hpois_sub, ENNReal.add_div]
        rw [← mul_div_assoc]
        exact add_le_add le_rfl (ENNReal.div_le_div_right hpoisDelta_ge _)
      have hpen_le : Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
          Dcap * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ) := by
        calc _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (binD : ℝ) :=
            add_le_add (mul_le_mul_left hDcap_rat _) (mul_le_mul' hDcap_rat hbinD_le)
          _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dcapRatHi : ℝ) *
                (ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) + ENNReal.ofReal (binD : ℝ))) := by ring
          _ = _ := by
              rw [← ENNReal.ofReal_add (by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn,
                ← ENNReal.ofReal_mul hdcapRat_nn]
              congr 2; simp only [Rat.cast_mul, Rat.cast_add]
      have hfin_pen : Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top hDcap_nt ENNReal.ofReal_ne_top
      rw [← ENNReal.add_le_add_iff_right hfin_pen]
      calc (startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) x +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
            Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ)
          ≤ (poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
              Dcap * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
            Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
            rw [h1tD_eq] at hpm; exact add_le_add (add_le_add hpm le_rfl) le_rfl
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) +
              (Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
                Dcap * ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)))) := by ring
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ)) :=
            add_le_add le_rfl (add_le_add le_rfl hpen_le)
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ))) := by
            rw [← mul_add, hdlb_add]
        _ ≤ Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := hpois_div
  have htot : (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) + Dcap ≤
      ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) + Dcap := by
    calc _ = (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + Dcap) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by ring
      _ = ((1 - budget 0 x) + startVal (H0.wbarOf x) (excFn x) x) +
            (startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) x +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) := by rw [h1]; ring
      _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) + Dcap :=
          add_le_add (add_le_add hloss_le hexc_le) hsub_le
  exact (ENNReal.add_le_add_iff_right hDcap_nt).1 htot

/-- The `hExtraRate` term of `small_seedFree_boundBellman` is at most `(2 * x * ν) * hRat`
(a step of `checkInterval_sound`). -/
theorem checkInterval_hh_le [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {nearTabs p1Tabs : List HingeTableCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkProbTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi) (hxS : (x : ℝ) < spaceReal) (h2xHi : 2 * iv.xHi < 2 ^ digestBits)
    (hwbar1 : H0.wbarOf x ≤ 1) {xlw meanP_mul : ℚ}
    (hxlw_le : (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ)) (hxlw16 : ((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw < 4096)
    (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf iv.xHi)
    (hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1)
    (hP_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ))
    (hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul)
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let binE : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envE.kMax + 1)
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 10 64
    let covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
    let l1Q : ℚ := covAQ + uHi * c1Q
    let dcap : ℚ := iv.bHi / 1561
    let sCap : ℚ := iv.rCap * iv.bHi
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide (nearTab.thr = p1Tab.thr)
    let p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    let p1Hinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
        (nearCells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let p1Prob : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
        (p1Cells + envE.restProb) / (1 - envE.tail) + binE
      else 1
    let hRat : ℚ := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    let B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
    let s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) → (0 : ℝ) ≤ binE → wMinArg < 16 →
    (0 : ℝ) ≤ pfLo → (0 : ℝ) ≤ wMinLo → ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x →
    ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x → B_min ≤ budget 0 x → (0 : ℝ) ≤ sCap → (0 : ℝ) ≤ dcap →
    deltaCap B_min = ENNReal.ofReal (dcap : ℝ) →
    covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi →
    covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo →
    l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi →
    l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo →
    (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) := by
  intro S uHi Mscan lmaxHi binE pfLo wMinArg wMinLo covAQ c1Q l1Q dcap sCap nearTab p1Tab useTabs p1Thr p1Hinge
    p1Prob hRat B_min s_cap hS_pos hνR hbinE_nn hwMin16 hpf_nn hwMin_nn hpf_ge hwMin_ge hB_le_bud
    hsCap_nn hdcap_nn hdeltaCap_eq hhBr1B hhBr1P hhBr2B hhBr2P
  have hp1_nn : (0 : ℚ) ≤ p1Thr := by
    dsimp only [p1Thr]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.1.2 from List.getD_eq_getElem _ _ hut.1.2]
        exact List.getElem_mem hut.1.2
      exact (checkProbTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)).1
    · exact le_rfl
  set P1E : ℝ≥0∞ := ENNReal.ofReal (p1Thr : ℝ) * ν
  have hcovA_le : covA x (H0.LmaxOf x) ≤ ENNReal.ofReal (covAQ : ℝ) := covA_le_ofReal hxHi hLmax_le hS_pos hνR
  have hc1_eq : (1 - landing) * ν + ν = ENNReal.ofReal ((c1Q : ℝ) / (S : ℝ)) := one_sub_landing_add_nu_eq hS_pos hνR
  have hcovA_nn : (0 : ℝ) ≤ covAQ := by
    simp only [covAQ, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
  have hc1_nn : (0 : ℝ) ≤ c1Q := by
    simp only [c1Q, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (totalHeight - subtreeHeight) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (totalHeight - subtreeHeight) ≤ 1 := (div_le_one (by positivity)).2 h1
    linarith
  have huHi_nn : (0 : ℝ) ≤ uHi := by
    simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
  have hl1_nn : (0 : ℝ) ≤ l1Q := by
    simp only [l1Q, Rat.cast_add, Rat.cast_mul]; exact add_nonneg hcovA_nn (mul_nonneg huHi_nn hc1_nn)
  have hxc1_le : (x : ℝ≥0∞) * ((1 - landing) * ν + ν) ≤ ENNReal.ofReal ((uHi * c1Q : ℚ) : ℝ) := by
    rw [hc1_eq, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
    have h1 : (x : ℝ) * ((c1Q : ℝ) / (S : ℝ)) = ((x : ℝ) / (S : ℝ)) * (c1Q : ℝ) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) hc1_nn
  have hxc1_3_le : (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) ≤ ENNReal.ofReal ((uHi * (c1Q + 3) : ℚ) : ℝ) := by
    have hrew : (1 - landing) * ν + 4 * ν = ((1 - landing) * ν + ν) + 3 * ν := by ring
    rw [hrew, hc1_eq, hνR, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (div_nonneg hc1_nn hS_pos.le) (by positivity),
      ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [uHi, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (x : ℝ) * ((c1Q : ℝ) / (S : ℝ) + 3 * (1 / (S : ℝ))) = ((x : ℝ) / (S : ℝ)) * ((c1Q : ℝ) + 3) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) (by linarith)
  have hxP1_le : (x : ℝ≥0∞) * P1E ≤ ENNReal.ofReal ((uHi * p1Thr : ℚ) : ℝ) := by
    have h1 : (x : ℝ≥0∞) * (ENNReal.ofReal (p1Thr : ℝ) * ν) = ((x : ℝ≥0∞) * ν) * ENNReal.ofReal (p1Thr : ℝ) := by ring
    rw [h1, hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
    rw [mul_one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) (by exact_mod_cast hp1_nn)
  have h3xν_le : 3 * (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal ((3 * uHi : ℚ) : ℝ) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, hνR, ← ENNReal.ofReal_natCast x,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : 3 * (x : ℝ) * (1 / (S : ℝ)) = 3 * ((x : ℝ) / (S : ℝ)) := by ring
    rw [h1]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) (by norm_num)
  have hA1_le : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min ≤
      ENNReal.ofReal ((covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap : ℚ) : ℝ) := by
    rw [hdeltaCap_eq]
    calc _ ≤ ENNReal.ofReal (covAQ : ℝ) + ENNReal.ofReal ((uHi * (c1Q + 3) : ℚ) : ℝ) +
          ENNReal.ofReal (sCap : ℝ) + 2 * ENNReal.ofReal (dcap : ℝ) :=
          add_le_add (add_le_add (add_le_add hcovA_le hxc1_3_le) le_rfl) le_rfl
      _ = ENNReal.ofReal ((covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap : ℚ) : ℝ) := by
          have h3nn : (0 : ℝ) ≤ ((uHi * (c1Q + 3) : ℚ) : ℝ) := by
            simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat]; exact mul_nonneg huHi_nn (by linarith)
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hcovA_nn h3nn, ← ENNReal.ofReal_add (add_nonneg hcovA_nn h3nn) hsCap_nn,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg hcovA_nn h3nn) hsCap_nn) (by positivity)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  have hA2_le : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E ≤
      ENNReal.ofReal ((l1Q + uHi * p1Thr : ℚ) : ℝ) := by
    calc _ ≤ ENNReal.ofReal (covAQ : ℝ) + ENNReal.ofReal ((uHi * c1Q : ℚ) : ℝ) +
          ENNReal.ofReal ((uHi * p1Thr : ℚ) : ℝ) := add_le_add (add_le_add hcovA_le hxc1_le) hxP1_le
      _ = ENNReal.ofReal ((l1Q + uHi * p1Thr : ℚ) : ℝ) := by
          have h1nn : (0 : ℝ) ≤ ((uHi * c1Q : ℚ) : ℝ) := by simp only [Rat.cast_mul]; exact mul_nonneg huHi_nn hc1_nn
          have h2nn : (0 : ℝ) ≤ ((uHi * p1Thr : ℚ) : ℝ) := by simp only [Rat.cast_mul]; exact mul_nonneg huHi_nn (by exact_mod_cast hp1_nn)
          rw [← ENNReal.ofReal_add hcovA_nn h1nn, ← ENNReal.ofReal_add (add_nonneg hcovA_nn h1nn) h2nn]
          congr 1; simp only [l1Q, Rat.cast_add, Rat.cast_mul]
  have hwp_ge : ENNReal.ofReal ((wMinLo * pfLo : ℚ) : ℝ) ≤ wMinOf x * probeFactor x := by
    rw [Rat.cast_mul, ENNReal.ofReal_mul hwMin_nn]; exact mul_le_mul' hwMin_ge hpf_ge
  have hw_pos : (0 : ℝ) < (wMinLo : ℝ) * (pfLo : ℝ) := by
    have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
      have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
      have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
      push_cast at hR; linarith
    have h1 : (0 : ℝ) < wMinLo := by
      simp only [wMinLo, Rat.cast_div, Rat.cast_one]
      have hwArg_nn : (0 : ℚ) ≤ wMinArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1))
      exact div_pos zero_lt_one (lt_of_lt_of_le (Real.exp_pos _) (exp_le_expUp wMinArg 10 64 hwArg_nn (by norm_num at hwMin16 ⊢; linarith)))
    have h2 : (0 : ℝ) < pfLo := by
      simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have : 1 / ((S : ℝ) - (iv.xHi : ℝ)) < 1 := (div_lt_one (by linarith)).2 hden1
      linarith
    exact mul_pos h1 h2
  have hbr1_B : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min ≤
      wMinOf x * probeFactor x * budget 0 x :=
    hA1_le.trans <| (ENNReal.ofReal_le_ofReal (show ((covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap : ℚ) : ℝ) ≤ ((wMinLo * pfLo * iv.bHi : ℚ) : ℝ) by exact_mod_cast hhBr1B)).trans <| by
      rw [show ENNReal.ofReal ((wMinLo * pfLo * iv.bHi : ℚ) : ℝ) = ENNReal.ofReal (wMinLo : ℝ) * ENNReal.ofReal (pfLo : ℝ) * B_min by
        rw [← ENNReal.ofReal_mul hwMin_nn, ← ENNReal.ofReal_mul (mul_nonneg hwMin_nn hpf_nn)]; congr 1; simp only [Rat.cast_mul]]
      gcongr
  have hbr2_B : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E ≤
      wMinOf x * probeFactor x * budget 0 x :=
    hA2_le.trans <| (ENNReal.ofReal_le_ofReal (show ((l1Q + uHi * p1Thr : ℚ) : ℝ) ≤ ((wMinLo * pfLo * iv.bHi : ℚ) : ℝ) by exact_mod_cast hhBr2B)).trans <| by
      rw [show ENNReal.ofReal ((wMinLo * pfLo * iv.bHi : ℚ) : ℝ) = ENNReal.ofReal (wMinLo : ℝ) * ENNReal.ofReal (pfLo : ℝ) * B_min by
        rw [← ENNReal.ofReal_mul hwMin_nn, ← ENNReal.ofReal_mul (mul_nonneg hwMin_nn hpf_nn)]; congr 1; simp only [Rat.cast_mul]]
      gcongr
  have hbr_P_helper : ∀ (A_q B_q : ℚ) (A_e B_e : ℝ≥0∞),
      (0 : ℝ) ≤ A_q → (0 : ℝ) ≤ B_q → A_e ≤ ENNReal.ofReal (A_q : ℝ) → B_e ≤ ENNReal.ofReal (B_q : ℝ) →
      A_q + wMinLo * pfLo * B_q ≤ wMinLo * pfLo →
      A_e + wMinOf x * probeFactor x * B_e ≤ wMinOf x * probeFactor x := fun A_q B_q A_e B_e hAq hBq hAe hBe hq => by
    have hqR : (A_q : ℝ) + (wMinLo : ℝ) * (pfLo : ℝ) * (B_q : ℝ) ≤ (wMinLo : ℝ) * (pfLo : ℝ) := by
      have h : ((A_q + wMinLo * pfLo * B_q : ℚ) : ℝ) ≤ ((wMinLo * pfLo : ℚ) : ℝ) := by exact_mod_cast hq
      simp only [Rat.cast_add, Rat.cast_mul] at h; exact h
    have hB_le1 : (B_q : ℝ) ≤ 1 := (mul_le_iff_le_one_right hw_pos).1 (by linarith)
    have hA_le : A_e ≤ ENNReal.ofReal ((wMinLo * pfLo : ℚ) : ℝ) * ENNReal.ofReal (1 - (B_q : ℝ)) := by
      refine hAe.trans ?_
      rw [← ENNReal.ofReal_mul (by rw [Rat.cast_mul]; exact mul_nonneg hwMin_nn hpf_nn)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Rat.cast_mul]; linarith
    calc A_e + wMinOf x * probeFactor x * B_e
        ≤ (wMinOf x * probeFactor x) * ENNReal.ofReal (1 - (B_q : ℝ)) +
          (wMinOf x * probeFactor x) * ENNReal.ofReal (B_q : ℝ) :=
          add_le_add (hA_le.trans (mul_le_mul_left hwp_ge _)) (mul_le_mul_right hBe _)
      _ = (wMinOf x * probeFactor x) * (ENNReal.ofReal (1 - (B_q : ℝ)) + ENNReal.ofReal (B_q : ℝ)) := by rw [← mul_add]
      _ = wMinOf x * probeFactor x := by
          rw [← ENNReal.ofReal_add (by linarith) hBq, show (1 - (B_q : ℝ)) + (B_q : ℝ) = 1 by ring, ENNReal.ofReal_one, mul_one]
  have hbr1_P : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + 4 * ν) + s_cap + 2 * deltaCap B_min +
      wMinOf x * probeFactor x * (3 * (x : ℝ≥0∞) * ν) ≤ wMinOf x * probeFactor x :=
    hbr_P_helper (covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap) (3 * uHi) _ _
      (by simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
          exact add_nonneg (add_nonneg (add_nonneg hcovA_nn (mul_nonneg huHi_nn (by linarith))) hsCap_nn) (by positivity))
      (by simp only [Rat.cast_mul, Rat.cast_ofNat]; linarith) hA1_le h3xν_le hhBr1P
  have hbr2_P : covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E +
      wMinOf x * probeFactor x * ((x : ℝ≥0∞) * P1E) ≤ wMinOf x * probeFactor x :=
    hbr_P_helper (l1Q + uHi * p1Thr) (uHi * p1Thr) _ _
      (by simp only [Rat.cast_add, Rat.cast_mul]; exact add_nonneg hl1_nn (mul_nonneg huHi_nn (by exact_mod_cast hp1_nn)))
      (by simp only [Rat.cast_mul]; exact mul_nonneg huHi_nn (by exact_mod_cast hp1_nn)) hA2_le hxP1_le hhBr2P
  have hwp_le1 : wMinOf x * probeFactor x ≤ 1 := by
    have hpf1 : probeFactor x ≤ 1 := by
      unfold probeFactor; rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ 1 / (spaceReal - (x : ℝ)) := div_nonneg zero_le_one (by linarith)
      linarith
    exact mul_le_one' (pow_le_one' hpf1 _) hpf1
  have hh_pw := hExtraRate_le_capped hbr1_B hbr1_P hbr2_B hbr2_P hwp_le1
  have hhinge_bd : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x ≤
      ENNReal.ofReal (p1Hinge : ℝ) := by
    dsimp only [p1Hinge, P1E, p1Thr]
    split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : nearTab ∈ nearTabs := by
        rw [show nearTab = nearTabs[iv.nearIdx]'hut.1.1 from List.getD_eq_getElem _ _ hut.1.1]
        exact List.getElem_mem hut.1.1
      have ⟨hthr0, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 false hpE nearTab (hnearTabs nearTab hmem)
      simp only [varMarkCap_false] at htab_ok
      have hht := hingeTab_startVal_le hHD 0 (Or.inl rfl) hpE hthr0 htab_ok hwbar1 hxlw_le hxlw16
      simp only [↓reduceIte] at hht
      rwa [← hut.2]
    · simpa using hP_start
  have hp1_bd : startVal (H0.wbarOf x) (fun d => if P1E < price d then 1 else 0) x ≤
      ENNReal.ofReal (p1Prob : ℝ) := by
    dsimp only [p1Prob, P1E, p1Thr]
    split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.1.2 from List.getD_eq_getElem _ _ hut.1.2]
        exact List.getElem_mem hut.1.2
      have ⟨hthr0, _, htab_ok⟩ := checkProbTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
      exact probTab_startVal_le hHD hpE hthr0 htab_ok hwbar1 hxlw_le hxlw16
    · rw [Rat.cast_one, ENNReal.ofReal_one]
      exact (startVal_mono _ (fun d => by split_ifs <;> norm_num) x).trans (le_of_eq (startVal_const _ hwbar1 1 x))
  have hp1H_nn : (0 : ℝ) ≤ p1Hinge := by
    dsimp only [p1Hinge]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : nearTab ∈ nearTabs := by
        rw [show nearTab = nearTabs[iv.nearIdx]'hut.1.1 from List.getD_eq_getElem _ _ hut.1.1]
        exact List.getElem_mem hut.1.1
      have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 false hpE nearTab (hnearTabs nearTab hmem)
      have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum : ℚ) := by
        rw [list_sum_range_eq_finset, Rat.cast_sum]
        exact Finset.sum_nonneg fun i hi => by
          rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
            (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
      exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestP_nn)) h1tE_pos.le)
        (mul_nonneg hS_pos.le hbinE_nn)
    · exact hmeanP_mul_nn
  have hp1P_nn : (0 : ℝ) ≤ p1Prob := by
    dsimp only [p1Prob]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.1.2 from List.getD_eq_getElem _ _ hut.1.2]
        exact List.getElem_mem hut.1.2
      have ⟨_, _, htab_ok⟩ := checkProbTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
      have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum : ℚ) := by
        rw [list_sum_range_eq_finset, Rat.cast_sum]
        exact Finset.sum_nonneg fun i hi => by
          rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
            (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
      exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestProb_nn)) h1tE_pos.le) hbinE_nn
    · norm_num
  have hA2_nn : (0 : ℝ) ≤ ((l1Q + uHi * p1Thr : ℚ) : ℝ) := by
    simp only [Rat.cast_add, Rat.cast_mul]; exact add_nonneg hl1_nn (mul_nonneg huHi_nn (by exact_mod_cast hp1_nn))
  have hstart_h : startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x ≤
      ENNReal.ofReal ((uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob : ℚ) : ℝ) := by
    calc startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x
        ≤ startVal (H0.wbarOf x) (fun d => (x : ℝ≥0∞) * (price d - P1E) +
            (covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E) *
              (if P1E < price d then 1 else 0)) x := startVal_mono _ hh_pw x
      _ = (x : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x +
          (covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E) *
            startVal (H0.wbarOf x) (fun d => if P1E < price d then 1 else 0) x := by
          rw [startVal_add, startVal_const_mul, startVal_const_mul]
      _ = ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x) +
          (covA x (H0.LmaxOf x) + (x : ℝ≥0∞) * ((1 - landing) * ν + ν) + (x : ℝ≥0∞) * P1E) *
            startVal (H0.wbarOf x) (fun d => if P1E < price d then 1 else 0) x := by
          congr 1
          calc (x : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x
              = (x : ℝ≥0∞) * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) (fun d => price d - P1E) x) := by
                rw [mul_comm ν, hS_mul_ν, one_mul]
            _ = _ := by ring
      _ ≤ ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (p1Hinge : ℝ) +
          ENNReal.ofReal ((l1Q + uHi * p1Thr : ℚ) : ℝ) * ENNReal.ofReal (p1Prob : ℝ) := by
          have hxν_le : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
            rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
          exact add_le_add (mul_le_mul' hxν_le hhinge_bd) (mul_le_mul' hA2_le hp1_bd)
      _ = ENNReal.ofReal ((uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_mul huHi_nn, ← ENNReal.ofReal_mul hA2_nn,
            ← ENNReal.ofReal_add (mul_nonneg huHi_nn hp1H_nn) (mul_nonneg hA2_nn hp1P_nn)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul]
  calc (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x)
      ≤ ((x : ℝ≥0∞) * ν) * ENNReal.ofReal ((uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob : ℚ) : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_right hstart_h _
    _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) := by
        rw [mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
        congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; simp only [hRat, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]; ring

/-- The failure coefficient of `small_seedFree_boundBellman` is at most `4 * (x + signatureLimit)`. -/
theorem checkInterval_fail_coef [Params] {x : ℕ} (hx2 : x < 2 ^ digestBits) :
    ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
      ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hxν1 : (x : ℝ≥0∞) * ν ≤ 1 := by
    rw [hν_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hS_e_pos) (Or.inl hS_e_nt), one_mul]
    exact_mod_cast (by omega : x ≤ 2 ^ digestBits)
  have hfU : failCoefU x ≤ ((2 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
    unfold failCoefU; norm_cast; omega
  calc ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) + ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)
      = ((x + signatureLimit : ℕ) : ℝ≥0∞) + ((x : ℝ≥0∞) * ν) * failCoefU x + ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) := by ring
    _ ≤ ((x + signatureLimit : ℕ) : ℝ≥0∞) + 1 * ((2 * (x + signatureLimit) : ℕ) : ℝ≥0∞) + 1 * (signatureLimit : ℝ≥0∞) :=
        add_le_add (add_le_add le_rfl (mul_le_mul' hxν1 hfU)) (mul_le_mul_left hxν1 _)
    _ ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
        rw [one_mul, one_mul]; norm_cast; omega

/-- The rational terms of `checkInterval` sum to at most `targetRat + dlbRat` (a step of `checkInterval_sound`). -/
theorem checkInterval_rat_sum [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {nearTabs p1Tabs : List HingeTableCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkProbTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    {iv : IntervalCert} (hub : iv.useBellman = true) (hbHi0 : 0 ≤ iv.bHi)
    {xlw lwHi meanP_mul lossRat excRat dlbRat : ℚ}
    (hlw_nn : (0 : ℝ) ≤ lwHi) (hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul)
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) (hloss_nn : (0 : ℝ) ≤ lossRat) (hexc_nn : (0 : ℝ) ≤ excRat)
    (hdlb0 : 0 ≤ dlbRat) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let binE : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envE.kMax + 1)
    let gNewRat : ℚ := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
    let price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
    let covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
    let l1Q : ℚ := covAQ + uHi * c1Q
    let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
    let dcap : ℚ := iv.bHi / 1561
    let sCap : ℚ := iv.rCap * iv.bHi
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide (nearTab.thr = p1Tab.thr)
    let p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    let p1Hinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
        (nearCells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let p1Prob : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
        (p1Cells + envE.restProb) / (1 - envE.tail) + binE
      else 1
    let hRat : ℚ := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    let covCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    let covRat : ℚ := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
    let nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    (0 : ℝ) < S → (0 : ℝ) ≤ binE → (0 : ℝ) ≤ sCap → (0 : ℝ) ≤ dcap →
    lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat →
    ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) + ENNReal.ofReal (hRat : ℝ) +
        ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) + ENNReal.ofReal (price2Rat : ℝ) +
        ENNReal.ofReal (nearDropRat : ℝ) ≤
      ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ) := by
  intro S uHi Mscan lmaxHi binE gNewRat price2Rat covAQ c1Q l1Q targetRat dcap sCap nearTab p1Tab useTabs p1Thr
    p1Hinge p1Prob hRat covCells covRat nearDropRat hS_pos hbinE_nn hsCap_nn hdcap_nn hqQ
  have huHi_nn : (0 : ℝ) ≤ uHi := by
    simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
  have hcovA_nn : (0 : ℝ) ≤ covAQ := by
    simp only [covAQ, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
  have hc1_nn : (0 : ℝ) ≤ c1Q := by
    simp only [c1Q, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (totalHeight - subtreeHeight) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) / (2 : ℝ) ^ (totalHeight - subtreeHeight) ≤ 1 := (div_le_one (by positivity)).2 h1
    linarith
  have hl1_nn : (0 : ℝ) ≤ l1Q := by
    simp only [l1Q, Rat.cast_add, Rat.cast_mul]; exact add_nonneg hcovA_nn (mul_nonneg huHi_nn hc1_nn)
  have hcov_nn : (0 : ℝ) ≤ covRat := by
    have hcc_nn : (0 : ℝ) ≤ covCells := by
      simp only [covCells, list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hm_nn := cellMeanHi_nonneg hpE (envE.cells.getD i defUCell)
      have hv_nn : (0 : ℝ) ≤ cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE (envE.cells.getD i defUCell) := by
        exact_mod_cast cellVarHi_nonneg 0 envE (envE.cells.getD i defUCell)
      rw [Rat.cast_mul]
      refine mul_nonneg (env_cellP_nonneg hpE hi') ?_
      split_ifs
      · simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
        exact add_nonneg (mul_nonneg (add_nonneg (div_nonneg hcovA_nn (by norm_num))
          (div_nonneg (mul_nonneg huHi_nn hc1_nn) (by norm_num)))
          (mul_nonneg huHi_nn hm_nn))
          (mul_nonneg (div_nonneg (mul_nonneg huHi_nn huHi_nn) (by norm_num)) (add_nonneg (mul_nonneg hm_nn hm_nn) hv_nn))
      · norm_num
    simp only [covRat, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
    exact div_nonneg (add_nonneg (div_nonneg (add_nonneg hcc_nn (by exact_mod_cast hpE.hrestProb_nn)) h1tE_pos.le) hbinE_nn) (by norm_num)
  have hgNew_nn : (0 : ℝ) ≤ gNewRat := by
    simp only [gNewRat, hub, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    exact mul_nonneg (div_nonneg hlw_nn (by norm_num))
      (mul_nonneg hmeanP_mul_nn (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by exact_mod_cast hbHi0) (by norm_num)))))
  have hp2_nn : (0 : ℝ) ≤ price2Rat := by
    simp only [price2Rat, uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    exact mul_nonneg (div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hlw_nn) (by norm_num)) hmeanP_mul_nn
  have hnd_nn : (0 : ℝ) ≤ nearDropRat := by
    simp only [nearDropRat, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg (mul_nonneg (by positivity) (add_nonneg hsCap_nn (mul_nonneg (by norm_num) hdcap_nn))) (by norm_num)
  have hh_nn : (0 : ℝ) ≤ hRat := by
    have hp1_nn : (0 : ℚ) ≤ p1Thr := by
      dsimp only [p1Thr]; split_ifs with hut
      · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
        have hmem : p1Tab ∈ p1Tabs := by
          rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.1.2 from List.getD_eq_getElem _ _ hut.1.2]
          exact List.getElem_mem hut.1.2
        exact (checkProbTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)).1
      · exact le_rfl
    have h1 : (0 : ℝ) ≤ p1Hinge := by
      dsimp only [p1Hinge]; split_ifs with hut
      · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
        have hmem : nearTab ∈ nearTabs := by
          rw [show nearTab = nearTabs[iv.nearIdx]'hut.1.1 from List.getD_eq_getElem _ _ hut.1.1]
          exact List.getElem_mem hut.1.1
        have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 false hpE nearTab (hnearTabs nearTab hmem)
        have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
            envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum]
          exact Finset.sum_nonneg fun i hi => by
            rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
              (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
        simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
        exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestP_nn)) h1tE_pos.le)
          (mul_nonneg hS_pos.le hbinE_nn)
      · exact hmeanP_mul_nn
    have h2 : (0 : ℝ) ≤ p1Prob := by
      dsimp only [p1Prob]; split_ifs with hut
      · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
        have hmem : p1Tab ∈ p1Tabs := by
          rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.1.2 from List.getD_eq_getElem _ _ hut.1.2]
          exact List.getElem_mem hut.1.2
        have ⟨_, _, htab_ok⟩ := checkProbTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
        have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
            envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum]
          exact Finset.sum_nonneg fun i hi => by
            rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
              (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
        simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
        exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestProb_nn)) h1tE_pos.le) hbinE_nn
      · norm_num
    have hA_nn : (0 : ℝ) ≤ ((l1Q + uHi * p1Thr : ℚ) : ℝ) := by
      simp only [Rat.cast_add, Rat.cast_mul]; exact add_nonneg hl1_nn (mul_nonneg huHi_nn (by exact_mod_cast hp1_nn))
    simp only [hRat, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    exact div_nonneg (add_nonneg (mul_nonneg huHi_nn h1) (mul_nonneg (by simpa only [Rat.cast_add, Rat.cast_mul] using hA_nn) h2)) (by norm_num)
  have htgt_nn : (0 : ℝ) ≤ targetRat := by
    simp only [targetRat, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    positivity
  rw [← ENNReal.ofReal_add hloss_nn hexc_nn,
    ← ENNReal.ofReal_add (add_nonneg hloss_nn hexc_nn) hh_nn,
    ← ENNReal.ofReal_add (by linarith) hcov_nn,
    ← ENNReal.ofReal_add (by linarith) hgNew_nn,
    ← ENNReal.ofReal_add (by linarith) hp2_nn,
    ← ENNReal.ofReal_add (by linarith) hnd_nn,
    ← ENNReal.ofReal_add htgt_nn (by exact_mod_cast hdlb0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : ((lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat : ℚ) : ℝ) ≤ (targetRat : ℝ) := by
    exact_mod_cast hqQ
  simp only [Rat.cast_add, Rat.cast_sub] at hq; linarith

/-- The `RouteBellman` branch (`iv.useBellman = true`) of `checkInterval_sound`, from the facts its common part
establishes. -/
theorem checkInterval_sound_bellman [Params] (hb0 : 0 < keptHeight topLayer)
    (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees) (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (hnb : neighborBound + 1 = 1561) {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits) (hN38 : signatureLimit < 2 ^ 38)
    {envE envD : PoisEnvCert} (hpE : PoisEnvProps envE) (hpD : PoisEnvProps envD)
    {nearTabs p1Tabs : List HingeTableCert} {deltaCands : List DeltaCandCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkProbTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert} (hub : iv.useBellman = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary a) (hax : a + verifierHashCalls ≤ x)
    {excRat lossRat : ℚ} (hwbar1 : H0.wbarOf x ≤ 1) (hx1 : 1 ≤ x) (hxS : (x : ℝ) < spaceReal)
    (hxHiS : (iv.xHi : ℝ) < spaceReal) (hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1)
    (h2xHi : 2 * iv.xHi < 2 ^ digestBits) (hbHi0 : 0 ≤ iv.bHi)
    (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf iv.xHi) (hfair_x : FairS (H0.wbarOf x) (x + digestAttemptLimit) (H0.LmaxOf x))
    (hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ))
    (hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ))
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) (hloss_nn : (0 : ℝ) ≤ lossRat) (hexc_nn : (0 : ℝ) ≤ excRat)
    (hxLo2 : 2 ≤ iv.xLo) (hbHi_pos : 0 < iv.bHi) (hrCap0 : 0 ≤ iv.rCap)
    (hokCands : iv.candChoices.length = envD.cells.length ∧
      ((List.range envD.cells.length).all fun i =>
        (iv.candChoices.getD i []).all fun j =>
          let dc := deltaCands.getD j ⟨0, 0, defChernoff⟩
          decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap)) = true) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw : ℚ := (iv.xHi : ℚ) * lwHi
    let binE : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envE.kMax + 1)
    let binD : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envD.kMax + 1)
    let meanP_mul : ℚ := envE.meanPTot / (1 - envE.tail) + S * binE
    let gNewRat : ℚ := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
    let price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 10 64
    let covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
    let c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
    let l1Q : ℚ := covAQ + uHi * c1Q
    let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
    let ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo : ℚ := 1 / expUp ccArg 10 64
    let dcap : ℚ := iv.bHi / 1561
    let sCap : ℚ := iv.rCap * iv.bHi
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide (nearTab.thr = p1Tab.thr)
    let p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    let p1Hinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
        (nearCells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let p1Prob : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
        (p1Cells + envE.restProb) / (1 - envE.tail) + binE
      else 1
    let hRat : ℚ := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    let covCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    let covRat : ℚ := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
    let uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    let dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * uHi1))
    let dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    let nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    landing * H0.wbarOf x ≤ ENNReal.ofReal (lwHi : ℝ) → (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) →
    2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) → (0 : ℝ) ≤ lwHi →
    (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ) → (0 : ℚ) ≤ xlw → (0 : ℝ) ≤ binE →
    ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ) →
    (0 : ℝ) ≤ meanP_mul → ((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw < 4096 → wMinArg < 16 →
    (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi) ∨ ((iv.xHi : ℚ) / (S - 1) < 16 ∧
      iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi))) →
    ccArg < 16 → sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi →
    sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi →
    covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi →
    covAQ + uHi * (c1Q + 3) + sCap + 2 * dcap + wMinLo * pfLo * (3 * uHi) ≤ wMinLo * pfLo →
    l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi →
    l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo → 0 ≤ dlbRat →
    lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat →
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  intro S uLo uHi Mscan lmaxHi denHi lwHi xlw binE binD meanP_mul gNewRat price2Rat pfLo wMinArg wMinLo
    covAQ c1Q l1Q targetRat ccArg ccLo dcap sCap nearTab p1Tab useTabs p1Thr p1Hinge p1Prob hRat covCells covRat
    uHi1 dlbPois dcapRatHi dlbPosRat dlbRat nearDropRat hlw_le hS_pos hνR h2xν_eq hlw_nn hxlw_le hxlw_nn hbinE_nn
    hP_start hmeanP_mul_nn hxlw16 hwMin16 hbHiChk hccArg16 hbpA hbpB hhBr1B hhBr1P hhBr2B hhBr2P
    hdlb0 hqQ
  set B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
  set s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
  have hB_le_hi : B_min ≤ (1 - ν) * budget 0 iv.xHi := by
    have h1ν : 1 - ν = ENNReal.ofReal (1 - 1 / (S : ℝ)) := by
      rw [hνR, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    have h1S_pos : (0 : ℝ) < 1 - 1 / (S : ℝ) := by
      have : (1 : ℝ) < S := by unfold S; rw [digestBits_eq]; norm_num
      rw [sub_pos, div_lt_one hS_pos]; exact this
    have hb_div : ENNReal.ofReal ((iv.bHi / (1 - 1 / S) : ℚ) : ℝ) ≤ budget 0 iv.xHi := by
      have h1S_posQ : (0 : ℚ) < 1 - 1 / S := by exact_mod_cast h1S_pos
      rcases hbHiChk with hber | ⟨harg, hexp⟩
      · refine budget_zero_ge_bernoulli hxHiS ?_
        rw [div_le_iff₀ h1S_posQ]
        linarith only [hber]
      · refine budget_zero_ge_expUp hxHiS (div_nonneg hbHi0 h1S_posQ.le) harg ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ h1S_posQ]
        linarith only [hexp]
    calc B_min = ENNReal.ofReal (1 - 1 / (S : ℝ)) * ENNReal.ofReal ((iv.bHi / (1 - 1 / S) : ℚ) : ℝ) := by
          dsimp only [B_min]; rw [← ENNReal.ofReal_mul h1S_pos.le]; congr 1
          simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
          exact (mul_div_cancel₀ _ h1S_pos.ne').symm
      _ ≤ (1 - ν) * budget 0 iv.xHi := by rw [h1ν]; exact mul_le_mul_right hb_div _
  have hB_le : B_min ≤ (1 - ν) * budget 0 x :=
    hB_le_hi.trans (mul_le_mul_right (budget_zero_anti hxHi hxHiS) _)
  have hB_le_bud : B_min ≤ budget 0 x := hB_le.trans (mul_le_of_le_one_left' tsub_le_self)
  have hdeltaCap_eq : deltaCap B_min = ENNReal.ofReal (dcap : ℝ) := by
    unfold deltaCap; rw [hnb]
    simp only [B_min, dcap, Rat.cast_div, Rat.cast_ofNat]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1561)]
    congr 1; norm_num
  -- Lower bounds on `probeFactor x`, `wMinOf x`, `ccStep ^ x`
  have hpf_ge : ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x := by
    unfold probeFactor; refine ENNReal.ofReal_le_ofReal ?_
    have hxle : (x : ℝ) ≤ iv.xHi := by exact_mod_cast hxHi
    have hsp_eq : spaceReal = (S : ℝ) := by unfold spaceReal S; push_cast; rfl
    have hden_pos : (0 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by rw [← hsp_eq]; linarith only [hxHiS]
    simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, hsp_eq]
    exact sub_le_sub_left (one_div_le_one_div_of_le hden_pos (by linarith only [hxle])) 1
  have hpf_nn : (0 : ℝ) ≤ pfLo := by
    have h1 : (1 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) := by
      have : iv.xHi + 1 ≤ 2 ^ digestBits := by omega
      have hR : ((iv.xHi + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
      push_cast at hR; linarith only [hR]
    simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [sub_nonneg, div_le_one (by linarith only [h1])]; exact h1
  have hwMin_ge : ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x :=
    checkInterval_wMin_ge hxHi hxS h2xHi hwMin16 hpf_ge hpf_nn
  have hcc_ge : ENNReal.ofReal (ccLo : ℝ) ≤ ccStep ^ x := checkInterval_cc_ge hv hvS hxHi hS_pos hνR hccArg16
  -- Verify `BellmanParams x s_cap B_min`
  have hsCap_nn : (0 : ℝ) ≤ sCap := by
    simp only [sCap, Rat.cast_mul]; exact mul_nonneg (by exact_mod_cast hrCap0) (by exact_mod_cast hbHi0)
  have hdcap_nn : (0 : ℝ) ≤ dcap := by
    simp only [dcap, Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg (by exact_mod_cast hbHi0) (by norm_num)
  have hwMin_nn : (0 : ℝ) ≤ wMinLo := by
    simp only [wMinLo, Rat.cast_div, Rat.cast_one]
    have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
      have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
      have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
      push_cast at hR; linarith only [hR]
    have hwArg_nn : (0 : ℚ) ≤ wMinArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith only [hden1] : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1))
    exact div_nonneg zero_le_one ((Real.exp_pos _).le.trans (exp_le_expUp wMinArg 10 64 hwArg_nn (by norm_num at hwMin16 ⊢; linarith)))
  have hccLo_nn : (0 : ℝ) ≤ ccLo := by
    simp only [ccLo, Rat.cast_div, Rat.cast_one]
    have hv_ltS : ((v + 1 : ℕ) : ℝ) < (S : ℝ) := by unfold S; exact_mod_cast hvS
    have hccArg_nn : (0 : ℚ) ≤ ccArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith only [hv_ltS] : (0 : ℝ) ≤ (S : ℝ) - ((v + 1 : ℕ) : ℝ)))
    exact div_nonneg zero_le_one ((Real.exp_pos _).le.trans (exp_le_expUp ccArg 10 64 hccArg_nn (by norm_num at hccArg16 ⊢; linarith)))
  have hbp : BellmanParams x s_cap B_min := {
    hx := by unfold spaceReal; exact_mod_cast (by omega : 2 * x < 2 ^ digestBits),
    hBmin := hB_le,
    hsCap_isA := by
      rw [hdeltaCap_eq]
      have h1ν : 1 - ν = ENNReal.ofReal (1 - 1 / (S : ℝ)) := by
        rw [hνR, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
      have h1S_nn : (0 : ℝ) ≤ 1 - 1 / (S : ℝ) := by
        have : (1 : ℝ) ≤ S := by unfold S; rw [digestBits_eq]; norm_num
        rw [sub_nonneg, div_le_one hS_pos]; exact this
      calc s_cap + 3 * ENNReal.ofReal (dcap : ℝ)
          = ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add hsCap_nn (by positivity)]
            congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        _ ≤ ENNReal.ofReal (((1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi : ℚ) : ℝ) :=
            ENNReal.ofReal_le_ofReal (by exact_mod_cast hbpA)
        _ = (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ENNReal.ofReal (pfLo : ℝ) * B_min := by
            rw [h1ν, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) h1S_nn),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) h1S_nn) hpf_nn)]
            congr 1; simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min := by gcongr,
    hsCap_isB := by
      rw [hdeltaCap_eq]
      calc s_cap + 3 * ENNReal.ofReal (dcap : ℝ)
          = ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add hsCap_nn (by positivity)]
            congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        _ ≤ ENNReal.ofReal ((pfLo * ccLo * iv.bHi : ℚ) : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hbpB)
        _ = ENNReal.ofReal (pfLo : ℝ) * ENNReal.ofReal (ccLo : ℝ) * B_min := by
            rw [← ENNReal.ofReal_mul hpf_nn, ← ENNReal.ofReal_mul (mul_nonneg hpf_nn hccLo_nn)]
            congr 1; simp only [Rat.cast_mul]
        _ ≤ probeFactor x * ccStep ^ x * B_min := by gcongr
  }
  -- Term A: `bellmanDelta` lower bound via `Dcap = min (deltaCap B_min) (x * (s_cap * ν))`!
  set Dcap : ℝ≥0∞ := min (deltaCap B_min) ((x : ℝ≥0∞) * (s_cap * ν))
  have hDcap_le : ∀ d, bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d) ≤ Dcap := fun d =>
    le_min (bellmanDelta_le_deltaCap s_cap B_min _ _ x) (bellmanDelta_le_mul_sCap s_cap B_min _ _ x)
  have hDcap_nt : Dcap ≠ ⊤ := ne_top_of_le_ne_top (by rw [hdeltaCap_eq]; exact ENNReal.ofReal_ne_top) (min_le_left _ _)
  have hDcap_rat : Dcap ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ) := by
    have hdcapRat_nn : (0 : ℝ) ≤ dcapRatHi := by
      dsimp only [dcapRatHi]; split_ifs
      · rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; exact div_nonneg hdcap_nn (by unfold uLo S; positivity)
      · rw [Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg hsCap_nn (by norm_num)
    dsimp only [dcapRatHi]; split_ifs with hle
    · refine (min_le_left _ _).trans ?_
      rw [hdeltaCap_eq, h2xν_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
      have h1 : (2 * (x : ℝ) / (S : ℝ)) * ((dcap : ℝ) / (2 * ((iv.xLo : ℝ) / (S : ℝ)))) =
          ((x : ℝ) / (iv.xLo : ℝ)) * (dcap : ℝ) := by field_simp [hS_pos.ne', hxLo_pos.ne']
      have hx1 : (1 : ℝ) ≤ (x : ℝ) / (iv.xLo : ℝ) := (one_le_div hxLo_pos).2 (by exact_mod_cast hxLo)
      simp only [uLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      rw [h1]; exact le_mul_of_one_le_left hdcap_nn hx1
    · refine (min_le_right _ _).trans ?_
      rw [show (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((sCap / 2 : ℚ) : ℝ) = (x : ℝ≥0∞) * (s_cap * ν) by
        rw [mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        have : (2 : ℝ) * ((sCap / 2 : ℚ) : ℝ) = (sCap : ℝ) := by simp only [Rat.cast_div, Rat.cast_ofNat]; ring
        rw [this]; ring]
  -- Lower bound `poisIID (envMu envD) (avgK (bellmanDelta ...)) 0 ≥ (2 * x * ν) * ofReal dlbPosRat`
  have hpoisDelta_ge : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 :=
    checkInterval_poisDelta_ge hHD hk4 hb32 hnb hpD hdeltaCands hxLo hxHi hxLo2 hx1 hxS hbHi0 hS_pos hνR h2xν_eq
      hB_le_bud hokCands
  -- Combine `bellmanUFn` + `Dcap`!
  have hμD_pos : (0 : ℝ≥0) < envMu envD := by
    change (0 : ℝ) < (envMu envD : ℝ); rw [hpD.hμ_eq]; exact_mod_cast hpD.hμ_pos
  have htD1 : ENNReal.ofReal (envD.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpD.htail_lt1)
  have h1tD_pos : (0 : ℝ) < 1 - (envD.tail : ℝ) := by
    have hlt1 : (envD.tail : ℝ) < 1 := by exact_mod_cast hpD.htail_lt1
    linarith only [hlt1]
  have hbinD_le : ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envD.kMax + 1)) ≤
      ENNReal.ofReal (binD : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binD, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (binExp_le hxlw_le hxlw_nn hxlw16) (by positivity)
  have hbinD_nn : (0 : ℝ) ≤ binD := by
    simp only [binD, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  have hdcap_sub_mono : Monotone' (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) :=
    fun d₁ d₂ hle => tsub_le_tsub_left (bellmanDelta_anti s_cap B_min x (price_mono d₁ d₂ hle) (mul_le_mul_right (price_mono d₁ d₂ hle) _)) Dcap
  have hpois_sub : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 +
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) 0 = Dcap := by
    have hsum_fun : (fun d => (Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) +
        bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) = fun _ => Dcap :=
      funext fun d => tsub_add_cancel_of_le (hDcap_le d)
    have havg_add : ∀ k, avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k +
        avgK (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k = Dcap := fun k => by
      have h1 : avgK (fun d => (Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) +
          bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k =
        avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k +
          avgK (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k := by
        unfold avgK; exact avgMs_add _ _ _
      rw [← h1, hsum_fun]; unfold avgK; exact avgMs_const Dcap _
    rw [← poisIID_add]
    have hconst : (fun k => avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k +
        avgK (fun d => bellmanDelta s_cap B_min x (price d) ((forsTrees : ℝ≥0∞) * price d)) k) = fun _ => Dcap := funext havg_add
    rw [hconst, poisIID_const]
  have hstartBellman_add : startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) :=
    checkInterval_startBellman_add (iv := iv) hpD hxS hwbar1 hDcap_le hDcap_nt hdcap_nn hsCap_nn h1tD_pos hbinD_nn
      hbinD_le hμD_pos htD1 hdcap_sub_mono hpoisDelta_ge hpois_sub hloss_le hexc_le hDcap_rat hdlb0
  -- Term B: `hExtraRate` bound (`hRat`)
  have hh_le : (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) :=
    checkInterval_hh_le hHD hk4 hb32 hpE hnearTabs hp1Tabs hxHi hxS h2xHi hwbar1 hxlw_le hxlw16 hLmax_le
      hS_mul_ν hP_start hmeanP_mul_nn h1tE_pos hS_pos hνR hbinE_nn hwMin16 hpf_nn hwMin_nn
      hpf_ge hwMin_ge hB_le_bud hsCap_nn hdcap_nn hdeltaCap_eq hhBr1B hhBr1P hhBr2B hhBr2P
  -- Term C: `covFnW x (H0.LmaxOf x)` bound (`covRat`)
  have hcov_le : (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (covFnW x (H0.LmaxOf x)) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) :=
    covQuad_startVal_le hHD hk4 hpE hxHi hLmax_le hwbar1 hxlw_le hxlw16 hS_pos hS_mul_ν hνR
  -- Term D: `gNew B_min` bound (`gNewRat`)
  have hgNew_le : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
    have hg_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (gNew B_min) x ≤
        ENNReal.ofReal ((meanP_mul * (1 + ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561)) : ℚ) : ℝ) := by
      have hfun : gNew B_min = fun d => (1 + ((forsTrees + 1 : ℕ) : ℝ≥0∞) * deltaCap B_min) * price d :=
        funext fun d => by unfold gNew; push_cast; ring
      rw [hfun, startVal_const_mul, ← mul_assoc, mul_comm ((2 ^ digestBits : ℕ) : ℝ≥0∞), mul_assoc, hdeltaCap_eq]
      calc (1 + ((forsTrees + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (dcap : ℝ)) *
            (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x)
          ≤ (1 + ((forsTrees + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (dcap : ℝ)) * ENNReal.ofReal (meanP_mul : ℝ) :=
            mul_le_mul_right hP_start _
        _ = ENNReal.ofReal ((meanP_mul * (1 + ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561)) : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_natCast (forsTrees + 1),
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Nat.cast_nonneg _) hdcap_nn),
              ← ENNReal.ofReal_mul (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hdcap_nn))]
            congr 1; simp only [dcap, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]; ring
    calc (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x)
        = ((x : ℝ≥0∞) * ν) * ((landing * H0.wbarOf x) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (gNew B_min) x)) := by
          calc _ = (x : ℝ≥0∞) * (landing * H0.wbarOf x * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) (gNew B_min) x)) := by
                rw [mul_comm ν, hS_mul_ν, one_mul]
            _ = _ := by ring
      _ ≤ ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal ((meanP_mul * (1 + ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561)) : ℚ) : ℝ)) :=
          mul_le_mul_right (mul_le_mul' hlw_le hg_start) _
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
          rw [← ENNReal.ofReal_mul hlw_nn, mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [gNewRat, hub, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]; ring
  -- Term E: `x * x * ν * landing * wbar * price` bound (`price2Rat`)
  have hprice2_le : (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) := by
    have hxν_le : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
    calc (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x)
        = ((x : ℝ≥0∞) * ν) * (((x : ℝ≥0∞) * ν) * (landing * H0.wbarOf x) *
            (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x)) := by
          calc _ = (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x *
                ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) price x)) := by
                rw [mul_comm ν, hS_mul_ν, one_mul]
            _ = _ := by ring
      _ ≤ ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal (meanP_mul : ℝ)) :=
          mul_le_mul_right (mul_le_mul' (mul_le_mul' hxν_le hlw_le) hP_start) _
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) := by
          have huHi_nn : (0 : ℝ) ≤ uHi := by simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
          rw [← ENNReal.ofReal_mul huHi_nn, ← ENNReal.ofReal_mul (mul_nonneg huHi_nn hlw_nn),
            mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [price2Rat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring
  -- Term F: `cNearDrop` bound (`nearDropRat`)
  have hnearDrop_le : (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) := by
    have hcnd : cNearDrop = ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) := by
      unfold cNearDrop digestAttemptLimit
      rw [hνR, two_pow_eq_ofReal 32, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hcnd, hdeltaCap_eq]
    refine le_of_eq ?_
    calc (x : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) * (s_cap + 3 * ENNReal.ofReal (dcap : ℝ)) * ν)
        = ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) * ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ)) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hsCap_nn (by positivity),
            show (sCap : ℝ) + 3 * (dcap : ℝ) = ((sCap + 3 * dcap : ℚ) : ℝ) by simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]]
          ring
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [nearDropRat, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]; ring
  -- Combine ALL terms in `small_seedFree_boundBellman` and invoke `cHit_slack_absorb`!
  have hfail_coef : ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
      ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) :=
    checkInterval_fail_coef (by omega)
  set RHS : ℝ≥0∞ := (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (targetRat : ℝ) +
    lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail
  have hc_pos : cHit ≠ 0 := by
    unfold cHit digestAttemptLimit
    rw [GraphView.card_randomness, digestBits_eq, two_pow_eq_ofReal 32, two_pow_eq_ofReal 160,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact (ENNReal.ofReal_pos.2 (by
      have hpow : (2 : ℝ) ^ 160 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 128 := by rw [← pow_add]
      have : (2 : ℝ) ^ 32 / (2 : ℝ) ^ 160 = 1 / (2 : ℝ) ^ 128 := by
        rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 128 ≠ 0)]
      rw [this]; norm_num)).ne'
  have hc_nt : cHit ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top cHit_le_one
  have hstep_seed : ∀ gs : Absorb.STab,
      Pr{let r ← seedFreeExperiment (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary))) Q}[Win r] ≤ RHS / cHit := by
    intro gs
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_nt), mul_comm]
    have hbell := small_seedFree_boundBellman hb0 (Memo.memoAdv (Absorb.absorb gs adversary))
      (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hax
      (H0.wbarOf x) (H0.LmaxOf x) s_cap B_min hfair_x hbp
    refine hbell.trans ?_
    -- Cancel `(2 * x * ν) * ofReal dlbRat` after adding it to both sides!
    have hfin_dlb : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top (by rw [h2xν_eq]; exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [← ENNReal.add_le_add_iff_right hfin_dlb]
    have hrat_sum : ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) + ENNReal.ofReal (hRat : ℝ) +
        ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) + ENNReal.ofReal (price2Rat : ℝ) +
        ENNReal.ofReal (nearDropRat : ℝ) ≤
        ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ) :=
      checkInterval_rat_sum (xlw := xlw) (dlbRat := dlbRat) hHD hk4 hb32 hpE hnearTabs hp1Tabs hub hbHi0
        hlw_nn hmeanP_mul_nn h1tE_pos hloss_nn hexc_nn hdlb0 hS_pos hbinE_nn hsCap_nn hdcap_nn hqQ
    calc _ = (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
          (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min) x) +
          (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (covFnW x (H0.LmaxOf x)) x) +
          (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x) +
          (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) +
          (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν +
          (((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
            ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)) * expectedFail := by ring
      _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hstartBellman_add hh_le) hcov_le) hgNew_le) hprice2_le) hnearDrop_le) le_rfl) le_rfl)
          (mul_le_mul_left hfail_coef _)
      _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) +
            ENNReal.ofReal (hRat : ℝ) + ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) +
            ENNReal.ofReal (price2Rat : ℝ) + ENNReal.ofReal (nearDropRat : ℝ)) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail := by ring
      _ ≤ (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ)) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_right hrat_sum _) le_rfl) le_rfl) le_rfl
      _ = RHS + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by simp only [RHS]; ring
  exact (Det.forgeAdvantage_le_seedFree adversary Q hbound (RHS / cHit) hstep_seed).trans
    (cHit_slack_absorb hx1 hxHi h2xHi hN38 (RHS / cHit) (le_of_eq (ENNReal.mul_div_cancel hc_pos hc_nt)))

set_option maxHeartbeats 1200000 in
/-- Soundness of one interval certificate `iv` for any `x ∈ [iv.xLo, iv.xHi]`. -/
theorem checkInterval_sound [Params] (hb0 : 0 < keptHeight topLayer)
    (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees) (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (hnb : neighborBound + 1 = 1561) {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits) (hN38 : signatureLimit < 2 ^ 38)
    {envE envD : PoisEnvCert} (hpE : PoisEnvProps envE) (hpD : PoisEnvProps envD)
    {exactN6 : Option ExactN6Cert}
    (hN6 : (match exactN6 with | none => true | some n6 => checkExactN6 digestBits totalHeight subtreeHeight forsTrees forsHeight signatureLimit envE.kMax n6) = true)
    {excTabs nearTabs p1Tabs : List HingeTableCert} {deltaCands : List DeltaCandCert}
    (hexcTabs : ∀ t ∈ excTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 exactN6.isSome envE t = true)
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 false envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkProbTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert}
    (hok : checkInterval digestBits v totalHeight subtreeHeight forsTrees forsHeight signatureLimit
      envE envD exactN6 excTabs nearTabs p1Tabs deltaCands iv = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary a) (hax : a + verifierHashCalls ≤ x) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  -- Unpack `checkInterval` cleanly
  unfold checkInterval at hok
  dsimp only at hok
  -- Common abbreviations
  set S : ℚ := (2 : ℚ) ^ digestBits
  set uLo : ℚ := (iv.xLo : ℚ) / S
  set uHi : ℚ := (iv.xHi : ℚ) / S
  set Mscan := scanMb totalHeight subtreeHeight
  set lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
  set denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  set lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  set xlw : ℚ := (iv.xHi : ℚ) * lwHi
  set binE : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envE.kMax + 1)
  set binD : ℚ := expUp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw) 12 64 / (binTilt digestBits iv.xHi : ℚ) ^ (envD.kMax + 1)
  set excTab := excTabs.getD iv.excIdx ⟨0, []⟩
  set bStar := excTab.thr
  set cStar := bStar / (1 - bStar / S) - 1
  set bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  set excCells : ℚ := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := (excTab.certs.getD i defChernoff).val
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
        1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 12 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  set excRest : ℚ := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  set excN6 : ℚ := excN6Val digestBits totalHeight subtreeHeight forsTrees forsHeight iv.xLo bStar bLoUb uLo binE exactN6
  set excRatBase : ℚ := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo)
  set excRat : ℚ := excRatBase + excN6
  set lossRat : ℚ := (1 - iv.bLo) / (2 * uLo)
  set meanP_mul : ℚ := envE.meanPTot / (1 - envE.tail) + S * binE
  set gNewRat : ℚ := (lwHi / 2) * (meanP_mul * (1 + (if iv.useBellman then ((forsTrees + 1 : ℕ) : ℚ) * (iv.bHi / 1561) else 0)))
  set price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
  set pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
  set wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  set wMinLo : ℚ := 1 / expUp wMinArg 10 64
  set covAQ : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S
  set c1Q : ℚ := (2 : ℚ) - (1 : ℚ) / (2 : ℚ) ^ (totalHeight - subtreeHeight)
  set l1Q : ℚ := covAQ + uHi * c1Q
  set targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  -- Extract `okCommon` from either branch
  have hok_common :
      1 ≤ iv.xLo ∧ iv.xLo ≤ iv.xHi ∧ 2 * iv.xHi < 2 ^ digestBits ∧
      iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ digestBits ∧
      ((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw < 4096 ∧ wMinArg < 16 ∧ iv.excIdx < excTabs.length ∧
      0 ≤ bStar ∧ bStar < S ∧ 0 ≤ cStar ∧ uLo * cStar < 16 ∧
      (cStar ≤ 1 ∨ (1 - uLo) * expUp (uLo * cStar) 14 64 ≤ 1) ∧
      0 ≤ iv.bLo ∧ (iv.bLo ≤ (1 - uLo) * (1 - uLo) ∨ ((iv.xLo : ℚ) / (S - 1) < 16 ∧ iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo)) ∧
      0 ≤ iv.bHi ∧ (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi) ∨ ((iv.xHi : ℚ) / (S - 1) < 16 ∧ iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi))) ∧
      (∀ i < envE.cells.length, (excTab.certs.getD i defChernoff).val < S - bStar) ∧
      (∀ n6, exactN6 = some n6 →
        (lawY forsTrees 6 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) + n6.meanRest < S - bStar ∧
        (lawY forsTrees 7 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) + n6.meanRest < S - bStar) := by
    have hsplit : (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ digestBits) &&
      decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ digestBits) &&
      decide (((binTilt digestBits iv.xHi - 1 : ℕ) : ℚ) * xlw < 4096) && decide (wMinArg < 16) && decide (iv.excIdx < excTabs.length) &&
      decide (0 ≤ bStar) && decide (bStar < S) && decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
      (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 14 64 ≤ 1)) &&
      decide (0 ≤ iv.bLo) &&
      (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
        (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 14 64 ≤ 1 - uLo))) &&
      decide (0 ≤ iv.bHi) &&
      (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
        (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 14 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
      ((List.range envE.cells.length).all fun i =>
        decide ((excTab.certs.getD i defChernoff).val < S - bStar)) &&
      okExactN6 digestBits totalHeight forsTrees forsHeight bStar S exactN6) = true := by
      by_cases hub : iv.useBellman = true
      · simp only [hub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have h1 := ((Bool.and_eq_true _ _).mp hok).1
        have h2 := ((Bool.and_eq_true _ _).mp h1).1
        have h3 := ((Bool.and_eq_true _ _).mp h2).1
        have h4 := ((Bool.and_eq_true _ _).mp h3).1
        have h5 := ((Bool.and_eq_true _ _).mp h4).1
        have h6 := ((Bool.and_eq_true _ _).mp h5).1
        have h7 := ((Bool.and_eq_true _ _).mp h6).1
        have h8 := ((Bool.and_eq_true _ _).mp h7).1
        have h9 := ((Bool.and_eq_true _ _).mp h8).1
        have h10 := ((Bool.and_eq_true _ _).mp h9).1
        have h11 := ((Bool.and_eq_true _ _).mp h10).1
        have h12 := ((Bool.and_eq_true _ _).mp h11).1
        have h13 := ((Bool.and_eq_true _ _).mp h12).1
        exact ((Bool.and_eq_true _ _).mp h13).1
      · have hubf : iv.useBellman = false := Bool.eq_false_iff.2 hub
        simp only [hubf, Bool.not_false, ↓reduceIte] at hok
        exact ((Bool.and_eq_true _ _).mp hok).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsplit
    rcases hsplit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
      h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      fun i hi => of_decide_eq_true (list_all_range_iff.1 h17 i hi), ?_⟩
    intro n6 hopt
    rw [hopt] at h18
    simpa only [okExactN6, Bool.and_eq_true, decide_eq_true_eq] using h18
  rcases hok_common with ⟨hxLo1, hxLoHi, h2xHi, hfairHi_q, hxlw16, hwMin16, hexcIdx, hbStar0, hbStarS,
    hcStar0, huc16, hucChk, hbLo0, hbLoChk, hbHi0, hbHiChk, ha0lt, hN6_lt⟩
  have hMscan_eq : Mscan = H0.scanM := rfl
  have hlmax_eq : lmaxHi = H0.LmaxOf iv.xHi := rfl
  have hfairHi : iv.xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf iv.xHi + (2 * H0.scanM - 1) ≤ 2 ^ digestBits := by
    rwa [← hMscan_eq, ← hlmax_eq]
  have ⟨hLmax_le, hfair_x, hlw_le'⟩ := wbarOf_mul_landing_le hxHi hfairHi
  have hlw_le : landing * H0.wbarOf x ≤ ENNReal.ofReal (lwHi : ℝ) := by
    simpa only [lwHi, denHi, S, hMscan_eq, hlmax_eq] using hlw_le'
  have hwbar1 : H0.wbarOf x ≤ 1 := hfair_x.1
  have hx1 : 1 ≤ x := by omega
  have hxS : (x : ℝ) < spaceReal := by unfold spaceReal; exact_mod_cast (by omega : x < 2 ^ digestBits)
  have hxLoS : (iv.xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hxLo) hxS
  have hxHiS : (iv.xHi : ℝ) < spaceReal := by unfold spaceReal; exact_mod_cast (by omega : iv.xHi < 2 ^ digestBits)
  have hS_pos : (0 : ℝ) < S := by unfold S; positivity
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_e_pos hS_e_nt]
  have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
    rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
    congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
  have h2xν_eq : 2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) := by
    rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hlw_nn : (0 : ℝ) ≤ lwHi := by
    have hM1 : (1 : ℝ) ≤ H0.scanM := by exact_mod_cast H0.scanM_pos
    have hden_pos : (0 : ℝ) < denHi := by
      have : (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) < 2 ^ digestBits := by
        have := H0.scanM_pos; omega
      simp only [denHi, S, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
      have hR : ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℝ) < (2 : ℝ) ^ digestBits := by exact_mod_cast this
      linarith only [hR]
    simp only [lwHi, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast]
    exact div_nonneg (by rw [hMscan_eq]; linarith only [hM1]) (mul_nonneg (by rw [hMscan_eq]; linarith only [hM1]) hden_pos.le)
  have hxlw_le : (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ) := by
    have h1 : (landing * H0.wbarOf x).toReal ≤ (lwHi : ℝ) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlw_le
      rwa [ENNReal.toReal_ofReal hlw_nn] at hto
    calc (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (iv.xHi : ℝ) * (lwHi : ℝ) :=
          mul_le_mul (by exact_mod_cast hxHi) h1 ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      _ = (xlw : ℝ) := by simp only [xlw, Rat.cast_mul, Rat.cast_natCast]
  -- Common bounds: `lossRat`, `excRat`, `meanP_mul`, `meanC_mul`
  have hbLo_le : ENNReal.ofReal (iv.bLo : ℝ) ≤ budget 0 iv.xLo := by
    rcases hbLoChk with hber | ⟨harg, hexp⟩
    · exact budget_zero_ge_bernoulli hxLoS hber
    · exact budget_zero_ge_expUp hxLoS hbLo0 harg hexp
  have hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) := by
    have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hxS)
    have hB1Lo : budget 0 iv.xLo ≤ 1 := budget_le_one 0 iv.xLo (by simpa using hxLoS)
    have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
    have hBLo_nt : budget 0 iv.xLo ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1Lo
    rw [h2xν_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hL : 1 - budget 0 x = ENNReal.ofReal (1 - (budget 0 x).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hB_nt]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg]
    rw [hL]; refine ENNReal.ofReal_le_ofReal ?_
    have hanti := one_sub_budget_div_anti hxLo1 hxLo hxS
    have hbLo_toR : (iv.bLo : ℝ) ≤ (budget 0 iv.xLo).toReal := by
      have h := ENNReal.toReal_mono hBLo_nt hbLo_le
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hbLo0)] at h
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
    have h1 : 1 - (budget 0 x).toReal ≤ ((x : ℝ) / (iv.xLo : ℝ)) * (1 - (iv.bLo : ℝ)) := by
      have h2 : (1 - (budget 0 x).toReal) / (x : ℝ) ≤ (1 - (iv.bLo : ℝ)) / (iv.xLo : ℝ) :=
        hanti.trans (div_le_div_of_nonneg_right (by linarith only [hbLo_toR]) hxLo_pos.le)
      rw [div_le_iff₀ hx_pos] at h2; calc _ ≤ _ := h2
        _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    simp only [lossRat, uLo, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    field_simp [hxLo_pos.ne', hS_pos.ne']
  have hexcTab_mem : excTab ∈ excTabs := by
    rw [show excTab = excTabs[iv.excIdx]'hexcIdx from List.getD_eq_getElem _ _ hexcIdx]
    exact List.getElem_mem hexcIdx
  have ⟨_, hexc_len, hexc_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 exactN6.isSome hpE excTab (hexcTabs excTab hexcTab_mem)
  have hexc_base : startVal (H0.wbarOf x) (if exactN6.isSome then excFnCap5 x else excFn x) x ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRatBase : ℝ) :=
    excRat_sound hHD exactN6.isSome hpE hexc_len hexc_ok hxLo1 hxLo hxHi h2xHi hwbar1 hxlw_le hxlw16
      hbStar0 hbStarS hcStar0 huc16 hucChk ha0lt
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * H0.wbarOf x).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw_le)
  have hbinE_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (binExp_le le_rfl hxlw_nn hxlw16)) (by positivity)
  have hbUb_nn' : (0 : ℝ) ≤ bLoUb := by
    have huR : (iv.xLo : ℝ) / (S : ℝ) = (uLo : ℝ) := by simp only [uLo, Rat.cast_div, Rat.cast_natCast]
    have h1u : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
      rw [← huR, sub_nonneg, div_le_one hS_pos]; unfold S; exact_mod_cast (by omega : iv.xLo ≤ 2 ^ digestBits)
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 (by unfold uLo S; positivity)
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u (by linarith only [he1])
  have h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith only [hlt1]
  have hexcBase_nn : (0 : ℝ) ≤ excRatBase := by
    have hrest_nn : (0 : ℝ) ≤ excRest := by
      dsimp only [excRest]; split_ifs
      · rw [Rat.cast_mul]; exact mul_nonneg hbUb_nn' (by exact_mod_cast hpE.hrestProb_nn)
      · rw [Rat.cast_mul]; exact mul_nonneg (by unfold uLo S; positivity) (by exact_mod_cast hpE.hrestP_nn)
    have hcells_nn : (0 : ℝ) ≤ excCells := by
      simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      exact excCells_term_nonneg iv.xLo (env_cellP_nonneg hpE hi')
        (div_nonneg (hexc_ok i hi').1 (sub_nonneg.2 hbStarS.le)) ((div_lt_one (sub_pos.2 hbStarS)).2 (ha0lt i hi'))
    simp only [excRatBase, uLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_nonneg (add_nonneg (div_nonneg (add_nonneg (mul_nonneg hbUb_nn' hcells_nn) hrest_nn) h1tE_pos.le) hbinE_nn)
      (by positivity)
  have hexcN6_nn : (0 : ℝ) ≤ excN6 := by
    cases hopt : exactN6 with
    | none => simp [excN6, excN6Val, hopt]
    | some n6 =>
        simp only [hopt] at hN6
        have ⟨hN6_6, hN6_7⟩ := hN6_lt n6 hopt
        have ⟨_, _, hp6_0, _, hp7_0, _, hp8_0, _, hmr_0, _, hp8g_0, _⟩ := checkExactN6_sound hHD envE.kMax n6 hN6
        have hf6_nn := classLawExc_nonneg digestBits totalHeight forsTrees forsHeight 6 iv.xLo hk4 hbStar0 hbStarS hmr_0 hN6_6
        have hf7_nn := classLawExc_nonneg digestBits totalHeight forsTrees forsHeight 7 iv.xLo hk4 hbStar0 hbStarS hmr_0 hN6_7
        have ht8_nn' : (0 : ℝ) ≤ ((if bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge ≤ uLo * n6.price8Ge then
            bLoUb * (2 ^ subtreeHeight : ℚ) * n6.pBin8Ge else uLo * n6.price8Ge : ℚ) : ℝ) := by
          split_ifs
          · simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
            exact mul_nonneg (mul_nonneg hbUb_nn' (by positivity)) (by exact_mod_cast hp8_0)
          · simp only [uLo, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
            exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) (by exact_mod_cast hp8g_0)
        simp only [excN6, excN6Val, hopt, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
        refine div_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hbUb_nn' (by positivity))
          (add_nonneg (mul_nonneg (by exact_mod_cast hp6_0) hf6_nn) (mul_nonneg (by exact_mod_cast hp7_0) hf7_nn)))
          ht8_nn') hbinE_nn) ?_
        simp only [uLo, Rat.cast_div, Rat.cast_natCast]; positivity
  have hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
    cases hopt : exactN6 with
    | none =>
        have hbase : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRatBase : ℝ) := by
          simpa [hopt] using hexc_base
        have hrat_eq : excRat = excRatBase := by simp [excRat, excN6, excN6Val, hopt]
        rwa [hrat_eq]
    | some n6 =>
        have hbase : startVal (H0.wbarOf x) (excFnCap5 x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRatBase : ℝ) := by
          simpa [hopt] using hexc_base
        simp only [hopt] at hN6
        have ⟨hN6_6, hN6_7⟩ := hN6_lt n6 hopt
        have hn6_le : startVal (H0.wbarOf x) (excFnGe6 x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excN6 : ℝ) := by
          dsimp only [excN6]; rw [hopt]
          exact excN6_sound hHD hk4 envE.kMax hN6 hxLo1 hxLo hxHi h2xHi hwbar1 hxlw_le hxlw16
            hbStar0 hbStarS hcStar0 huc16 hucChk hN6_6 hN6_7
        calc startVal (H0.wbarOf x) (excFn x) x
            ≤ startVal (H0.wbarOf x) (fun d => excFnCap5 x d + excFnGe6 x d) x :=
              startVal_mono _ (excFn_le_cap5_add_ge6' x) x
          _ = startVal (H0.wbarOf x) (excFnCap5 x) x + startVal (H0.wbarOf x) (excFnGe6 x) x :=
              startVal_add _ _ _ x
          _ ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRatBase : ℝ) +
                (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excN6 : ℝ) := add_le_add hbase hn6_le
          _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
              rw [← mul_add, ← ENNReal.ofReal_add hexcBase_nn hexcN6_nn]
              congr 2; simp only [excRat, Rat.cast_add]
  -- Bound `2^D * startVal wbar price x ≤ ofReal meanP_mul`
  have hμE_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have htE1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have hbinE_le : ENNReal.ofReal (Real.exp (((binTilt digestBits iv.xHi - 1 : ℕ) : ℝ) * ((x : ℝ) * (landing * H0.wbarOf x).toReal)) / (binTilt digestBits iv.xHi : ℝ) ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      (binExp_le hxlw_le hxlw_nn hxlw16) (by positivity)
  have hmeanP_nn : (0 : ℝ) ≤ envE.meanPTot := by
    by_contra hlt; push Not at hlt
    have h0 := hpE.hmeanPTot; rw [ENNReal.ofReal_eq_zero.2 hlt.le] at h0
    have hpos : 0 < poisIID (envMu envE) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 := by
      have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) = fun d => ∑ l : Idx, varMark 0 (marksAt l d) := by
        funext d; exact (sum_varMark_eq hHD 0 d).symm
      rw [hrew, poisIID_sum_marks]
      have hpw1 : 0 < poisW (envMu envE) 1 := by
        rw [poisW_eq_pR, ENNReal.ofReal_pos]; unfold pR
        have hμR : (0 : ℝ) < (envMu envE : ℝ) := by rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
        positivity
      have hterm1 : 0 < poisW (envMu envE) 1 * avgN (varMark 0) 1 0 := by
        refine ENNReal.mul_pos hpw1.ne' ?_
        rw [show avgN (varMark 0) 1 0 = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R 1) ^ forsTrees by
          unfold varMark; simp only [↓reduceIte]; rw [avgN_const_mul, avgN_yM]]
        refine mul_ne_zero (by positivity) (pow_ne_zero _ (ENNReal.ofReal_pos.2 ?_).ne')
        rw [Ψ1R_eq]; simp only [pow_one, _root_.sub_sub_cancel]
        exact div_pos one_pos leavesR_pos
      exact ENNReal.mul_pos (by positivity) (lt_of_lt_of_le hterm1
        (le_tsum (fun n => poisW (envMu envE) n * avgN (varMark 0) n 0) 1)).ne'
    exact hpos.not_ge h0
  have hP_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ) := by
    rw [← startVal_const_mul]
    have hcapP : ∀ d, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d ≤ ENNReal.ofReal (S : ℝ) := fun d =>
      (mul_le_mul_right (price_le_one d) _).trans (le_of_eq (by
        rw [mul_one, two_pow_eq_ofReal]; congr 1; unfold S; push_cast; rfl))
    have hpois := startVal_le_poisIID_mono_mul_tilt (binTilt digestBits iv.xHi) (binTilt_ge1 digestBits iv.xHi) (H0.wbarOf x) hwbar1 x envE.kMax (envMu envE) hμE_pos
      (fun d₁ d₂ hle => mul_le_mul_right (price_mono d₁ d₂ hle) _) hcapP hpE.hpois_tail htE1
    refine hpois.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le)]
    calc _ ≤ ENNReal.ofReal (envE.meanPTot : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal (S : ℝ) * ENNReal.ofReal (binE : ℝ) :=
        add_le_add (ENNReal.div_le_div_right hpE.hmeanPTot _) (mul_le_mul_right hbinE_le _)
      _ = ENNReal.ofReal (meanP_mul : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1tE_pos, ← ENNReal.ofReal_mul hS_pos.le,
          ← ENNReal.ofReal_add (div_nonneg hmeanP_nn h1tE_pos.le) (mul_nonneg hS_pos.le hbinE_nn)]
        congr 1; simp only [meanP_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
  have hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul := by
    simp only [meanP_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
    exact add_nonneg (div_nonneg hmeanP_nn h1tE_pos.le) (mul_nonneg hS_pos.le hbinE_nn)
  have hloss_nn : (0 : ℝ) ≤ lossRat := by
    have h1 : (iv.bLo : ℝ) ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hbLo_le.trans (budget_le_one 0 iv.xLo (by simpa using hxLoS)))
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hbLo0), ENNReal.toReal_one] at this
    simp only [lossRat, uLo, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_nonneg (by linarith only [h1]) (by positivity)
  have hexc_nn : (0 : ℝ) ≤ excRat := by
    simp only [excRat, Rat.cast_add]; exact add_nonneg hexcBase_nn hexcN6_nn
  -- Now split on `iv.useBellman`!
  cases hub : iv.useBellman
  · -- Branch 1: Pure `RouteOnlyA` (`!iv.useBellman`)
    simp only [hub, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hsum_le : lossRat + excRat + gNewRat ≤ targetRat := hok.2
    set RHS : ℝ≥0∞ := (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (targetRat : ℝ) +
      lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail
    have hc_pos : cHit ≠ 0 := by
      unfold cHit digestAttemptLimit
      rw [GraphView.card_randomness, digestBits_eq, two_pow_eq_ofReal 32, two_pow_eq_ofReal 160,
        ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      exact (ENNReal.ofReal_pos.2 (by
        have hpow : (2 : ℝ) ^ 160 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 128 := by rw [← pow_add]
        have : (2 : ℝ) ^ 32 / (2 : ℝ) ^ 160 = 1 / (2 : ℝ) ^ 128 := by
          rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 128 ≠ 0)]
        rw [this]; norm_num)).ne'
    have hc_nt : cHit ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top cHit_le_one
    have hstep_seed : ∀ gs : Absorb.STab,
        Pr{let r ← seedFreeExperiment (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary))) Q}[Win r] ≤ RHS / cHit := by
      intro gs
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_nt), mul_comm]
      have honlyA := large_seedFree_boundOnlyA hb0 (Memo.memoAdv (Absorb.absorb gs adversary))
        (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hax
        (fun _ _ _ _ _ hprep => targetingAll _ _ _ _ _ hprep)
        (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep)
        (H0.wbarOf x) (H0.LmaxOf x) hfair_x hxS
      refine honlyA.trans ?_
      have hstartA : startVal (H0.wbarOf x) (onlyAFn x) x ≤
          (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ)) := by
        have hfun : onlyAFn x = fun d => (1 - budget 0 x) + excFn x d := funext (onlyAFn_eq_add_excFn hxS)
        rw [hfun, startVal_add, startVal_const _ hwbar1, mul_add]
        exact add_le_add hloss_le hexc_le
      have hgNew_le : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
        have h1 : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) =
            (x : ℝ≥0∞) * ν * ((landing * H0.wbarOf x) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x)) := by
          calc (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x)
              = (x : ℝ≥0∞) * (landing * H0.wbarOf x * (1 * startVal (H0.wbarOf x) price x)) := by rw [one_mul]
            _ = (x : ℝ≥0∞) * (landing * H0.wbarOf x * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) price x)) := by
                rw [mul_comm ν, hS_mul_ν]
            _ = _ := by ring
        rw [h1]
        calc _ ≤ (x : ℝ≥0∞) * ν * (ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal (meanP_mul : ℝ)) :=
              mul_le_mul_right (mul_le_mul' hlw_le hP_start) _
          _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
              rw [← ENNReal.ofReal_mul hlw_nn, mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
              congr 1
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; simp only [gNewRat, hub, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
              ring
      have hgNew_nn : (0 : ℝ) ≤ gNewRat := by
        simp only [gNewRat, hub, Bool.false_eq_true, ↓reduceIte, add_zero, mul_one, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
        exact mul_nonneg (div_nonneg hlw_nn (by norm_num)) hmeanP_mul_nn
      have hfail_le : ((x + signatureLimit : ℕ) : ℝ≥0∞) * expectedFail ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        mul_le_mul_left (by exact_mod_cast (by omega : x + signatureLimit ≤ 4 * (x + signatureLimit))) _
      calc (startVal (H0.wbarOf x) (onlyAFn x) x + (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) +
              lam (H0.LmaxOf x) 0 x) + ((x + signatureLimit : ℕ) : ℝ≥0∞) * expectedFail
          ≤ ((2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ)) +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) + lam (H0.LmaxOf x) 0 x) +
              ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
            add_le_add (add_le_add (add_le_add hstartA hgNew_le) le_rfl) hfail_le
        _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((lossRat + excRat + gNewRat : ℚ) : ℝ) +
              lam (H0.LmaxOf x) 0 x + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail := by
            rw [← mul_add, ← ENNReal.ofReal_add hloss_nn hexc_nn, ← ENNReal.ofReal_add (add_nonneg hloss_nn hexc_nn) hgNew_nn]
            simp only [Rat.cast_add]
        _ ≤ RHS := (add_le_add (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by exact_mod_cast hsum_le)) _) le_rfl) le_rfl).trans
              (add_le_add le_self_add le_rfl)
    exact (Det.forgeAdvantage_le_seedFree adversary Q hbound (RHS / cHit) hstep_seed).trans
      (cHit_slack_absorb hx1 hxHi h2xHi hN38 (RHS / cHit) (le_of_eq (ENNReal.mul_div_cancel hc_pos hc_nt)))
  · -- Branch 2: Full `RouteBellman` (`iv.useBellman = true`)
    simp only [hub, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hxLo2⟩, hbHi_pos⟩, hrCap0⟩, _⟩, hccArg16⟩, hbpA⟩, hbpB⟩,
      hhBr1B⟩, hhBr1P⟩, hhBr2B⟩, hhBr2P⟩, hokCands⟩, hdlb0⟩, hsum_le⟩
    set ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    set ccLo : ℚ := 1 / expUp ccArg 10 64
    set dcap : ℚ := iv.bHi / 1561
    set sCap : ℚ := iv.rCap * iv.bHi
    set nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    set p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    set useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length) &&
      decide (nearTab.thr = p1Tab.thr)
    set p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    set p1Hinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i defChernoff).val).sum
        (nearCells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    set p1Prob : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i defChernoff).val).sum
        (p1Cells + envE.restProb) / (1 - envE.tail) + binE
      else 1
    set hRat : ℚ := (uHi * p1Hinge + (l1Q + uHi * p1Thr) * p1Prob) / 2
    set covCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let c := envE.cells.getD i defUCell
      let m := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let v := cellVarHi digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE c
      let lin := (covAQ / 2 + uHi * c1Q / 6) * (uHi * m) + (uHi * uHi / 6) * (m * m + v)
      p * (if lin ≤ 1 then lin else 1)).sum
    set covRat : ℚ := ((covCells + envE.restProb) / (1 - envE.tail) + binE) / 2
    set uHi1 : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S
    set dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      envD.cellPLo.getD i 0 * (iv.bHi / 1561) *
        staircaseVal uHi1 iv.jDel deltaCands 0 (iv.candChoices.getD i [])).sum
    set dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    set dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * uHi1))
    set dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    set nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    have hhBr2B' : l1Q + uHi * p1Thr ≤ wMinLo * pfLo * iv.bHi := by
      dsimp only [p1Thr]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]; exact hhBr2B
    have hhBr2P' : l1Q + uHi * p1Thr + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo := by
      dsimp only [p1Thr]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]; exact hhBr2P
    have hqQ : lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat := by
      dsimp only [hRat, p1Hinge, p1Prob, p1Thr]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]
      exact hsum_le
    exact checkInterval_sound_bellman (excRat := excRat) (lossRat := lossRat) hb0 hHD hk4 hb32 hnb hv hvS hN38 hpE hpD
      hnearTabs hp1Tabs hdeltaCands hub Q hQ a x hxLo hxHi adversary hbound hown hax hwbar1 hx1 hxS hxHiS hS_mul_ν
      h2xHi hbHi0 hLmax_le hfair_x hloss_le hexc_le h1tE_pos hloss_nn hexc_nn hxLo2 hbHi_pos hrCap0
      hokCands hlw_le hS_pos hνR h2xν_eq hlw_nn hxlw_le hxlw_nn hbinE_nn hP_start hmeanP_mul_nn
      hxlw16 hwMin16 hbHiChk hccArg16 hbpA hbpB hhBr1B hhBr1P hhBr2B' hhBr2P' hdlb0 hqQ

end Interval

/-! ### Section 5: Interval Covering and `det_small_caseUnified` -/

section UnifiedClosing

theorem checkIntervalsCover_sound (qCut : ℕ) : ∀ (cur : ℕ) (ivs : List IntervalCert),
    checkIntervalsCover qCut cur ivs = true →
    ∀ x : ℕ, cur ≤ x → x ≤ qCut → ∃ iv ∈ ivs, iv.xLo ≤ x ∧ x ≤ iv.xHi
  | cur, [], hok, x, hcur, hq => by
      simp only [checkIntervalsCover, decide_eq_true_eq] at hok; omega
  | cur, iv :: rest, hok, x, hcur, hq => by
      simp only [checkIntervalsCover, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hlo, hhi⟩, hrest⟩
      by_cases hle : x ≤ iv.xHi
      · exact ⟨iv, List.mem_cons_self .., by omega, hle⟩
      · obtain ⟨iv', hmem, h1, h2⟩ := checkIntervalsCover_sound qCut (iv.xHi + 1) rest hrest x (by omega) hq
        exact ⟨iv', List.mem_cons_of_mem _ hmem, h1, h2⟩

/-- Main unified small-budget theorem covering every `x ∈ [1, cert.qCut]`. -/
theorem det_small_caseUnified [Params] (hb0 : 0 < keptHeight topLayer) (D v H b k a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ D) (hnb : neighborBound + 1 = 1561)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N)
    (cert : UnifiedCert) (hok : checkUnifiedCert D v H b k a N cert = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (own x : ℕ) (hx1 : 1 ≤ x) (hxCut : x ≤ cert.qCut)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary own) (hax : own + verifierHashCalls ≤ x) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  subst hD hH hb hk ha hN
  unfold checkUnifiedCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHD, hk4⟩, _⟩, hEnvE⟩, hEnvD⟩, hN6⟩, hExc⟩, hNear⟩, hP1⟩, hDC⟩, hCov⟩, hIvs⟩
  have hpE := checkPoisEnv_sound hHD cert.envExc hEnvE
  have hpD := checkPoisEnv_sound hHD cert.envDelta hEnvD
  have hb32 : 2 ^ subtreeHeight < 2 ^ 32 := hpE.hb32
  have hN38 : signatureLimit < 2 ^ 38 := hpE.hN38
  obtain ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩ := checkIntervalsCover_sound cert.qCut 1 cert.intervals hCov x hx1 hxCut
  rw [List.all_eq_true] at hExc hNear hP1 hDC hIvs
  exact checkInterval_sound hb0 hHD hk4 hb32 hnb hv hvS hN38 hpE hpD hN6 hExc hNear hP1 hDC (hIvs iv hiv_mem)
    Q hQ own x hiv_lo hiv_hi adversary hbound hown hax

end UnifiedClosing

end leanSphincs.Security.Unified
