module

public import Proof.Adaptive.Numbers
public import Proof.Adaptive.Rom
public import Proof.Adaptive.Transfer

@[expose] public section

/-! The assembly of the adaptive signing bound: the random-oracle bound `rom_adaptive_le` carried to the
spec (`Spec.signsWithin_of_rom`), with a certificate over `limit + 1` signatures, gives the failure
`(q + 1) · 2^-160`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- A probability is at most one, so a bound `f` gives every bound `g` above `min 1 f`. -/
theorem _root_.leanSphincs.Transfer.SignsWithinOnPaths.of_min_le
    {scheme : SignatureScheme Seed PublicKey SecretKey Message Signature}
    {maxSignings calls : ℕ} {f g : ℕ → ℝ≥0∞} (h : Transfer.SignsWithinOnPaths scheme maxSignings calls f)
    (hfg : ∀ q, min 1 (f q) ≤ g q) : Transfer.SignsWithinOnPaths scheme maxSignings calls g :=
  fun q adversary hq hN ↦ (le_min (prEvent_le_one _) (h q adversary hq hN)).trans (hfg q)

end leanSphincs.Model

namespace leanSphincs.Spec

open Model Signing

/-- The failure of the assembly is at most `(q + 1) · 2^-160`: below `2^160` own calls, `q + 1` times
`(N + 1) b + 2^-180`; from `2^160` on, the right side is at least one. -/
theorem min_failure_le {N H : ℕ} {b : ℝ≥0∞} (hH : H < 2 ^ 160)
    (hb : ((N + 1 : ℕ) : ℝ≥0∞) * b + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160) (q : ℕ) :
    min 1 (((q + N + 1 : ℕ) : ℝ≥0∞) * b + ((q + H : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      ((q : ℝ≥0∞) + 1) * 2⁻¹ ^ 160 := by
  rcases lt_or_ge q (2 ^ 160) with hq | hq
  · refine min_le_of_right_le ?_
    have h1 : ((q + N + 1 : ℕ) : ℝ≥0∞) * b ≤ ((q : ℝ≥0∞) + 1) * (((N + 1 : ℕ) : ℝ≥0∞) * b) := by
      rw [← mul_assoc]
      gcongr
      have : q + N + 1 ≤ (q + 1) * (N + 1) := by nlinarith
      exact_mod_cast this
    have hqH : (q + H) ^ 2 ≤ 2 ^ 322 :=
      calc (q + H) ^ 2 ≤ (2 ^ 161) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 2 ^ 322 := by rw [← pow_mul]
    have h2 : ((q + H : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ ((q : ℝ≥0∞) + 1) * 2⁻¹ ^ 180 := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) le_add_self)
      rw [ENNReal.div_le_iff (by positivity) (by simp)]
      calc ((q + H : ℕ) : ℝ≥0∞) ^ 2 ≤ 2 ^ 322 := by exact_mod_cast hqH
        _ ≤ 2 ^ 329 := pow_le_pow_right₀ one_le_two (by norm_num)
        _ = 2⁻¹ ^ 180 * 2 ^ 509 := by
          rw [show (2 : ℝ≥0∞) ^ 509 = 2 ^ 180 * 2 ^ 329 by rw [← pow_add], ← mul_assoc, ← mul_pow,
            ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]
    calc _ ≤ ((q : ℝ≥0∞) + 1) * (((N + 1 : ℕ) : ℝ≥0∞) * b) + ((q : ℝ≥0∞) + 1) * 2⁻¹ ^ 180 :=
          add_le_add h1 h2
      _ = ((q : ℝ≥0∞) + 1) * (((N + 1 : ℕ) : ℝ≥0∞) * b + 2⁻¹ ^ 180) := (mul_add _ _ _).symm
      _ ≤ _ := by gcongr
  · refine min_le_of_left_le ?_
    have h : (2 : ℝ≥0∞) ^ 160 ≤ (q : ℝ≥0∞) + 1 := by
      have : ((2 ^ 160 : ℕ) : ℝ≥0∞) ≤ ((q + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
      rwa [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    calc (1 : ℝ≥0∞) = 2 ^ 160 * 2⁻¹ ^ 160 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow]
      _ ≤ _ := by gcongr

/-- A certificate over `limit + 1` signatures for the parameters of a profile gives its signing
bound, with `T` search queries over the fixed part of a signature. -/
theorem signsWithin_of_certificateN (p : Profile) (T : ℕ) {z Mg Mc : ℝ≥0∞} (hz : 1 ≤ z)
    (hzt : z ≠ ⊤)
    (hg : letI := p.params; (1 - landFail) * z + landFail * z * Mg ≤ Mg) (hg1 : z ≤ Mg)
    (hc : letI := p.params; (1 - encodeFail) * z + encodeFail * z * Mc ≤ Mc) (hc1 : z ≤ Mc)
    (hmain : letI := p.params;
      ((p.limit + 1 : ℕ) : ℝ≥0∞) * freshBound z Mg Mc T + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160)
    (hH : honestCalls p < 2 ^ 160) :
    Transfer.SignsWithinOnPaths (scheme p) p.limit (signFixed + T)
      fun q ↦ ((q : ℝ≥0∞) + 1) * 2⁻¹ ^ 160 := by
  let := p.params
  refine (signsWithin_of_rom p T
    (fun q ↦ ((q + p.limit + 1 : ℕ) : ℝ≥0∞) * freshBound z Mg Mc T)
    fun q main hq hN ↦ rom_adaptive_le T hz hzt hg hg1 hc hc1 q p.limit main hq hN).of_min_le
    fun q ↦ min_failure_le hH hmain q

end leanSphincs.Spec

end
