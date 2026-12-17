module

public import Proof.Qrpm.Assembly.LiveCount
public import Proof.Qrpm.Assembly.Sparse
public import Proof.Quantum.Curves.Root

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Live

open Spec Private QuantumBridge StaticWave Paths Core Load Curves
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal

variable {S M : Type} [Fintype M] [DecidableEq M] [Fintype S] [DecidableEq S]
  (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
  (y : @Paths.Round p.params → X) (f : JointKey) {q : ℕ} (hq : q ≤ 2^65)
  (m₀ : Finset S × M) (x : X) (u : (Finset S × M) → Option Z → Finset S × M)
  {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X Z S M))
  (hs : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params
    GraphRuntime.Staged.Pruning.grade π mat y f a.2 ≤ 6*q + GraphCost.graphReads p)

include hq hs in
/-- Actual K' address of a first-block call (capacity zero), with the uniformity
coming from K, not from the choice of the adversarially selected input rate. -/
theorem live_rate (ht : Thin π) (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (π (x,z)).1 a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m)) ρ.matrix) ≤
        ((2 : ℝ≥0∞)^433)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k_next m₀ x u (fun z ↦ (π (x,z)).1) (ht x) E e ρ hf
    (fun a ha ↦ (occupancy p mat π y f hq a.2 (hs a ha)).1)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    show (4 : ℝ≥0∞) = 2^2 by norm_num, ← pow_add]
  exact (two_pow_mul_inv 79 433).le

include hq hs in
/-- Actual H address, conditional on the first downstream row being fresh. -/
theorem live_cap (c : Z) (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix) :
    ∑ z, ∑ m, diagMass {a | ¬Stopped.FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m)) ρ.matrix) ≤
        ((2 : ℝ≥0∞)^435)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine (k'_next m₀ x u c E e ρ hf
    (fun a ha ↦ (occupancy p mat π y f hq a.2 (hs a ha)).2)).trans ?_
  refine mul_le_mul_left ?_ _
  rw [card_capacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact (two_pow_mul_inv 77 435).le

/-- Scalar sum of both live projection costs over all trials, including failures. -/
theorem live_amplitude :
    ((p.limit * Stopped.limit p : ℕ) : ℝ≥0∞) *
      (((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)) ≤ (2^178)⁻¹ := by
  have ht : p.limit * Stopped.limit p ≤ 2^37 := by cases p <;> decide
  have h : ∀ i : ℕ, ((2 : ℝ≥0∞)^(2*i+1))⁻¹ ^ (2⁻¹ : ℝ) ≤ (2^i)⁻¹ := by
    intro i
    rw [← root_inv_pow i]
    exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.mpr
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Nat.le_succ (2*i))))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have h₁ := h 216
  have h₂ := h 217
  refine (mul_le_mul' (Nat.cast_le.mpr ht) (add_le_add h₁ h₂)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  ennreal_num

end leanSphincs.QuantumGame.Qrpm.Live
