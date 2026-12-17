module

public import Proof.Qrpm.Material
public import Proof.Qrpm.Histories
public import Proof.Quantum.Choice.Public

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private Compare QuantumBridge
open scoped ENNReal

noncomputable def loss (q s : ℕ) : ℝ≥0∞ :=
  (cost q s prfHit + prfBad ^ (2⁻¹ : ℝ)) + (cost q s shakeHit + shakeBad ^ (2⁻¹ : ℝ))

variable (p : Profile) {q s : ℕ} {a : Adversary Ports}

/-- The first comparison conditions on *all* the rates, but its honest algorithms keep the
PRF key private. The public permutation and the capacities are still independent here. -/
theorem shake (ha : Bounded a q s) :
    rpmWin p a ^ (2⁻¹ : ℝ) ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost q s shakeHit +
      shakeBad ^ (2⁻¹ : ℝ) := by
  rw [rpmWin, avg_comm, middleWin_eq]
  simp only [schemeAt_eq]
  exact reprogram rateEquiv (shakeSource p) (rpmHonest p) (extracted p) ha
    (β := shakeBad) (δ := shakeHit) (shake_unique p) (shake_agree p) (shake_collision p)
    (shake_support p) (fun r ↦ histories p (keyP (r none)) (keyK (r none)) (streams r) none)

/-- Only the first 160 bits of each result are used. Inverse queries must hit one of the
unexposed 1440-bit tails; the sources have no dependence on any target capacity. -/
theorem prf (ha : Bounded a q s) :
    middleWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) +
      (cost q s prfHit + prfBad ^ (2⁻¹ : ℝ)) := by
  refine avg_shift _ _ _ fun P ↦ avg_shift _ _ _ fun T ↦ ?_
  rw [← add_assoc]
  exact reprogram headEquiv (prfSource P) (fun k π ↦ middle p (publicH π) P k T)
    (fun R π ↦ detached p (publicH π) P T R) ha (β := prfBad) (δ := prfHit)
    (prf_unique P) (prf_agree p P T) (prf_collision P) (prf_support P)
    (fun R ↦ histories p P zeros T (some R))

/-- Direct forward/inverse XOR ports. There is just one uniform original permutation;
there is no factor for a compressed simulation. -/
theorem decouple (ha : Bounded a q s) :
    permutationWin keccakStateEquiv p a ^ (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) + loss q s := by
  rw [permutationWin_eq, loss, ← add_assoc, ← add_assoc]
  exact (shake p ha).trans (add_le_add (add_le_add (prf p ha) le_rfl) le_rfl)

theorem decouple_choice {b : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (hb : Bounded b q s) :
    ∃ c, Bounded c (2*q) s ∧ Choice.rpmChoiceWin p b ^ (2⁻¹ : ℝ) ≤
      privateWin p c ^ (2⁻¹ : ℝ) + loss (2*q) s := by
  let C := Choice.compiler (Choice.rpmSplit (X × Z)) (Choice.rpmDummies 0)
  refine ⟨C.compile b, C.bounded hb, ?_⟩
  rw [Choice.rpmChoiceWin_eq, ← permutationWin_eq]
  exact decouple p (C.bounded hb)

end leanSphincs.QuantumGame.Qrpm
