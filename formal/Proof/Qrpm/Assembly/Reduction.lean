module

public import Proof.Qrpm.Assembly.DecouplingCost
public import Proof.Quantum.StaticWave.Experiment
public import Proof.Quantum.StaticWave.WindowsQrpm
public import Proof.Quantum.Games.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Spec Private StaticWave Compare QuantumBridge Stopped.Grades
open scoped ENNReal

/-- Still the original bidirectional permutation, with the entire key-dependent
root union charged outside this probability. -/
noncomputable def stoppedWin (p : Profile) (a : Adversary Ports) : ℝ≥0∞ :=
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Permutation ↦
    announced p (publicH π) P T (unitaryOracle (rpmAction π)) a

variable (p : Profile) {q : ℕ}

theorem private_le_stopped (a : Adversary Ports) :
    privateWin p a ≤ stoppedWin p (Surrogates.forget p a) + windowLoss p := by
  unfold stoppedWin
  simp only [announced_forget]
  exact qrpm_privateWin_le_scan p a

theorem rpmWin_to_stopped {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b q p.limit ∧ rpmWin p a ≤
      ((stoppedWin p b + windowLoss p) ^ (2⁻¹ : ℝ) + (8 * q + 2 ^ 34) / 2 ^ 128) ^ 2 := by
  refine ⟨_, Surrogates.bounded_forget p ha, ?_⟩
  have h := (decouple p ha).trans (add_le_add (root_mono (private_le_stopped p a)) (loss_le p q))
  rw [permutationWin_eq] at h
  exact (sq_rpow_inv_two _).symm.le.trans (pow_le_pow_left' h 2)

theorem rpmChoiceWin_to_stopped
    {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b (2*q) p.limit ∧ Choice.rpmChoiceWin p a ≤
      ((stoppedWin p b + windowLoss p) ^ (2⁻¹ : ℝ) +
        (8 * ((2*q : ℕ) : ℝ≥0∞) + 2 ^ 34) / 2 ^ 128) ^ 2 := by
  rw [Choice.rpmChoiceWin_eq]
  exact rpmWin_to_stopped p (Choice.bounded_compile _ _ ha)

end leanSphincs.QuantumGame.Qrpm
