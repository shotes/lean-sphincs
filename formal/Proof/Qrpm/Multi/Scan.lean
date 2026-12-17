module

public import Proof.Qrpm.Multi.ContactCut
public import Proof.Qrpm.Multi.CutLoad

@[expose] public section

/-!
# The physical cut of the multi-user QRPM game over the common world

The keyed twin needs the static side conditions `CutReady` on the reference coordinates of all
users; they hold on the joint load certificate `CutGood` (`CutGood.cutReady`), at the actual
global structural sets of all users. Off it, the payoff in `[0, 1]` is paid by the failure flag,
once, after averaging (`root_ready`): with `S² = (6 G W + G Kp + 38 t) L u`, `G = 1024`,

`√compressed ≤ √pruned + S + √E_cut`.

In the reverse direction the common readiness indicator is inserted before averaging and dropped
on the uncut upper bound (`root_ready_part`):

`√(E [ready · prunedContact]) ≤ √(E uncutContact) + S`.

The square roots are taken once over the whole world; nothing is summed over users or keys.
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Spec Private QuantumBridge _root_.Quantum
open scoped ENNReal

/-! ## Readiness after averaging -/

section ready

variable {Θ : Type} [Fintype Θ] [Nonempty Θ]

/-- **The cut over a common world.** If a payoff in `[0, 1]` exceeds another by at most `√S` in
amplitude on a good world, then after averaging it exceeds it by at most `√S` plus the amplitude of
the failure probability. -/
theorem root_ready (f g : Θ → ℝ≥0∞) (good : Θ → Prop) (S : ℝ≥0∞) (hf : ∀ θ, f θ ≤ 1)
    (h : ∀ θ, good θ → f θ ^ (2⁻¹ : ℝ) ≤ g θ ^ (2⁻¹ : ℝ) + S ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + S ^ (2⁻¹ : ℝ) +
      avg (fun θ ↦ flag (¬good θ)) ^ (2⁻¹ : ℝ) := by
  have H := Compare.avg_three f g (fun _ ↦ S) (fun θ ↦ flag (¬good θ)) fun θ ↦ ?_
  · rwa [avg_const] at H
  by_cases hg : good θ
  · exact (h θ hg).trans le_self_add
  · have h1 : flag (¬good θ) = 1 := ite_eq_left hg
    rw [h1, ENNReal.one_rpow]
    exact (ENNReal.rpow_le_one (hf θ) (by norm_num)).trans le_add_self

/-- **The reverse cut on the good part.** The readiness indicator is inserted before averaging;
on a good world the payoff exceeds the reference by at most `√S`, and the reference is kept whole
in the upper bound. -/
theorem root_ready_part (f g : Θ → ℝ≥0∞) (good : Θ → Prop) (S : ℝ≥0∞)
    (h : ∀ θ, good θ → f θ ^ (2⁻¹ : ℝ) ≤ g θ ^ (2⁻¹ : ℝ) + S ^ (2⁻¹ : ℝ)) :
    avg (fun θ ↦ flag (good θ) * f θ) ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + S ^ (2⁻¹ : ℝ) := by
  refine StaticWave.Cut.root_shift _ g _ fun θ ↦ ?_
  by_cases hg : good θ
  · have h1 : flag (good θ) = 1 := ite_eq_left hg
    rw [h1, one_mul]
    exact h θ hg
  · have h0 : flag (good θ) = 0 := ite_eq_right hg
    rw [h0, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- **Square-root triangle over a common world**, with two averaged comparison terms, a constant
amplitude `2 √S` and a failure term, all paid once after averaging. -/
theorem root_total (f g u bad : Θ → ℝ≥0∞) (S : ℝ≥0∞)
    (h : ∀ θ, f θ ^ (2⁻¹ : ℝ) ≤ g θ ^ (2⁻¹ : ℝ) + u θ ^ (2⁻¹ : ℝ) + 2 * S ^ (2⁻¹ : ℝ) +
      bad θ ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + avg u ^ (2⁻¹ : ℝ) + 2 * S ^ (2⁻¹ : ℝ) +
      avg bad ^ (2⁻¹ : ℝ) := by
  set c : ℝ≥0∞ := 2 * S ^ (2⁻¹ : ℝ)
  let v : Θ → ℝ≥0∞ := fun θ ↦ (c + bad θ ^ (2⁻¹ : ℝ)) ^ 2
  have hv (θ : Θ) : v θ ^ (2⁻¹ : ℝ) = c + bad θ ^ (2⁻¹ : ℝ) := Stopped.Grades.rpow_inv_two_sq _
  have H := Compare.avg_three f g u v fun θ ↦ by
    rw [hv, ← add_assoc]
    exact h θ
  have Hv := Compare.avg_two v (fun _ ↦ c ^ 2) bad fun θ ↦ by
    rw [hv, Stopped.Grades.rpow_inv_two_sq]
  rw [avg_const, Stopped.Grades.rpow_inv_two_sq] at Hv
  refine H.trans ?_
  rw [add_assoc _ c]
  exact add_le_add le_rfl Hv

end ready

/-! ## The load certificate gives the side conditions of the twin -/

variable {p : Profile} {n : ℕ} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Paths.Round p.params → X} {π : Equiv.Perm (X × Z)} {f : Paths.JointKey}

/-- **The joint load certificate gives the side conditions of the keyed twin** at the global
structural sets of all users. -/
theorem CutGood.cutReady (h : CutGood p A T y π f) :
    CutReady (cutP A) (cutRoot p y) (Paths.keys f).1 (Paths.keys f).2 π (cutH p A T y π f)
      (cutK p A T y) (cutK' p A T y π f) := by
  obtain ⟨hd, hw, hs⟩ := h.ready
  exact ⟨hd, fun κ ↦ hw κ.1 κ.2, hs⟩

end leanSphincs.QuantumGame.Multi.Qrpm

end
