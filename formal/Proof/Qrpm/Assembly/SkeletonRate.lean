module

public import Proof.Qrpm.Assembly.Skeleton
public import Proof.Quantum.Games.Restriction

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Skeleton

open Paths QuantumBridge
open scoped ENNReal

variable {I X Z : Type} [AddCommGroup Z] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]

/-- Even the empty prefix participates in the capacity bound. -/
theorem avg_capOf :
    avg (fun c : I → Z ↦ flag (¬ Function.Injective (capOf c))) ≤
      (Fintype.card (Option I) : ℝ≥0∞)^2 * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  refine avg_not_injective_le capOf ?_
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j =>
      refine le_trans (avg_mono fun _ ↦ flag_mono (fun he ↦ Eq.symm he)) ?_
      exact (avg_flag_coord_eq j (fun _ ↦ (0 : Z)) (fun _ _ ↦ rfl)).le
  | some i =>
    cases j with
    | none => exact (avg_flag_coord_eq i (fun _ ↦ (0 : Z)) (fun _ _ ↦ rfl)).le
    | some j =>
      exact (avg_flag_coord_eq i (fun c : I → Z ↦ c j) (fun _ _ ↦
        Function.update_of_ne (fun e ↦ h (congrArg some e.symm)) ..)).le

noncomputable def rateCost (X Z : Type) [Fintype X] [Fintype Z] : ℝ≥0∞ :=
  (Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹

variable (x : I → X) (prev : I → Option I) (a : I → Z)
  (hx : Function.Injective x) (h2 : 2 ≤ Fintype.card (X × Z))

include hx h2 in
theorem avg_cross (c : I → Z) (hc : Function.Injective (capOf c)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective
      (fun e ↦ (cross x prev π a c e).1))) ≤
      (Fintype.card (I × Option I) : ℝ≥0∞)^2 * rateCost X Z := by
  refine avg_not_injective_le (fun π e ↦ (cross x prev π a c e).1) ?_
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  apply Load.avg_perm_rate_le _ h2
  intro he
  obtain ⟨he,he'⟩ := Prod.mk.inj he
  obtain rfl := hx he
  exact h (congrArg (Prod.mk i) (hc (add_right_cancel he')))

include hx h2 in
theorem avg_sep :
    (avg fun π : Equiv.Perm (X × Z) ↦ avg fun c : I → Z ↦ flag (¬Separated x prev π a c)) ≤
      (Fintype.card (Option I) : ℝ≥0∞)^2 * (Fintype.card Z : ℝ≥0∞)⁻¹ +
      (Fintype.card (I × Option I) : ℝ≥0∞)^2 * rateCost X Z := by
  rw [avg_comm]
  refine le_trans (avg_mono (g := fun c ↦ flag (¬Function.Injective (capOf c)) +
    (Fintype.card (I × Option I) : ℝ≥0∞)^2 * rateCost X Z) ?_) ?_
  · intro c
    by_cases hc : Function.Injective (capOf c)
    · refine le_trans (avg_mono fun π ↦ flag_mono (fun h h' ↦ h ⟨hc,h'⟩))
        ((avg_cross x prev a hx h2 c hc).trans le_add_self)
    · rw [flag_true hc]
      exact avg_le fun _ ↦ (Load.flag_le_one _).trans le_self_add
  · rw [avg_add, avg_const]; exact add_le_add avg_capOf le_rfl

/-- The second mask has one independent value per distinct middle address.
A tag allows structural and trial masks to come from separate tables. -/
def outputCap {J : Type} (π : Equiv.Perm (X × Z)) (tag : I → X → J) (g : J → Z) (i : I) : Z :=
  (π (x i,a i)).2 + g (tag i (π (x i,a i)).1)

theorem avg_outputCap {J : Type} [Fintype J] [DecidableEq J]
    (π : Equiv.Perm (X × Z)) (tag : I → X → J)
    (ht : Function.Injective (fun i ↦ tag i (π (x i,a i)).1)) (f : (I → Z) → ℝ≥0∞) :
    avg (fun g ↦ f (outputCap x a π tag g)) = avg f := by
  let R := fun i ↦ tag i (π (x i,a i)).1
  let b := fun i ↦ (π (x i,a i)).2
  exact (avg_restrict ⟨R,ht⟩ (fun v ↦ f (fun i ↦ b i + v i))).trans
    (avg_equiv (Equiv.piCongrRight fun i ↦ Equiv.addLeft (b i)) f)

include hx h2 in
theorem avg_sep_mask {J : Type} [Fintype J] [DecidableEq J] (tag : I → X → J)
    (ht : ∀ i j u v, tag i u = tag j v → u = v) :
    (avg fun π : Equiv.Perm (X × Z) ↦ avg fun g : J → Z ↦
      flag (¬Separated x prev π a (outputCap x a π tag g))) ≤
      (Fintype.card I : ℝ≥0∞)^2 * rateCost X Z +
      ((Fintype.card (Option I) : ℝ≥0∞)^2 * (Fintype.card Z : ℝ≥0∞)⁻¹ +
      (Fintype.card (I × Option I) : ℝ≥0∞)^2 * rateCost X Z) := by
  let r := fun (π : Equiv.Perm (X × Z)) i ↦ (π (x i,a i)).1
  have hbad : avg (fun π ↦ flag (¬Function.Injective (r π))) ≤
      (Fintype.card I : ℝ≥0∞)^2 * rateCost X Z := by
    exact avg_not_injective_le r fun i j hn ↦ Load.avg_perm_rate_le
      (fun he ↦ hn (hx (Prod.mk.inj he).1)) h2
  refine le_trans ?_ (add_le_add hbad (avg_sep x prev a hx h2))
  rw [← avg_add]
  refine avg_mono fun π ↦ ?_
  by_cases hi : Function.Injective (r π)
  · have ht' : Function.Injective (fun i ↦ tag i (π (x i,a i)).1) :=
      fun i j he ↦ hi (ht i j _ _ he)
    exact (avg_outputCap x a π tag ht' (fun c ↦ flag (¬Separated x prev π a c))).trans_le le_add_self
  · rw [flag_true hi]; exact avg_le fun _ ↦ (Load.flag_le_one _).trans le_self_add

end leanSphincs.QuantumGame.Qrpm.Skeleton
