module

public import Proof.Quantum.StaticWave.Payoff

@[expose] public section

/-!
# Values of runs against payoff continuations

`val R x F ρ` runs the program `x` on `ρ` in the runtime `R` and pays `F a` on the post-state of
each outcome `a`. For payoff continuations (`Cut.Payoff`), the value is again a payoff
(`payoff_val`), it unfolds along `pure`, `bind`, calls and local operations, and two
continuations that differ by a root error proportional to the weight give values with the same
root error (`val_root_shift`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
open scoped ENNReal

section generic

variable {J K : Type} [Fintype J] [Fintype K] {ι κ : Type}

theorem tsum_post_bind {Y : ι → Type} [∀ i, Fintype (Y i)] (d : DSubInstrument J ι Y)
    {L : Type} [Fintype L] (k : ∀ i, SubInstrument (Y i) L κ) (F : κ → SubState L → ℝ≥0∞)
    (hF : ∀ c, Weight L (F c)) (ρ : SubState J) :
    ∑' c, F c ((d.bind k).post ρ c) = ∑' i, ∑' c, F c ((k i).post (d.post ρ i) c) := by
  have h (c : κ) : F c ((d.bind k).post ρ c) = ∑' i, F c ((k i).post (d.post ρ i) c) := by
    refine (hF c).distribute _ _ ?_ ?_
    · exact (d.isCPTNIFamily.comp_eval (fun i ↦ (k i).isCPTNIFamily) c).summable_apply ρ.matrix
    · rw [DSubInstrument.matrix_post, DSubInstrument.branch_bind_apply]
      rfl
  simp only [h]
  exact tsum_comm

theorem payoff_zero {f : SubState J → ℝ≥0∞} (h : Payoff f) (ρ : SubState J)
    (hρ : ρ.matrix = 0) : f ρ = 0 := by
  refine le_antisymm ((h.le ρ).trans ?_) zero_le
  rw [wt, hρ, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end generic

variable {S : QuantumOracleSpec.{0,0}} (R : QuantumRuntime S) {A B C : QReg} {α β : Type}

/-- The value of a run against an outcome-dependent continuation. -/
noncomputable def val (x : QComp S A B α) (F : α → SubState (B × R.D) → ℝ≥0∞)
    (ρ : SubState (A × R.D)) : ℝ≥0∞ :=
  ∑' a, F a ((R.run₂ .instruments x).post ρ a)

variable {R}

theorem payoff_val (x : QComp S A B α) {F : α → SubState (B × R.D) → ℝ≥0∞}
    (hF : ∀ a, Payoff (F a)) : Payoff (val R x F) :=
  Payoff.instrument (R.run₂ .instruments x) F hF

theorem val_pure (a : α) {F : α → SubState (A × R.D) → ℝ≥0∞} (hF : ∀ a, Payoff (F a))
    (ρ : SubState (A × R.D)) : val R (QuantumComp₂.pure a : QComp S A A α) F ρ = F a ρ := by
  classical
  unfold val
  rw [run₂_pure, tsum_eq_single a]
  · congr 1
    exact SubState.ext (by rw [DSubInstrument.matrix_post, SubInstrument.branch_pure_self]; rfl)
  · intro b hb
    refine payoff_zero (hF b) _ ?_
    rw [DSubInstrument.matrix_post, SubInstrument.branch_pure_of_ne hb]
    rfl

theorem val_bind (x : QComp S A B α) (k : α → QComp S B C β)
    {F : β → SubState (C × R.D) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × R.D)) :
    val R (x.bind k) F ρ = val R x (fun a σ ↦ val R (k a) F σ) ρ := by
  unfold val
  rw [run₂_bind]
  exact tsum_post_bind _ _ F (fun b ↦ (hF b).weight) ρ

theorem val_queryBind (i : S.Port) (E : QReg) (ℓ : A ≃ S.In i × E)
    (k : S.Result i → QComp S (QReg.of (S.Out i × E)) B α)
    {F : α → SubState (B × R.D) → ℝ≥0∞} (hF : ∀ a, Payoff (F a)) (ρ : SubState (A × R.D)) :
    val R (QuantumComp₂.queryBind i E ℓ k) F ρ =
      ∑' r, val R (k r) F ((R.queryStep i E ℓ).post ρ r) := by
  unfold val
  rw [run₂_queryBind]
  exact tsum_post_bind _ _ F (fun b ↦ (hF b).weight) ρ

theorem val_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) → QComp S (LocalSig.instruments.next o b) B α)
    {F : α → SubState (B × R.D) → ℝ≥0∞} (hF : ∀ a, Payoff (F a)) (ρ : SubState (A × R.D)) :
    val R (QuantumComp₂.primBind o k) F ρ =
      ∑' b, val R (k b) F (((LocalSig.Interp.instruments o).frame R.D).post ρ b) := by
  unfold val
  rw [run₂_primBind]
  exact tsum_post_bind _ _ F (fun b ↦ (hF b).weight) ρ

/-- Continuations that differ by a root error proportional to the weight give values that
differ by the same root error. -/
theorem val_root_shift (x : QComp S A B α) {F G : α → SubState (B × R.D) → ℝ≥0∞} (c : ℝ≥0∞)
    (h : ∀ a σ, F a σ ^ (2⁻¹ : ℝ) ≤ G a σ ^ (2⁻¹ : ℝ) + c * wt σ ^ (2⁻¹ : ℝ))
    (ρ : SubState (A × R.D)) :
    val R x F ρ ^ (2⁻¹ : ℝ) ≤ val R x G ρ ^ (2⁻¹ : ℝ) + c * wt ρ ^ (2⁻¹ : ℝ) := by
  unfold val
  have k := Stopped.Costs.rpow_inv_two_tsum_le_mul_add (F := fun a ↦ F a ((R.run₂ .instruments x).post ρ a))
    (τ := fun a ↦ wt ((R.run₂ .instruments x).post ρ a))
    (t := fun a ↦ G a ((R.run₂ .instruments x).post ρ a)) c
    (fun a ↦ (h a _).trans_eq (add_comm _ _))
  rw [add_comm] at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_right (Compare.root_mono (sumPost _ ρ)) _))

theorem val_mono (x : QComp S A B α) {F G : α → SubState (B × R.D) → ℝ≥0∞}
    (h : ∀ a σ, F a σ ≤ G a σ) (ρ : SubState (A × R.D)) : val R x F ρ ≤ val R x G ρ :=
  tsum_le_tsum fun a ↦ h a _

end leanSphincs.QuantumGame.Qrpm.Trial
