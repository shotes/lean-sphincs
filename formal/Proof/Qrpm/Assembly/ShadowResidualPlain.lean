module

public import Proof.Qrpm.Assembly.ShadowResidual
public import Proof.Quantum.StaticWave.AwardPlain

@[expose] public section

/-!
# The unprojected contact residual is the contact weight of the compressed game

Without first-request projections (`G = univ`), the contact residual at the entry is the average
over the signing bases `R` of `Joint.contactWeight`, the contact weight at the end of the whole
unprojected programmed game, verifier included (`residual_univ_entry`). The proof runs
`Cut.award_plain`, then reads the event weight as the summed retained weights of the outcomes
(`eventWeight_eq_keep`) and moves the setup in front (`factor`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical Kronecker

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

/-- **The event weight is the summed retained weight of the outcomes.** -/
theorem eventWeight_eq_keep (m₀ : Finset S × M') {A B : QReg} {α : Type}
    (x : QComp (recHwSpec X Z S M') A B α) (J : Set (HwReg X Z (Finset S × M')))
    {_ : DecidablePred (· ∈ J)} (ρ : SubState (A × (runtimeR (X := X) (Z := Z) m₀).D)) :
    (runtimeR (X := X) (Z := Z) m₀).eventWeight .instruments (hwProjector J) x ρ.matrix =
      ∑' a, Cut.wt (Cut.retain {s | s.2 ∈ J}
        (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).post ρ a)) := by
  unfold QuantumRuntime.eventWeight
  rw [← (QuantumComp₂.leafEquiv B α).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  change ENNReal.ofReal (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwProjector J)
    (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).branch a ρ.matrix)).trace.re = _
  rw [ShadowContact.one_kronecker_hwProjector_eq_setProj]
  rfl

/-- **A setup moves in front of the retained weights.** -/
theorem keep_after (R : QuantumRuntime (recHwSpec X Z S M')) {A C : QReg} {β : Type}
    (setup : QComp (recHwSpec X Z S M') A A Unit) (z : QComp (recHwSpec X Z S M') A C β)
    (J : Set R.D) (ρ : SubState (A × R.D)) :
    ∑' a, Cut.wt (Cut.retain {s | s.2 ∈ J} ((R.run₂ .instruments (setup.bind fun _ ↦ z)).post ρ a)) =
      ∑' a, Cut.wt (Cut.retain {s | s.2 ∈ J} ((R.run₂ .instruments z).post (Cut.after R setup ρ) a)) := by
  rw [run₂_bind, Cut.Payoff.bind_sum _ _ _
    (fun _ ↦ Cut.Payoff.restrict ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩ _), tsum_fintype,
    Fintype.sum_unique]
  rfl

end generic

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- **The unprojected contact residual at the entry** is the average over the signing bases of
the contact weight of the whole unprojected programmed game. -/
theorem residual_univ_entry :
    residual π p P T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p P T y f m₀) =
      avg fun R ↦ Joint.contactWeight π p P R us uv m₀ b (world p T y f) := by
  let _ := p.params
  refine (Cut.award_plain id (oracle p m₀) (world p T y f) (issue π p P T us)
    (judge π p P T y f uv) (contactJ (M := M) π p P T y f) (user π p P T y b) (fun _ ↦ none)
    (entry π p P T y f m₀)).trans (avg_congr fun R ↦ ?_)
  have hm : memoFill (fun _ ↦ none) R = R := funext fun _ ↦ rfl
  rw [hm]
  symm
  unfold Joint.contactWeight
  rw [← SubState.matrix_prod]
  refine (eventWeight_eq_keep (∅, m₀) (realizeT (world p T y f) (programmed π p P R us uv b))
    (Joint.contactSet (M := M) π p P (world p T y f)) _).trans ?_
  erw [factor π p P T y f us uv b R]
  exact keep_after (oracle p m₀) (setup π p P T y f M) (tailGame π p P T y f us uv b R)
    (contactJ (M := M) π p P T y f) _

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

end
