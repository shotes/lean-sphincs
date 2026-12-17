module

public import Proof.Qrpm.Multi.Monitored
public import Proof.Qrpm.Multi.Program

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly QuantumBridge Spec
  Private StaticWave Stopped Security QuantumGame.Qrpm Paths Core GraphRuntime.Staged
open scoped ENNReal Classical

variable {n P : ℕ} {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (A : Fin n → Word) (R : Fin n → Bases) (w : @World p.params n)
  (us : Req → Mark M) (b : Adversary n P Parallel.Rpm) (m₀ : Fin n → M)

/-- The read payoff agrees with the tagged template on the enabled rows of the joint registry. -/
theorem graphRead_eq_runtime1
    (hi : letI := p.params
      Function.Injective (capJ (mats p A (table w)) π (ys w) (fs w))) :
    letI := p.params
    letI : MeasurableSpace (Output n × Bool) := ⊤
    let F := frozenJ (mats p A (table w)) π (ys w) (fs w)
    (spongeHardwiredReadRuntime X Z F ()).evalDist₂ .instruments
      (graphRead p π A (table w) (ys w) b R) (SubState.basis ()) (graphWon n) =
      (runtime1R X Z F (∅,m₀)).evalDist₂ .instruments (realizeT w (programmedₙ π p A R us b))
        (SubState.basis ()) (graphWon n) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  exact congrArg (fun law ↦ law (graphWon n))
    (programmedₙ_law π p A (progOf_frozenJ _ _ _ hi) (capJ_local _ _ _ hi)
      R us b (∅,m₀) (SubState.basis ())).symm

end leanSphincs.QuantumGame.Multi.Qrpm
