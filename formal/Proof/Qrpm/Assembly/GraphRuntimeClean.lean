module

public import Proof.Qrpm.Assembly.GraphRuntime
public import Proof.Qrpm.Assembly.VerifiedSurrogate

@[expose] public section

/-!
# The clean payoff against runtime 1 of the graph signer

`Load.cleanWin` keeps the public-hit exclusion of `VerifiedSurrogate` outside the coordinate
average; every `contribution` is at most runtime 1 of `GraphRuntime.graphGame`
(`contribution_le_graphRun`), so `cleanWin ≤ cleanRun ≤ runtimeWin` and `FrozenEstimate` follows
from a bound on `cleanRun` alone (`frozenEstimate_of_cleanRun`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime

open Paths Core Load Spec Private Stopped StaticWave QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge
open scoped ENNReal

variable {A : Type} [Fintype A] [DecidableEq A] (m₀ : A) (p : Profile)

/-- `cleanWin` with every contribution replaced by runtime 1 of the graph signer. -/
noncomputable def cleanRun (b : Adversary Ports) (w : Word × Table) : ℝ≥0∞ :=
  letI := p.params
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ flag (¬ publicHit p w y) *
    avg fun f : JointKey ↦ flag (Function.Injective (capAt (material p w.1 w.2) π y f)) *
      avg fun R : Bases ↦ graphRun m₀ p w R π y f b

theorem contribution_le_graphRun (b : Adversary Ports) (w : Word × Table)
    (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) (f : JointKey) :
    contribution p b w π y f ≤
      flag (Function.Injective (@capAt p.params (material p w.1 w.2) π y f)) *
        avg fun R : Bases ↦ graphRun m₀ p w R π y f b := by
  let _ : Params := p.params
  unfold contribution
  dsimp only
  by_cases hf : Function.Injective (capAt (material p w.1 w.2) π y f)
  · rw [flag_true hf, one_mul, one_mul]
    exact payoff_le_graphRun m₀ p b w π y hf
  · rw [flag_false hf, zero_mul, zero_mul]

theorem cleanWin_le_cleanRun (b : Adversary Ports) (w : Word × Table) :
    cleanWin p b w ≤ cleanRun m₀ p b w :=
  avg_mono fun π ↦ avg_mono fun y ↦ mul_le_mul' le_rfl
    (avg_mono fun f ↦ contribution_le_graphRun m₀ p b w π y f)

theorem cleanRun_le_runtimeWin (b : Adversary Ports) (w : Word × Table) :
    cleanRun m₀ p b w ≤ runtimeWin m₀ p b w :=
  avg_mono fun _ ↦ avg_mono fun _ ↦ flag_mul_le _ _

/-- `FrozenEstimate` from a bound on the clean runtime-1 game of the graph signer. -/
theorem frozenEstimate_of_cleanRun (h : ∀ q ≤ 2^65, ∀ b : Adversary Ports, Bounded b q p.limit →
    avg (cleanRun m₀ p b) ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2^51)⁻¹)) :
    FrozenEstimate p :=
  frozenEstimate_of_clean p fun q hq b hb ↦
    (avg_mono fun w ↦ cleanWin_le_cleanRun m₀ p b w).trans (h q hq b hb)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime
