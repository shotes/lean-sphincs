module

public import Proof.Qrpm.Assembly.GraphSurrogate
public import Proof.Quantum.StaticWave.VerifiedBudget

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Private Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge Paths
  GraphSurrogate Core
open scoped ENNReal

variable (p : Profile) (a : Adversary Ports)

def publicHit (w : Word × Table) (y : @Round p.params → X) : Prop :=
  letI := p.params
  SurrogateHit (material p w.1 w.2) (Qrom.Graph.surT (Wots.shakeTable w.1 w.2) Wots.privSeed) y

noncomputable def publicLoss : Profile → ℝ≥0∞
  | .standard => 10 / 2^160
  | .automated => 0

theorem publicHit_le (w : Word × Table) : avg (fun y ↦ flag (publicHit p w y)) ≤ publicLoss p := by
  let _ := p.params
  cases p with
  | standard => exact avg_surrogateHit_standard w.1 w.2
  | automated => exact (avg_surrogateHit_automated w.1 w.2).le

/-- On the physical guard this is the payoff of `frozenWin` before averaging the
background keys. This separates the estimate for one coordinate from the adaptive game. -/
noncomputable def contribution (w : Word × Table) (π : Equiv.Perm (X × Z))
    (y : @Round p.params → X) (f : JointKey) : ℝ≥0∞ :=
  letI := p.params
  let M := material p w.1 w.2
  flag (Function.Injective (capAt M π y f)) * avg fun t : SpongeKeys X Z ↦
    let θ : Sample := (w, overwrite (frozen M π y f) t, π)
    flag (regular p θ) * onLabels p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)

theorem contribution_le (w : Word × Table) (π : Equiv.Perm (X × Z))
    (y : @Round p.params → X) (f : JointKey) : contribution p a w π y f ≤ 1 := by
  let _ := p.params
  let M := material p w.1 w.2
  dsimp only [contribution]
  by_cases hf : Function.Injective (capAt M π y f)
  · rw [flag_true hf, one_mul]
    refine avg_le fun t ↦ ?_
    let θ : Sample := (w, overwrite (frozen M π y f) t, π)
    have he := verified_eq p w.1 w.2 (rpmAction (perm θ)) a (publicH (perm θ)) (lab M y)
      fun R ↦ GraphLabels.capped_from_paths p w.1 w.2 R π y hf t
    exact le_trans (le_of_eq (congrArg (flag (regular p θ) * ·) he.symm)) (admissible_le p a θ)
  · rw [flag_false hf, zero_mul]; exact zero_le

noncomputable def cleanWin (w : Word × Table) : ℝ≥0∞ :=
  avg fun π ↦ avg fun y ↦ flag (¬ publicHit p w y) * avg (contribution p a w π y)

/-- Pay the boundary-coordinate collision even if the forgery and all sign requests
are chosen after disclosure. No multiplication by the number of signatures or queries. -/
theorem frozenWin_le_clean (w : Word × Table) : frozenWin p a w ≤ cleanWin p a w + publicLoss p := by
  refine le_trans ?_ (add_le_add le_rfl (publicHit_le p w))
  rw [cleanWin, ← avg_const (T := Equiv.Perm (X × Z)) (avg fun y ↦ flag (publicHit p w y)), ← avg_add]
  refine avg_mono fun π ↦ ?_
  rw [← avg_add]
  refine avg_mono fun y ↦ ?_
  change avg (contribution p a w π y) ≤ _
  by_cases h : publicHit p w y
  · rw [flag_false (not_not.mpr h), zero_mul, zero_add, flag_true h]
    exact avg_le (contribution_le p a w π y)
  · rw [flag_true h, one_mul]; exact le_self_add

theorem frozenEstimate_of_clean (h : ∀ q ≤ 2^65, ∀ b : Adversary Ports, Bounded b q p.limit →
    avg (cleanWin p b) ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2^51)⁻¹)) : FrozenEstimate p := by
  intro q hq b hb
  refine (avg_mono (frozenWin_le_clean p b)).trans ?_
  rw [avg_add, avg_const]
  refine (add_le_add (h q hq b hb) le_rfl).trans ?_
  unfold Curves.beforeStatic
  rw [add_assoc]
  exact add_le_add le_rfl (by cases p <;> simp only [publicLoss] <;> ennreal_num)

end leanSphincs.QuantumGame.Qrpm.Load
