module

public import Proof.Qrpm.Assembly.DeployTrialSign
public import Proof.Qrpm.Assembly.SkeletonStart

@[expose] public section

/-!
# The trial registry is the static skeleton's registry, and the frozen rows are off it

The registry `reg π p P T y (H, k, k')` of the signer's tail (`DeployTrialSign`) is the triple
`(trialCaps, trialRates, trialXis)` of `SkeletonMixed` at the material `material p P T`
(`reg_eq`). Off a `k`-hit and with separated skeleton cells, the full frozen register hardwires no
cell of it (`offW_frozen`), so neither does any hardwired register inside it
(`offW_of_within_frozen`): the support condition of `Inv3` on every installed state.
-/

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Paths Core Spec Private QuantumBridge GraphRuntime.Staged SkeletonMixed FixedTrial
  _root_.Quantum Qrom.Assembly.Deploy
open _root_.Quantum.Sponge hiding dw

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (H : Z → X) (k k' : X → Z)

/-- **The trial registry is the skeleton's static registry.** -/
theorem reg_eq :
    letI := p.params
    reg π p P T y (H, k, k') =
      (trialCaps (material p P T) y π k k', trialRates (material p P T) y,
        trialXis (material p P T) y π k) := rfl

/-- **The full frozen register is off the trial registry.** -/
theorem offW_frozen
    (hK : letI := p.params; ¬KHit (material p P T) y (material p P T).P
      (Security.GraphView.publicData (lab (material p P T) y)))
    (hg : letI := p.params; Skeleton.Separated (xIn (material p P T) y) prevIn π
      (aIn (material p P T) y π f k) (capIn (material p P T) y π f k k')) :
    letI := p.params
    OffW (reg π p P T y (H, k, k')) (frozen (material p P T) π y f) := by
  let _ := p.params
  rw [reg_eq]
  exact frozen_off_static hK hg

/-- **Every hardwired register inside the full frozen register is off the trial registry.** -/
theorem offW_of_within_frozen
    (hK : letI := p.params; ¬KHit (material p P T) y (material p P T).P
      (Security.GraphView.publicData (lab (material p P T) y)))
    (hg : letI := p.params; Skeleton.Separated (xIn (material p P T) y) prevIn π
      (aIn (material p P T) y π f k) (capIn (material p P T) y π f k k'))
    {W : Hw X Z} (hW : letI := p.params; Within W (frozen (material p P T) π y f)) :
    letI := p.params
    OffW (reg π p P T y (H, k, k')) W :=
  offW_of_within hW (offW_frozen π p P T y f H k k' hK hg)

end leanSphincs.QuantumGame.Qrpm.DeployTrial
