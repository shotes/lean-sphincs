module

public import Proof.Qrpm.Assembly.RoomGrade
public import Proof.Qrpm.Assembly.PathCharge

@[expose] public section

/-!
# Runs of the actual grade

* `run_grade`, `run_grade_one`: a program charged `n` by the actual port charge (or by one per
  port) takes support `t` of the actual grade to `t + n` on every outcome.
* `request_grade`: **an actual request** (the realized `publishSign` of one message) takes support
  `t` to `t + 3 (limit p + numLayers 2^19)`, the per-sign budget of `graphReads`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Room

open IPFunctor Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning FullPrior Load GraphLabels
open scoped Classical

variable (p : Profile) (π : Equiv.Perm (X × Z)) (y : @Paths.Round p.params → X) (f : JointKey)

section run

variable (mat : @Mat p.params) {S M : Type} [Fintype S] [DecidableEq S] [Fintype M]
  [DecidableEq M] (m₀ : Finset S × M) {A B : QReg} {α : Type}
  {x : QComp (recHwSpec X Z S M) A B α} {n t : ℕ}
  {ρ : SubState (A × HwReg X Z (Finset S × M))}

/-- **A run under the actual charge**: support `t` gives `t + n` on every outcome. -/
theorem run_grade
    (hx : letI := p.params; IFreeM.IsChargeBound x (portCharge (fullCost
      (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y) (hwK' mat π (keys f).1 (keys f).2 y))) n)
    (hs : letI := p.params;
      QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) ρ.matrix) (a : α) :
    letI := p.params;
    QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic (t + n))
      (((runtimeR m₀).run₂ .instruments x).post ρ a).matrix :=
  Cut.growth_run (growth_grade p mat π y f m₀) hx hs a

/-- **A run of `n` calls**: support `t` gives `t + n` on every outcome. -/
theorem run_grade_one (hx : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hs : letI := p.params;
      QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) ρ.matrix) (a : α) :
    letI := p.params;
    QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic (t + n))
      (((runtimeR m₀).run₂ .instruments x).post ρ a).matrix :=
  Cut.growth_run (growth_grade_one p mat π y f m₀) hx hs a

end run

variable {M : Type} [Fintype M] [DecidableEq M] (P : Word) (T : Table) (R : Bases)
  (us : Req → Mark M) (m : Req) (B : QReg) (m₀ : Finset (@Joint.Coord p.params) × M) {t : ℕ}
  {ρ : SubState (B × HwReg X Z (Finset (@Joint.Coord p.params) × M))}

/-- **An actual request**: the realized signature of one message takes support `t` of the actual
grade to `t + 3 (limit p + numLayers 2^19)`. -/
theorem request_grade
    (hs : letI := p.params;
      QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2) (Set.Iic t) ρ.matrix)
    (a : Resp) :
    letI := p.params;
    QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2)
      (Set.Iic (t + 3 * (limit p + numLayers * 2^19)))
      (((runtimeR m₀).run₂ .instruments (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
        (publishSign π p P T R us m B))).post ρ a).matrix := by
  let _ := p.params
  exact Cut.growth_run (growth_grade p (material p P T) π y f m₀)
    (publish_path_cost π p P T R us B y f (free_path π (material p P T) y f M)
      (fun _ ↦ le_rfl) m) hs a

end leanSphincs.QuantumGame.Qrpm.Room
