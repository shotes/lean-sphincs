module

public import Proof.Qrpm.Assembly.Monitored
public import Proof.Qrpm.Assembly.PathCharge
public import Proof.Qrpm.Assembly.EligibleWindow
public import Proof.Quantum.StaticWave.PrefixCut

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

abbrev Machine (M : Type) := recHwSpec X Z (@Paths.Joint.Coord p.params) M
abbrev Store (M : Type) := HwReg X Z (Finset (@Paths.Joint.Coord p.params) × M)
noncomputable def oracle : QuantumRuntime (Machine p M) := runtimeR (∅,m₀)

noncomputable def world : (j : @Paths.Joint.Coord p.params) → @Values p.params j :=
  letI := p.params
  assign (V := Val) (assignment y f) T

noncomputable def user : QComp (spec (spongeIn X Z)) U U Output :=
  logged ((simCompiler π).compile b ((P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten))

noncomputable def issue (u : Word) := publishSign π p P T (fun _ ↦ u) us

noncomputable def judge (o : Output) : QComp (Machine p M) U U (Output × Bool) :=
  letI := p.params
  let z : QComp (Kit Values M) U U (Output × Bool) :=
    QuantumComp₂.map (fun r ↦ (o,r)) (tag π U (uv o.1) (verifyProg P T (P.toList ++ rootBytes p y) o.1))
  realizeT (world p T y f) z

noncomputable def setup (M : Type) [Fintype M] [DecidableEq M] : QComp (Machine p M) U U Unit :=
  letI := p.params
  let v := world p T y f
  let tick := fun {α : Type} (a : Fetch Values α) ↦
    (a.next (fun _ ↦ QuantumComp₂.pure ()) : QComp (Kit Values M) U U Unit)
  QuantumComp₂.bind (realizeT v (tick (boundary Val))) fun _ ↦
    QuantumComp₂.bind (realizeT v (install (M := M) π p P T U none)) fun _ ↦
      realizeT v (tick (schedule p P T).initial)

noncomputable def entry : SubState (U × Store p M) :=
  Cut.after (oracle p m₀) (setup π p P T y f M) ((SubState.basis ()).prod (oracle p m₀).init)

/-- Label incidence is tested at the frozen masks `f`. This projection is not a
measurement of the live mask databases or a claim that they equal `f`. -/
noncomputable def clear (M : Type) (A : QReg) (m : Req) (w : Word) : Set (A × Store p M) :=
  let hit := touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π
  let excluded := aliasLabels P.toList (rootBytes p y) (keys f).1 (keys f).2 π m
  {a | ∃ d ∈ hit a.2.1 ∪ hit a.2.2.1 ∪ excluded, d ∈ window (Prod.mk m) (base w) (limit p)}ᶜ

def Won : Set (Output × Bool) := {x | x.2 = true ∧ fresh x.1}

noncomputable def prunedAt : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  Cut.pruned id (oracle p m₀) (world p T y f) (issue π p P T us) (judge π p P T y f uv) Won
    (clear π p P y f M) (user π p P T y b) (fun _ ↦ none) (entry π p P T y f m₀)

noncomputable def tailGame (R : Bases) : QComp (Machine p M) U U (Output × Bool) :=
  letI := p.params
  QuantumComp₂.bind (realizeT (world p T y f) (template id (publishSign π p P T R us)
    (user π p P T y b))) (judge π p P T y f uv)

theorem factor (R : Bases) :
    letI := p.params
    realizeT (world p T y f) (programmed π p P R us uv b) =
      (setup π p P T y f M).bind fun _ ↦ tailGame π p P T y f us uv b R := by
  let _ := p.params
  unfold programmed setup
  dsimp only
  erw [Cut.fetch_bind, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [start_congr π p P T R us uv b (boundary_get T (V := Val) (assignment y f))]
  unfold start
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [Cut.fetch_bind]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  unfold recorded
  erw [QuantumComp₂.pure_bind, (correct p P T y f).root, root_from_labels, realizeT_bind₂]
  rfl

noncomputable def compressed (R : Bases) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (oracle p m₀).evalDist₂ .instruments (realizeT (world p T y f) (programmed π p P R us uv b))
    (SubState.basis ()) Won

theorem law_factor (R : Bases) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    compressed π p P T y f us uv m₀ b R =
      (Cut.play id (oracle p m₀) (world p T y f) (issue π p P T us) (judge π p P T y f uv) R
        (user π p P T y b)).outcomeMeasure (entry π p P T y f m₀) Won := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  unfold compressed
  erw [factor π p P T y f us uv b R]
  exact congrArg (fun μ ↦ μ Won) (Cut.with_setup (oracle p m₀) (setup π p P T y f M)
    (tailGame π p P T y f us uv b R) ((SubState.basis ()).prod (oracle p m₀).init))

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
