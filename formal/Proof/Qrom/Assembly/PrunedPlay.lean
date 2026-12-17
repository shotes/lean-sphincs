module

public import Proof.Qrom.Assembly.WindowCut
public import Proof.Qrom.Assembly.VerifyNoPrf

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid _root_.Quantum.QuantumRuntime
open Qrpm.Core (compile)
open scoped ENNReal

variable (p : Profile) (P : Word) (w : @World p.params) (b : Adversary OnlyH) (R : Bases)

noncomputable def tailGame : QComp (@Machine p.params) U U (Output × Bool) :=
  letI := p.params
  QuantumComp₂.bind (realizeT w (template hPort (publishSign p P (tab w) R) (user p P w b)))
    (judge p P w)

/-- Resolve setup at the sampled values, then eliminate the base table from the
verifier's program even on malformed signatures. -/
theorem factor :
    letI := p.params
    realizeT w (programmed p P R b) = (setup p P w).bind fun _ ↦ tailGame p P w b R := by
  let _ := p.params
  have ht := boundary_get (tab w) (rows w)
  rw [assign_rows_tab] at ht
  unfold programmed setup
  dsimp only
  erw [Cut.fetch_bind, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  rw [start_congr p P (tab w) R b ht]
  unfold start
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [Cut.fetch_bind]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  unfold tailGame
  erw [realizeT_bind₂]
  refine congrArg (QuantumComp₂.bind _) (funext fun o ↦ ?_)
  unfold judge
  have he := verify_no_prf P (tab w) R zeroBases (publicBytes p P w) o.1.1.toList o.1.2
  unfold publicBytes data at he
  rw [he]
  rfl

theorem law_factor :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    oracle.evalDist₂ .instruments (realizeT w (programmed p P R b)) (SubState.basis ()) Won =
      (Cut.play hPort oracle w (issue p P w) (judge p P w) R (user p P w b)).outcomeMeasure
        (entry p P w) Won := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  erw [factor p P w b R]
  exact congrArg (fun μ ↦ μ Won)
    (Cut.with_setup oracle (setup p P w) (tailGame p P w b R) ((SubState.basis ()).prod oracle.init))

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
