module

public import Proof.Quantum.StaticWave.StagedSigner
public import Proof.Qrpm.Assembly.GraphRuntimeClean
public import Proof.Qrpm.Assembly.RecordKey

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z))

abbrev Kit (D : S → Type) (M : Type) := tmplSpec X Z S D M (fun _ ↦ True)

/-- The address is fixed before the three reads. The last read can record both
intermediate coordinates as well as the answer in the auxiliary memory. -/
abbrev Mark (M : Type) := Input → X × Z → M → Option X → M

noncomputable def ask (u : Mark M) (B : QReg) (x : Input) : QComp (Kit D M) B B HashOutput :=
  readLiftQ _ (((taggedPerm π B (keccakStateEquiv (absorbOne x.val)) (u x)).map
    keccakStateEquiv.symm).map readState)

theorem ask_faithful (v : (s : S) → D s) (L : Hw X Z) (u : Mark M) (B : QReg) (x : Input) :
    Faithful L v (ask π u B x) (blockRead π B x) :=
  faithful_read (((taggedPerm_erases v π B _ (u x)).map keccakStateEquiv.symm).map readState)

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (plan : @Plan p.params S D)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (b : Adversary Ports)
  (v : (s : S) → D s) (L : Hw X Z) (y : @Round p.params → X)

noncomputable def sign (A : @PublicParameter p.params) : Answer (Kit D M) :=
  letI := p.params
  fun m B ↦ staged plan A (ask π (us m) B) (Option.map encSignature) (2^19)
    (leanSphincs.Quantum.Truncation.scanCutoff p) (base (R m)) (decMessage m)

theorem sign_legal (A : @PublicParameter p.params) (m : Req) (B : QReg) :
    Legal (sign π p R plan us A m B) := by
  let _ := p.params
  exact staged_legal plan A _ (port := ask π (us m) B)
    (fun _ ↦ ⟨disc_readLift _ _, keepsLab_readLift _⟩) _ _ _ _

variable (hv : letI := p.params; let mat := material p P T; let Y := lab mat y
    Implements plan mat.P v (publicData Y) (HiddenGraph.coordinates mat.ots mat.fts Y))

include hv in
theorem sign_erases (m : Req) (B : QReg) :
    letI := p.params
    Erases L v (sign π p R plan us (material p P T).P m B)
      (compile (blockRead π B) (request p P T R (lab (material p P T) y) m)) := by
  let _ := p.params
  exact staged_erases plan _ _ hv (fun x ↦ (ask_faithful π v L (us m) B x).erase) _ _ _ _

noncomputable def play (A : @PublicParameter p.params) (nodes pk : Bytes) :
    QComp (Kit D M) U U (Output × Bool) :=
  recorded (QuantumComp₂.pure ()) (fun _ ↦ pk ++ nodes)
    (fun _ ↦ sign π p R plan us A)
    (fun _ g ↦ tag π U (uv g) (verifyProg P T pk g)) ((simCompiler π).compile b)

noncomputable def run (A : @PublicParameter p.params) (nodes : Bytes) : QComp (Kit D M) U U (Output × Bool) :=
  letI := p.params
  plan.initial.next fun d ↦ play π p P T R plan us uv b A nodes (P.toList ++ bytesLE hashBytes d.root)

theorem run_legal (A : @PublicParameter p.params) (nodes : Bytes) :
    Legal (run π p P T R plan us uv b A nodes) := by
  refine Fetch.legal _ fun d ↦ ?_
  unfold play recorded
  refine Legal.bind (legal_pure _) fun _ ↦ ?_
  refine Legal.bind ⟨disc_template id (fun m B ↦ (sign_legal π p R plan us A m B).disc) _,
    keeps_template id (fun m B ↦ (sign_legal π p R plan us A m B).keeps) _⟩ fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

theorem root_from_labels :
    letI := p.params
    bytesLE hashBytes (publicData (lab (material p P T) y)).root = rootBytes p y := by
  let _ := p.params
  change bytesLE hashBytes (truncateHash (lab _ y Qrom.Graph.rootPos)) = _
  rw [lab, material_active p P T _ Qrom.Graph.active_rootPos]
  rfl

include hv in
theorem run_erases :
    letI := p.params
    Erases L v (run π p P T R plan us uv b (material p P T).P (Surrogates.nodes p T).flatten)
      (graphGame p P T R π y b) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [hv.root, root_from_labels]
  exact recorded_erases (.pure ()) (fun _ m B ↦ sign_erases π p P T R plan us v L y hv m B)
    (fun _ g ↦ tag_erases _ _ π U (uv g) _) _ _

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
