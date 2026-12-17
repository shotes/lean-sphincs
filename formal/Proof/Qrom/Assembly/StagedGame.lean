module

public import Proof.Qrom.Assembly.GraphRuntime
public import Proof.Qrom.Assembly.SignerMemory
public import Proof.Quantum.StaticWave.StagedSigner

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (compile)
open scoped ENNReal

namespace Staged

variable {S : Type} [DecidableEq S] {D : S → Type}

abbrev Circuit (D : S → Type) [Params] := Tmpl S D Selector.Memory

section port

variable [Params] (A : PublicParameter) (v : (s : S) → D s) (L : Hw DigestResponse Address)

noncomputable def ask (B : QReg) (x : Input) : QComp (Circuit D) B B HashOutput :=
  readLiftQ _ (Selector.query A B x)

theorem ask_faithful (B : QReg) (x : Input) :
    Faithful L v (ask A B x) (gcall B x) := by
  have h : ReadsRel (D := D) (fun _ ↦ True) v
      (tagH B (fun _ ↦ Selector.step A x) x.val) (hcall B x.val) := by
    unfold tagH hcall
    rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.map_eq_bind_pure]
    exact readsRel_readH_bind v _ _ _ fun _ _ ↦ readsRel_pure _ _
  exact faithful_read (h.map Graph.out)

end port

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (Y : @CanonicalGraphLabels p.params)
  (plan : @Plan p.params S D) (v : (s : S) → D s)
  (L : Hw DigestResponse Address) (b : Adversary OnlyH)

abbrev par : @PublicParameter p.params :=
  letI := p.params
  Graph.parT (Wots.shakeTable P T) Wots.privSeed

abbrev coords : @HiddenGraph.Table p.params :=
  letI := p.params
  HiddenGraph.coordinates (Graph.otsT (Wots.shakeTable P T) Wots.privSeed)
    (Graph.ftsT (Wots.shakeTable P T) Wots.privSeed) Y

noncomputable def sign (A : @PublicParameter p.params) : Answer (@Circuit S D p.params) :=
  letI := p.params
  fun m B ↦ staged plan A (ask A B) (Option.map encSignature) (2^19)
    (leanSphincs.Quantum.Truncation.scanCutoff p) (base (R m)) (decMessage m)

theorem sign_legal (A : @PublicParameter p.params) (m : Req) (B : QReg) :
    Legal (sign p R plan A m B) := by
  let _ := p.params
  exact staged_legal plan A _ (port := ask A B)
    (fun _ ↦ ⟨disc_readLift _ _, keepsLab_readLift _⟩) _ _ _ _

variable (hv : letI := p.params; Implements plan (par p P T) v (publicData Y) (coords p P T Y))

include hv in
theorem sign_erases (m : Req) (B : QReg) :
    Erases L v (sign p R plan (par p P T) m B)
      (compile (gcall B) (request p P T R Y m)) := by
  let _ := p.params
  exact staged_erases plan _ _ hv (fun x ↦ (ask_faithful _ v L B x).erase) _ _ _ _

noncomputable def play (A : @PublicParameter p.params) (nodes : Bytes) (pk : Bytes) :
    QComp (@Circuit S D p.params) U U (Output × Bool) :=
  letI := p.params
  QuantumComp₂.bind (template hPort (sign p R plan A) (logged (b (pk ++ nodes)))) fun o ↦
    QuantumComp₂.map (fun r ↦ (o,r)) (readLiftQ _ (compile (hcall (M := Selector.Memory) U)
      (Gen.verify (progHashes P T R) pk o.1.1.toList o.1.2)))

/-- Only the root has been requested before the adversary sees the public key. -/
noncomputable def run (A : @PublicParameter p.params) (nodes : Bytes) :
    QComp (@Circuit S D p.params) U U (Output × Bool) :=
  letI := p.params
  plan.initial.next fun d ↦ play p P T R plan b A nodes (P.toList ++ bytesLE hashBytes d.root)

theorem run_legal (A : @PublicParameter p.params) (nodes : Bytes) :
    Legal (run p P T R plan b A nodes) := by
  let _ := p.params
  refine Fetch.legal _ fun d ↦ ?_
  unfold play
  refine Legal.bind ⟨disc_template hPort (fun m B ↦ (sign_legal p R plan A m B).disc) _,
    keeps_template hPort (fun m B ↦ (sign_legal p R plan A m B).keeps) _⟩ fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

include hv in
theorem run_erases :
    letI := p.params
    Erases L v (run p P T R plan b (par p P T) (Surrogates.nodes p T).flatten)
      (graphQ p b P T R (P.toList ++ bytesLE hashBytes (publicData Y).root) Y) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [hv.root]
  unfold play graphQ
  have h := erases_template hPort (sign_erases p P T R Y plan v L hv)
    (logged (b (P.toList ++ bytesLE hashBytes (publicData Y).root ++ (Surrogates.nodes p T).flatten)))
  rw [erased_eq] at h
  let keep : Update Selector.Memory := fun x ↦ keepUpd (address x)
  exact h.bind fun o ↦ (Erases.read (compileH_erases v U keep _)).map _

end Staged
end leanSphincs.QuantumGame.Qrom.Assembly
