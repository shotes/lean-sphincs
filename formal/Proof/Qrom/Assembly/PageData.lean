module

public import Proof.Qrom.Assembly.Registry

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete Completeness _root_.Quantum.Qrom Graph leanSphincs.Quantum.Selection

variable (p : Profile) (P : Word) (w : @World p.params) (H : Digests)

noncomputable def pageReply (r : @Page p.params) : Resp :=
  letI := p.params
  r.batch.map fun (a,f) ↦ encSignature (assemble (trialData p P w)
    (coords p P (tab w) (Y p P (tab w) (rows w))) a f)

def pageValid (r : @Page p.params) : Prop :=
  letI := p.params
  r.Sound (limit p) ∧ ∀ a f, r.batch = some (a,f) →
    encodingsWith selectionCutoff (xorTable H) (parameter p P w) (trialData p P w) (ix a) = some f

def reports (G : Digests) (r : @Page p.params) : Prop :=
  letI := p.params
  ∀ c ∈ r.scan, out (G (location (parameter p P w) (data p P w) r.msg c.1)) = c.2

theorem make_page (hc : letI := p.params; Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (m : Req) (u : Word) (tr : List (Base × HashOutput))
    (ht : letI := p.params; ∃ g, tr = grindR digestLands g (window id (base u) (limit p))) :
    letI := p.params
    ∃ g : Batch, pageValid p P w H ⟨m,u,tr,g⟩ := by
  let _ := p.params
  cases e : accepted digestLands tr with
  | none => exact ⟨none,⟨ht,e⟩,fun _ _ h ↦ nomatch h⟩
  | some a =>
    have he : Landed (ix a) := by
      rw [ix, digestIndex_truncate]
      exact of_decide_eq_true (accepted_mem_hit digestLands e).2
    obtain ⟨f,hf,_⟩ := Commit.Committed.encodingsWith_spec hc he
    refine ⟨some (a,f),⟨ht,e⟩,?_⟩
    intro a' f' e'
    cases e'
    exact hf

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
