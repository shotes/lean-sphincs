module

public import Proof.Qrpm.Assembly.PathSafe
public import Proof.Qrpm.Assembly.PathSeen

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Support
open scoped Classical

section ledger
variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)
  (hsb : shakeBytes = 20480)

abbrev Ledger := Book X Z Joint.Coord

def settled (bs : List Batch) (d : Ledger) : Prop :=
  d.2 ⊆ Seen hsb bs ∧ ∀ g ∈ bs, ∀ r : Round, r.1.1 ∈ pathRows g → SetAt π mat y f d r

def ready (d : Ledger) : Prop := ∃ bs, none ∈ bs ∧ settled π mat y f hsb bs d

/-- For every round still missing any of the three masks, a single block with
an undisclosed private input remains. No entropy of any public rate is assumed. -/
def guarded (d : Ledger) : Prop := ∀ r : Round, ¬ SetAt π mat y f d r →
  nBlk r.1.1 = 1 ∧ ((∃ c, Qrom.Assembly.Chunks.locOf hsb r.1.1 = some c ∧ Sum.inr c ∉ d.2) ∨
    ∃ c, r.1.1.children = [c] ∧ active c ∧ Sum.inl (Sum.inl (lastR c)) ∉ d.2)

theorem ready_guarded (d : Ledger) (h : ready π mat y f hsb d) : guarded π mat y f hsb d := by
  obtain ⟨bs,hb,hd,hr⟩ := h
  intro r hm
  have hn : ∀ g ∈ bs, r.1.1 ∉ pathRows g := fun g hg h ↦ hm (hr g hg r h)
  refine ⟨hidden_single_block (hn none hb), ?_⟩
  rcases hidden_unseen (hsb := hsb) hb hn with ⟨c,hc,hu⟩ | ⟨c,hc,ha,hu⟩
  · exact .inl ⟨c,hc,fun h ↦ hu (hd h)⟩
  · exact .inr ⟨c,hc,ha,fun h ↦ hu (hd h)⟩

theorem ready_fetch {d : Ledger} (h : ready π mat y f hsb d) {u : Finset Joint.Coord}
    (hu : ∀ bs : List Batch, none ∈ bs → u ⊆ Seen hsb bs) : ready π mat y f hsb (d.1, d.2 ∪ u) := by
  obtain ⟨bs,hb,hd,hr⟩ := h
  exact ⟨bs,hb,Finset.union_subset hd (hu bs hb),hr⟩

def growth (bs : List Batch) (d : Ledger) (ls : List Position) (e : Ledger) : Prop :=
  e.2 ⊆ Seen hsb bs ∧ ∀ r, SetAt π mat y f d r ∨ r.1.1 ∈ ls → SetAt π mat y f e r

end ledger

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (b : Adversary Ports) (B : QReg) (y : @Round p.params → X) (f : JointKey)

open Qrom.Assembly.Chunks (shakeBytes_profile)

theorem batch_safe {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    (ls : List (@Position p.params)) (hls : letI := p.params; ∀ s ∈ ls, s ∈ pathRows g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe (guarded π (material p P T) y f (shakeBytes_profile p))
      (growth π (material p P T) y f (shakeBytes_profile p) bs d ls)
      (realizeT (assign (V := Val) (assignment y f) T) (batch (emit (M := M) π p P T B) ls)) d := by
  let _ := p.params
  induction ls generalizing d with
  | nil => exact ⟨hd, fun _ h ↦ h.resolve_right List.not_mem_nil⟩
  | cons i ls ih =>
    obtain ⟨hn,hs⟩ := install_needs p P T hg (hls i List.mem_cons_self)
    refine Support.seq (emit_safe π p P T B y f i hd hn hs key_mem_Seen) fun _ e h ↦ ?_
    refine (ih (fun s hs ↦ hls s (List.mem_cons_of_mem _ hs)) h.2.2).mono fun z hz ↦ ⟨hz.1, ?_⟩
    intro r hr
    apply hz.2
    rcases hr with hr | hr
    · exact .inl (hr.kept h.1)
    · rcases List.mem_cons.mp hr with he | he
      · exact .inl (h.2.1 r (.inr he))
      · exact .inr he

theorem install_safe {bs : List (@Batch p.params)} {d : @Ledger p.params}
    (hd : letI := p.params; settled π (material p P T) y f (shakeBytes_profile p) bs d)
    (g : @Batch p.params) :
    letI := p.params
    Safe (guarded π (material p P T) y f (shakeBytes_profile p))
      (settled π (material p P T) y f (shakeBytes_profile p) (g :: bs))
      (realizeT (assign (V := Val) (assignment y f) T) (install (M := M) π p P T B g)) d := by
  let _ := p.params
  refine (batch_safe π p P T B y f (bs := g :: bs) List.mem_cons_self _ (fun _ h ↦ h)
    (hd.1.trans (seen_cons _))).mono fun e he ↦ ⟨he.1, ?_⟩
  intro g' hg r hr
  rcases List.mem_cons.mp hg with rfl | hg
  · exact he.2 _ (.inr hr)
  · exact he.2 _ (.inl (hd.2 _ hg _ hr))

theorem sign_safe (m : Req) {d : @Ledger p.params}
    (hd : letI := p.params; ready π (material p P T) y f (shakeBytes_profile p) d) :
    letI := p.params
    Safe (guarded π (material p P T) y f (shakeBytes_profile p))
      (ready π (material p P T) y f (shakeBytes_profile p))
      (realizeT (assign (V := Val) (assignment y f) T) (publishSign π p P T R us m B)) d := by
  let _ := p.params
  refine publishing_safe _ _ _ _ _ _ _ (fun _ h ↦ ready_fetch _ _ _ _ _ h
    (fun _ hb ↦ schedule_initial_need p P T hb))
    (fun i _ h ↦ ready_fetch _ _ _ _ _ h (fun _ hb ↦ schedule_messages_need p P T hb i))
    (fun x e he ↦ Support.lifted _ (ready_guarded _ _ _ _ _ _ he) he) ?_ hd
  rintro a j e ⟨bs,hb,hs⟩
  refine (install_safe π p P T B y f hs (some (a,j))).mono fun z hz ↦
    ⟨_,List.mem_cons_of_mem _ hb,Finset.union_subset hz.1 ?_,hz.2⟩
  exact schedule_opening_need p P T List.mem_cons_self

/-- Direct, inverse, signer and verifier queries all see the same guarded ledger. -/
theorem programmed_safe :
    letI := p.params
    Safe (guarded π (material p P T) y f (shakeBytes_profile p))
      (ready π (material p P T) y f (shakeBytes_profile p))
      (realizeT (assign (V := Val) (assignment y f) T) (programmed π p P R us uv b)) (hwEmpty _ _, ∅) := by
  let _ := p.params
  refine Support.fetch _ ?_
  rw [start_congr π p P T R us uv b (boundary_get T (V := Val) (assignment y f))]
  refine Support.seq (install_safe π p P T U y f (bs := [])
    ⟨Finset.union_subset (Finset.empty_subset _) (boundary_need_subset p), fun _ h ↦ by cases h⟩
    none) fun _ e he ↦ Support.fetch _ ?_
  have hr : ready π (material p P T) y f (shakeBytes_profile p) (e.1, e.2 ∪ (schedule p P T).initial.need) :=
    ⟨[none],List.mem_cons_self,Finset.union_subset he.1 (schedule_initial_need p P T List.mem_cons_self),he.2⟩
  unfold recorded
  rw [QuantumComp₂.pure_bind]
  refine Support.seq (Support.compiled id (fun m B _ h ↦ sign_safe π p P T R us B y f m h)
    (ready_guarded _ _ _ _ _) _ hr) fun _ e' h ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Support.seq (Support.lifted _ (ready_guarded _ _ _ _ _ _ h) h) fun _ _ he' ↦ he'

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
