module

public import Proof.Qrom.Assembly.Programmed
public import Proof.Qrom.Assembly.IssuedCover
public import Proof.Quantum.StaticWave.SupportRules

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Chunks Coordinates QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Support

section book
variable [Params]

abbrev Ledger := Book DigestResponse Address Coord
abbrev World := (s : Coord) → Val s

variable (P : Word) (w : World) (hsb : shakeBytes = 20480)

def present (d : Ledger) (s : Graph.Act) := d.1.1 (cellOf P w s) ≠ none

def guarded (d : Ledger) : Prop := ∀ s : Graph.Act, rd hsb s ⊆ d.2 → present P w d s

/-- A label can overapproximate actual disclosures within a batch. After completing
that batch the cells of *all* its issued positions must be present. -/
def settled (bs : List Batch) (d : Ledger) : Prop :=
  d.2 ⊆ Seen hsb bs ∧ ∀ g ∈ bs, ∀ s : Graph.Act, issued g s.val → present P w d s

def ready (d : Ledger) : Prop := ∃ bs, none ∈ bs ∧ settled P w hsb bs d

theorem ready_guarded (d : Ledger) (h : ready P w hsb d) : guarded P w hsb d := by
  obtain ⟨bs, hb, hseen, hrows⟩ := h
  intro s hs
  obtain ⟨g,hg,h⟩ := issued_of_rd_subset hb s (hs.trans hseen)
  exact hrows g hg s h

theorem seen_cons (b : Batch) (bs : List Batch) : Seen hsb bs ⊆ Seen hsb (b :: bs) := by
  rintro (s | c) h
  · obtain ⟨g,hg,he⟩ := inl_mem_Seen.mp h
    exact inl_mem_Seen.mpr ⟨g,List.mem_cons_of_mem b hg,he⟩
  · rcases inr_mem_Seen.mp h with h | ⟨g,hg,he⟩
    · exact inr_mem_Seen.mpr (.inl h)
    · exact inr_mem_Seen.mpr (.inr ⟨g,List.mem_cons_of_mem b hg,he⟩)

theorem ready_fetch {d : Ledger} (h : ready P w hsb d) {u : Finset Coord}
    (hu : ∀ bs : List Batch, none ∈ bs → u ⊆ Seen hsb bs) :
    ready P w hsb (d.1, d.2 ∪ u) := by
  obtain ⟨bs,hb,hseen,hrows⟩ := h
  exact ⟨bs,hb,Finset.union_subset hseen (hu bs hb),hrows⟩

def growth (bs : List Batch) (d : Ledger) (ls : List Graph.Act) (e : Ledger) : Prop :=
  e.2 ⊆ Seen hsb bs ∧ ∀ s, present P w d s ∨ s ∈ ls → present P w e s

end book

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (b : Adversary OnlyH) (B : QReg)
  (w : @World p.params)

theorem emit_safe {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    {s : @Graph.Act p.params} (hs : letI := p.params; s ∈ batchRows Subtype.val g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe (guarded P w (shakeBytes_profile p)) (growth P w (shakeBytes_profile p) bs d [s])
      (realizeT w (emit B (par p P (tab w)) (reader p P (tab w)) s)) d := by
  let _ := p.params
  obtain ⟨hp,hr⟩ := install_needs p P (tab w) hg hs
  refine Support.fetch _ (Support.fetch _ ?_)
  have he := payload_eq p P (tab w) (rows w) s
  rw [assign_rows_tab, ← cellOf_eq_Tg p P] at he
  rw [he]
  refine ⟨trivial, fun _ _ ↦ ⟨Finset.union_subset (Finset.union_subset hd hp)
    (Finset.singleton_subset_iff.mpr hr), ?_⟩⟩
  intro c hc
  change Function.update d.1.1 (cellOf P w s) (some _) (cellOf P w c) ≠ none
  by_cases h : cellOf P w c = cellOf P w s
  · rw [h, Function.update_self]; exact Option.some_ne_none _
  · rw [Function.update_of_ne h]
    exact hc.resolve_right (fun hcs ↦ h (congrArg (cellOf P w) (List.mem_singleton.mp hcs)))

theorem batch_safe {bs : List (@Batch p.params)} {g : @Batch p.params} (hg : g ∈ bs)
    (ls : List (@Graph.Act p.params)) (hls : letI := p.params; ∀ s ∈ ls, s ∈ batchRows Subtype.val g)
    {d : @Ledger p.params} (hd : letI := p.params; d.2 ⊆ Seen (shakeBytes_profile p) bs) :
    letI := p.params
    Safe (guarded P w (shakeBytes_profile p)) (growth P w (shakeBytes_profile p) bs d ls)
      (realizeT w (batch (emit B (par p P (tab w)) (reader p P (tab w))) ls)) d := by
  let _ := p.params
  induction ls generalizing d with
  | nil => exact ⟨hd, fun _ h ↦ h.resolve_right (List.not_mem_nil)⟩
  | cons i ls ih =>
    refine Support.seq (emit_safe p P B w hg (hls i List.mem_cons_self) hd) fun _ e h ↦ ?_
    refine (ih (fun s hs ↦ hls s (List.mem_cons_of_mem _ hs)) h.1).mono fun z hz ↦ ⟨hz.1, ?_⟩
    intro s hs
    apply hz.2
    rcases hs with hs | hs
    · exact .inl (h.2 _ (.inl hs))
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inl (h.2 _ (.inr List.mem_cons_self))
      · exact .inr hs

theorem install_safe {bs : List (@Batch p.params)} {d : @Ledger p.params}
    (hd : letI := p.params; settled P w (shakeBytes_profile p) bs d) (g : @Batch p.params) :
    letI := p.params
    Safe (guarded P w (shakeBytes_profile p)) (settled P w (shakeBytes_profile p) (g :: bs))
      (realizeT w (install p P (tab w) B g)) d := by
  let _ := p.params
  refine (batch_safe p P B w (bs := g :: bs) List.mem_cons_self _ (fun _ h ↦ h)
    (hd.1.trans (seen_cons _ _ _))).mono fun e he ↦ ⟨he.1, ?_⟩
  intro g' hg s hs
  rcases List.mem_cons.mp hg with rfl | hg
  · exact he.2 _ (.inr (mem_batchRows.mpr hs))
  · exact he.2 _ (.inl (hd.2 _ hg _ hs))

theorem sign_safe (m : Req) {d : @Ledger p.params}
    (hd : letI := p.params; ready P w (shakeBytes_profile p) d) :
    letI := p.params
    Safe (guarded P w (shakeBytes_profile p)) (ready P w (shakeBytes_profile p))
      (realizeT w (publishSign p P (tab w) R m B)) d := by
  let _ := p.params
  refine publishing_safe _ _ _ _ _ _ _ (fun _ h ↦ ready_fetch _ _ _ h
    (fun _ hb ↦ schedule_initial_need p P (tab w) hb))
    (fun i _ h ↦ ready_fetch _ _ _ h (fun _ hb ↦ schedule_messages_need p P (tab w) hb i))
    (fun x e he ↦ Support.lifted _ (ready_guarded _ _ _ _ he) he) ?_ hd
  rintro a f e ⟨bs,hb,hs⟩
  refine (install_safe p P B w hs (some (a,f))).mono fun z hz ↦
    ⟨_, List.mem_cons_of_mem _ hb, Finset.union_subset hz.1 ?_, hz.2⟩
  exact schedule_opening_need p P (tab w) List.mem_cons_self

/-- The invariant is required at every read and sponge port, not midway through a
batch. Program and record ports can be interleaved while installing the batch. -/
theorem programmed_safe :
    letI := p.params
    Safe (guarded P w (shakeBytes_profile p)) (ready P w (shakeBytes_profile p))
      (realizeT w (programmed p P R b)) (hwEmpty _ _, ∅) := by
  let _ := p.params
  refine Support.fetch _ ?_
  have ht := boundary_get (tab w) (rows w)
  rw [assign_rows_tab] at ht
  rw [start_congr p P (tab w) R b ht]
  refine Support.seq (install_safe p P U w (bs := [])
    ⟨Finset.union_subset (Finset.empty_subset _) (boundary_need_subset p), fun _ h ↦ by cases h⟩
    none) fun _ e he ↦ Support.fetch _ ?_
  have hr : ready P w (shakeBytes_profile p) (e.1, e.2 ∪ (schedule p P (tab w)).initial.need) :=
    ⟨[none], List.mem_cons_self,
      Finset.union_subset he.1 (schedule_initial_need p P _ List.mem_cons_self), he.2⟩
  refine Support.seq (Support.compiled hPort (fun m B _ h ↦ sign_safe p P R B w m h)
    (ready_guarded _ _ _) _ hr) fun _ e' h ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Support.seq (Support.lifted _ (ready_guarded _ _ _ _ h) h) fun _ _ he' ↦ he'

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
