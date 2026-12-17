module

public import Proof.Quantum.StaticWave.Issued
public import Proof.Quantum.StaticWave.StoppedPay
public import Proof.Quantum.StaticWave.Backward

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Stopped GraphSigner Security QuantumBridge Concrete
  leanSphincs.Quantum.Fibers

/-- One page per distinct request. The failed page is retained, including
its rejected suffix; it has no batch and contributes no view. -/
structure Page [Params] where
  msg : Req
  word : Word
  scan : List Cell
  batch : Batch

namespace Page

variable [Params]

def Sound (L : ℕ) (r : Page) : Prop :=
  (∃ g : Base → HashOutput, r.scan = grindR digestLands g (window id (base r.word) L)) ∧
    accepted digestLands r.scan = r.batch.map Prod.fst

def feed (r : Page) := disclose (kept digestLands outputKept r.scan)

theorem hit_mem {r : Page} {L : ℕ} (hr : Sound L r) {a : Cell} {f : Found}
    (ha : r.batch = some (a,f)) : a ∈ r.scan ∧ digestLands a.2 = true := by
  have he := hr.2
  rw [ha] at he
  exact accepted_mem_hit digestLands he

theorem hit_of_mem {r : Page} {L : ℕ} (hr : Sound L r) {a : Cell} (ha : a ∈ r.scan)
    (hl : digestLands a.2 = true) : ∃ f, r.batch = some (a,f) := by
  have aux (g : Base → HashOutput) (bs : List Base) (h : a ∈ grindR digestLands g bs) :
      accepted digestLands (grindR digestLands g bs) = some a := by
    induction bs with
    | nil => simp [grindR] at h
    | cons b bs ih =>
      rw [grindR, List.mem_cons] at h
      rw [grindR, accepted]
      rcases h with rfl | hm
      · exact ite_eq_left hl
      · split
        · rename_i hp; simp [hp] at hm
        · rename_i hp; rw [ite_eq_right hp] at hm; exact ih hm
  have he := hr.2
  obtain ⟨g,hg⟩ := hr.1
  rw [hg] at he ha
  rw [aux g _ ha] at he
  cases h : r.batch with
  | none => simp [h] at he
  | some pair =>
    rcases pair with ⟨a', f⟩
    simp [h] at he
    exact ⟨f, congrArg (fun t ↦ some (t,f)) he.symm⟩

theorem feed_mem {r : Page} {L : ℕ} (hr : Sound L r) {a : Cell} {f : Found}
    (ha : r.batch = some (a,f)) : outputKept a.2 ∈ r.feed := by
  simp [feed, kept, hr.2, ha, disclose]

end Page

structure Journal [Params] where
  pages : List Page

namespace Journal

variable [Params]

def start : Journal := ⟨[]⟩
def push (j : Journal) (r : Page) : Journal := ⟨r :: j.pages⟩
def batches (j : Journal) : List Batch := j.pages.map Page.batch ++ [none]
def seen (j : Journal) : Multiset ForsPrice.View := (j.pages.map Page.feed).sum

theorem seen_push (j : Journal) (r : Page) : (j.push r).seen = j.seen + r.feed := by
  simp only [seen, push, List.map_cons, List.sum_cons, add_comm]

theorem batches_push (j : Journal) (r : Page) :
    (j.push r).batches = r.batch :: j.batches := rfl

theorem batch_root (j : Journal) : none ∈ j.batches := List.mem_append_right _ (by simp)

theorem mem_seen {j : Journal} {r : Page} (hr : r ∈ j.pages) {v : ForsPrice.View}
    (hv : v ∈ r.feed) : v ∈ j.seen := by
  unfold seen
  have hm := List.mem_map_of_mem (f := Page.feed) hr
  generalize j.pages.map Page.feed = l at hm ⊢
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rw [List.sum_cons, Multiset.mem_add]
    rcases List.mem_cons.mp hm with he | hl
    · exact .inl (he ▸ hv)
    · exact .inr (ih hl)

/-- Validity keeps the unique base for *every* request in the table. The log
keeps every occurrence in order, even when no page is appended. -/
structure Fits (valid : Page → Prop) (reply : Page → Resp) (j : Journal) (l : Log) (t : Cut.Memo) : Prop where
  pages : ∀ r ∈ j.pages, valid r
  word : ∀ r ∈ j.pages, t r.msg = some r.word
  used : ∀ m u, t m = some u → ∃ r ∈ j.pages, r.msg = m ∧ r.word = u
  log : ∀ e ∈ l, ∃ r ∈ j.pages, e = (r.msg, reply r)
  listed : ∀ r ∈ j.pages, (r.msg, reply r) ∈ l

variable {valid : Page → Prop} {reply : Page → Resp} {j : Journal} {l : Log} {t : Cut.Memo}

theorem fits_start : Fits valid reply start [] (fun _ ↦ none) := by
  constructor <;> simp [start]

theorem Fits.push (h : Fits valid reply j l t) (r : Page) (hr : valid r) (hm : t r.msg = none) :
    Fits valid reply (j.push r) (l ++ [(r.msg,reply r)]) (Function.update t r.msg (some r.word)) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun m u he ↦ ?_, fun e he ↦ ?_, fun s hs ↦ ?_⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact hr
    · exact h.pages s hs
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact Function.update_self ..
    · have hn : s.msg ≠ r.msg := by
        intro he
        have hw := h.word s hs
        rw [he,hm] at hw
        contradiction
      rw [Function.update_of_ne hn, h.word s hs]
  · by_cases hm' : m = r.msg
    · subst m
      rw [Function.update_self] at he
      exact ⟨r, List.mem_cons_self .., rfl, Option.some.inj he⟩
    · rw [Function.update_of_ne hm'] at he
      obtain ⟨s,hs,he⟩ := h.used m u he
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨s,hs,hs'⟩ := h.log e he
      exact ⟨s,List.mem_cons_of_mem _ hs,hs'⟩
    · exact ⟨r,List.mem_cons_self ..,List.mem_singleton.mp he⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_left _ (h.listed s hs)

theorem Fits.reuse (h : Fits valid reply j l t) {r : Page} (hr : r ∈ j.pages) :
    Fits valid reply j (l ++ [(r.msg,reply r)]) t := by
  refine ⟨h.pages, h.word, h.used, fun e he ↦ ?_, fun s hs ↦ List.mem_append_left _ (h.listed s hs)⟩
  exact (List.mem_append.mp he).elim (h.log e) fun he ↦ ⟨r,hr,List.mem_singleton.mp he⟩

end Journal
end leanSphincs.QuantumGame.StaticWave
