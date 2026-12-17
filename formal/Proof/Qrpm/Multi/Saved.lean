module

public import Proof.Qrpm.Multi.Hardware
public import Proof.Qrpm.Multi.Journal
public import Proof.Qrpm.Assembly.BookCalls
public import Proof.Qrpm.Assembly.DeployBook

@[expose] public section

/-!
# One global list of saved physical calls for all users

All users' stopped scans are recorded in **one** chronological list `L` of physical calls
`(input state, answers of the k, k', h reads)`. `SavedJ j L` asserts that the read cells of `L` are
off the shared frozen register `fullJ` and that every page of every user is the stopped `grindR`
scan of some answers whose visited calls are in `L`.

* `SavedJ.local`: each user's slice is the scalar `Book.Saved` of that user (on injective joint
  capacities the shared register contains every user's register).
* `savedJ_start`, `SavedJ.mono`, `SavedJ.push`: the empty start; the list grows; a first request at
  `u` adds its page at `u` and its visited prefix to `L`, while every other slice only weakens along
  `L ⊆ L'`.
* `SavedJ.reports`: if the live databases hold the calls of `L`, every page of every user reports
  the **shared** total table `totalJ` (the frozen forest of all users over the live databases).
* `offW_pageReg_mono`, `pageReg_subset`: registry inclusion along `L ⊆ L'`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security Keyed Shared GraphRuntime.Staged GraphRuntime.Staged.Pruning
open _root_.Quantum
open _root_.Quantum.Sponge hiding dw
open scoped Classical

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The saved calls of all users**: off the shared frozen register, and every page of every user
is the stopped scan of answers whose visited calls are saved. -/
structure SavedJ (j : Fin n → @Journal p.params) (L : List Trial.Call) : Prop where
  off : DeployTrial.OffW (Trial.pageReg π L) (fullJ π p A T y f)
  record : letI := p.params; ∀ i, ∀ r ∈ (j i).pages, ∃ a : Base → Trial.Ans,
    r.scan = grindR digestLands (Trial.yq π (Trial.dinp p (A i) (T i) (y i) f r.msg) a)
      (window id (base r.word) (limit p)) ∧
    Trial.scanCalls π (Trial.dinp p (A i) (T i) (y i) f r.msg) digestLands a
      (window id (base r.word) (limit p)) ⊆ L

/-- The shared total table: the frozen forest of all users over the live databases. -/
noncomputable abbrev totalJ (D₀ : DbReg X Z) : SpongeKeys X Z :=
  overwrite (fullJ π p A T y f) (DbReg.toDbs D₀).fill

variable {π p A T y f}

theorem pageReg_subset {L L' : List Trial.Call} (h : L ⊆ L') :
    (Trial.pageReg π L).1 ⊆ (Trial.pageReg π L').1 ∧ (Trial.pageReg π L).2.1 ⊆ (Trial.pageReg π L').2.1 ∧
      (Trial.pageReg π L).2.2 ⊆ (Trial.pageReg π L').2.2 := by
  have k {β : Type} [DecidableEq β] (g : Trial.Call → β) :
      (L.map g).toFinset ⊆ (L'.map g).toFinset := fun z hz ↦
    List.mem_toFinset.mpr (List.map_subset g h (List.mem_toFinset.mp hz))
  exact ⟨k _, k _, k _⟩

theorem offW_pageReg_mono {L L' : List Trial.Call} (h : L ⊆ L') {W : Hw X Z}
    (hW : DeployTrial.OffW (Trial.pageReg π L') W) : DeployTrial.OffW (Trial.pageReg π L) W := by
  obtain ⟨h1, h2, h3⟩ := pageReg_subset (π := π) h
  exact ⟨fun z hz ↦ hW.1 z (h1 hz), fun x hx ↦ hW.2.1 x (h2 hx), fun x hx ↦ hW.2.2 x (h3 hx)⟩

/-- **Each user's slice is the scalar saved journal.** -/
theorem SavedJ.local {j : Fin n → @Journal p.params} {L : List Trial.Call}
    (h : SavedJ π p A T y f j L) (hi : Function.Injective (capJ π p A T y f)) (u : Fin n) :
    Book.Saved π p (A u) (T u) (y u) f (j u) L :=
  ⟨offW_full h.off hi u, h.record u⟩

theorem savedJ_start : SavedJ π p A T y f (fun _ ↦ @Journal.start p.params) [] := by
  let _ := p.params
  refine ⟨⟨fun z hz ↦ absurd hz (by simp [Trial.pageReg]), fun x hx ↦ absurd hx
    (by simp [Trial.pageReg]), fun x hx ↦ absurd hx (by simp [Trial.pageReg])⟩, ?_⟩
  intro i r hr
  exact absurd hr (by simp [Journal.start])

/-- **The saved list may grow**, keeping its cells off the shared register. -/
theorem SavedJ.mono {j : Fin n → @Journal p.params} {L L' : List Trial.Call}
    (h : SavedJ π p A T y f j L) (hL : L ⊆ L')
    (hoff : DeployTrial.OffW (Trial.pageReg π L') (fullJ π p A T y f)) :
    SavedJ π p A T y f j L' :=
  ⟨hoff, fun i r hr ↦ let ⟨a, he, hs⟩ := h.record i r hr; ⟨a, he, fun _ hx ↦ hL (hs hx)⟩⟩

/-- **A first request at `u`**: its page at `u`, its visited calls in the grown list; the other
slices weaken along the inclusion. -/
theorem SavedJ.push {j : Fin n → @Journal p.params} {L L' : List Trial.Call}
    (h : SavedJ π p A T y f j L) (hL : L ⊆ L')
    (hoff : DeployTrial.OffW (Trial.pageReg π L') (fullJ π p A T y f)) (u : Fin n) (m : Req)
    (w : Word) (a : Base → Trial.Ans)
    (hc : letI := p.params; Trial.scanCalls π (Trial.dinp p (A u) (T u) (y u) f m) digestLands a
      (window id (base w) (limit p)) ⊆ L') :
    letI := p.params
    SavedJ π p A T y f (pushAt j u
      (DeployTrial.page π p (A u) (T u) (y u) f t m w
        (grindR digestLands (Trial.yq π (Trial.dinp p (A u) (T u) (y u) f m) a)
          (window id (base w) (limit p))))) L' := by
  let _ := p.params
  refine ⟨hoff, fun i r hr ↦ ?_⟩
  rcases mem_pushAt_pages.mp hr with ⟨rfl, rfl⟩ | hr
  · exact ⟨a, rfl, hc⟩
  · exact (h.mono hL hoff).record i r hr

/-- **Every page of every user reports the shared total table** when the live databases hold the
saved calls. -/
theorem SavedJ.reports {j : Fin n → @Journal p.params} {L : List Trial.Call}
    (hs : SavedJ π p A T y f j L) {D₀ : DbReg X Z} (hfix : ∀ c ∈ L, Trial.FixD π c D₀) (u : Fin n) :
    letI := p.params
    ∀ r ∈ (j u).pages, Book.reports π p (A u) (T u) (y u) (totalJ π p A T y f D₀) r := by
  let _ := p.params
  intro r hr c hc
  obtain ⟨a, hscan, hsub⟩ := hs.record u r hr
  rw [hscan] at hc
  obtain ⟨hcall, hval⟩ := Book.mem_grindR_scanCalls π _ _ a _ hc
  have hcL := hsub hcall
  obtain ⟨f1, f2, f3⟩ := hfix _ hcL
  have o1 := hs.off.2.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ c.1.1) hcL))
  have o2 := hs.off.2.2 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ (Trial.wq π c.1 c.2).1) hcL))
  have o3 := hs.off.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem
    (f := fun c : Trial.Call ↦ Trial.cq π c.1 c.2) hcL))
  rw [hval, ← Book.dinp_val p (A u) (T u) (y u) f r.msg c.1]
  refine Book.keccakT_call π p _ _ _ ?_ ?_ ?_
  · change ((fullJ π p A T y f).2.1 _).getD _ = _
    rw [o1, Option.getD_none]
    exact Dbs.fill_k f1
  · change ((fullJ π p A T y f).2.2 _).getD _ = _
    rw [o2, Option.getD_none]
    exact Dbs.fill_k' f2
  · change ((fullJ π p A T y f).1 _).getD _ = _
    rw [o3, Option.getD_none]
    exact Dbs.fill_h f3

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
