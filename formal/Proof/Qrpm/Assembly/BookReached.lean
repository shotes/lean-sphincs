module

public import Proof.Qrpm.Assembly.BookReachedCore
public import Proof.Qrpm.Assembly.BookGuard
public import Proof.Qrpm.Assembly.BookExtend
public import Proof.Qrpm.Assembly.BookCalls

@[expose] public section

/-!
# The page of every reachable leaf of the guarded signing scan

`reached_page`: start the guarded scan (`BookGuard`'s guards, history `initialHist π L`) on the
window of a request from a book state with saved page `L`, the `k` cells of the window fresh. Then
every reachable leaf has weight `0`, or its transcript is the stopped scan of a page `a`, and the
extended page `L' ⊇ L ∪ scanCalls` (at most `limit p` longer) is off the full frozen register and
carries the book state.

Each call is either on a guard site (zero, `g₃_zero`), or has an empty answer (zero,
`State.none_zero`), or is the projected call with fresh `k` cell and `k'`, `h` cells off the trial
registry, the page and the frozen rows (`g₃_good`, `State.extend_append`); the new `k` cell is off
the frozen rows by `frozen_k_free`, the new `k'` and `h` cells by the guards.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial Trial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

/-! ## Small facts -/

theorem wt_eq_zero_of_matrix {B : Type} [Fintype B] {τ : SubState B} (h : τ.matrix = 0) :
    Cut.wt τ = 0 := by
  rw [Cut.wt, h, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

theorem exists_diag_ne_zero {B : Type} [Fintype B] {τ : SubState B} (h : Cut.wt τ ≠ 0) :
    ∃ a, τ.matrix a a ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  refine h ?_
  rw [Cut.wt, Matrix.trace]
  simp [Matrix.diag, hn]

theorem pageReg_append_one (π : Equiv.Perm (X × Z)) (L : List Trial.Call) (c : Trial.Call) :
    Trial.pageReg π (L ++ [c]) =
      (insert (Trial.cq π c.1 c.2) (Trial.pageReg π L).1,
        insert c.1.1 (Trial.pageReg π L).2.1,
        insert (Trial.wq π c.1 c.2).1 (Trial.pageReg π L).2.2) := by
  simp only [Trial.pageReg, List.map_append, List.map_cons, List.map_nil, List.toFinset_append,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton]

theorem initialHist_append_one (π : Equiv.Perm (X × Z)) (L : List Trial.Call) (c : Trial.Call) :
    initialHist π (L ++ [c]) =
      (insert (Trial.wq π c.1 c.2).1 (initialHist π L).1,
        insert (Trial.cq π c.1 c.2) (initialHist π L).2) := by
  simp only [initialHist, pageReg_append_one]

theorem offW_append_one {π : Equiv.Perm (X × Z)} {L : List Trial.Call} {F : Hw X Z}
    (h : OffW (Trial.pageReg π L) F) (c : Trial.Call) (h₁ : F.1 (Trial.cq π c.1 c.2) = none)
    (h₂ : F.2.1 c.1.1 = none) (h₃ : F.2.2 (Trial.wq π c.1 c.2).1 = none) :
    OffW (Trial.pageReg π (L ++ [c])) F := by
  rw [pageReg_append_one]
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact h₁
    · exact h.1 z hz
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h₂
    · exact h.2.1 x hx
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h₃
    · exact h.2.2 x hx

/-! ## The invariant of the scan -/

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {A : QReg}

/-- **The invariant along the scan**: the history is that of the page, the page has room, it is
off the full frozen register, the book state holds, and the `k` cells of the remaining candidates
are fresh and distinct. -/
def ScanInv (bs : List (@Batch p.params)) (inp : Base → GraphSigner.Input) (h : Hist)
    (L : List Trial.Call) (rest : List Base) (ρ : SubState (A × Store p M)) : Prop :=
  h = initialHist π L ∧ L.length + rest.length ≤ 2^38 ∧
    OffW (Trial.pageReg π L) (Deploy.full π p P T y f) ∧ State π p P T y f t bs L ρ ∧
    QuerySupportedOn Prod.snd (Trial.FreshAll (S := @Joint.Coord p.params) (M := M)
      (Trial.cells inp rest)) ρ.matrix ∧ (Trial.cells inp rest).Nodup

/-- **One call of the scan** keeps the invariant or kills the branch. -/
theorem scanInv_step (m₀ : Finset (@Joint.Coord p.params) × M) (u : Mark M) (m : Req)
    (bs : List (@Batch p.params)) (hb0 : none ∈ bs) (h : Hist) (L : List Trial.Call)
    (b : Base) (rest : List Base) (ρ : SubState (A × Store p M))
    (r₁ r₂ : Option Z × (Finset (@Joint.Coord p.params) × M))
    (r₃ : Option X × (Finset (@Joint.Coord p.params) × M))
    (hi : ScanInv π p P T y f t bs (Trial.dinp p P T y f m) h L (b :: rest) ρ) :
    Cut.wt (g₃ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h)
        (inState (Trial.dinp p P T y f m b)) (u (Trial.dinp p P T y f m b)) ρ r₁ r₂ r₃) = 0 ∨
      ScanInv π p P T y f t bs (Trial.dinp p P T y f m) (upd π h (inState (Trial.dinp p P T y f m b)) r₁ r₂)
        (L ++ [(inState (Trial.dinp p P T y f m b), rAns r₁ r₂ r₃)]) rest
        (g₃ m₀ π (G₁ π p P T y f t h) (G₂ π p P T y f t h)
          (inState (Trial.dinp p P T y f m b)) (u (Trial.dinp p P T y f m b)) ρ r₁ r₂ r₃) := by
  let _ := p.params
  obtain ⟨hh, hlen, hoff, hst, hfr, hnd⟩ := hi
  set inp := Trial.dinp p P T y f m
  set s := inState (inp b)
  by_cases hw0 : Cut.wt ρ = 0
  · exact .inl (le_antisymm ((wt_g₃_le m₀ π _ _ s _ ρ r₁ r₂ r₃).trans hw0.le) bot_le)
  by_cases hbad : (wv π s r₁).1 ∈ guardX π p P T y f t h ∨ cv π s r₁ r₂ ∈ guardZ π p P T y f t h
  · exact .inl (wt_eq_zero_of_matrix (g₃_zero π p P T y f t m₀ h s (u (inp b)) ρ r₁ r₂ r₃ hbad))
  simp only [not_or] at hbad
  obtain ⟨hx, hz⟩ := hbad
  have hgood := g₃_good π p P T y f t m₀ h s (u (inp b)) ρ r₁ r₂ r₃ hx hz
  obtain ⟨o₁, m₁⟩ := r₁
  obtain ⟨o₂, m₂⟩ := r₂
  obtain ⟨o₃, m₃⟩ := r₃
  rcases o₁ with _ | z₁
  · exact .inl (wt_eq_zero_of_matrix (by
      rw [hgood]; exact hst.none_zero m₀ true s (u (inp b)) _ _ _ (.inl rfl)))
  rcases o₂ with _ | z₂
  · exact .inl (wt_eq_zero_of_matrix (by
      rw [hgood]; exact hst.none_zero m₀ true s (u (inp b)) _ _ _ (.inr (.inl rfl))))
  rcases o₃ with _ | x₀
  · exact .inl (wt_eq_zero_of_matrix (by
      rw [hgood]; exact hst.none_zero m₀ true s (u (inp b)) _ _ _ (.inr (.inr rfl))))
  refine .inr ?_
  -- the history, the page and the guards
  have hcard : L.length < 2^38 := by simp only [List.length_cons] at hlen; omega
  have hh1 : cutH h.1 = (Trial.pageReg π L).2.2 := by
    rw [hh, cutH_of_le ((card_initialHist π L).1.trans hcard.le)]
    rfl
  have hh2 : cutH h.2 = (Trial.pageReg π L).1 := by
    rw [hh, cutH_of_le ((card_initialHist π L).2.trans hcard.le)]
    rfl
  have hxL : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (Trial.pageReg π L).2.2 := fun hm ↦
    hx (Finset.mem_union.2 (.inr (hh1 ▸ hm)))
  have hcL : Trial.cq π s (z₁, z₂, x₀) ∉ (Trial.pageReg π L).1 := fun hm ↦
    hz (Finset.mem_union.2 (.inr (hh2 ▸ hm)))
  have hxR : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (reg π p P T y t).2.2 := fun hm ↦
    hx (Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inr hm))))
  have hcR : Trial.cq π s (z₁, z₂, x₀) ∉ (reg π p P T y t).1 := fun hm ↦
    hz (Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inr hm))))
  have hf : Supp {a : Store p M | Live.Fresh false s.1 a} ρ.matrix :=
    hfr.imp fun _ ha ↦ ha s.1 List.mem_cons_self
  have hst' := hst.extend_append m₀ s (u (inp b)) z₁ z₂ x₀ m₁ m₂ m₃ hf hxR hcR hxL hcL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [initialHist_append_one, ← hh]
    rfl
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  · refine offW_append_one hoff _ ?_ ?_ ?_
    · by_contra hne
      obtain ⟨r, hr⟩ := (Joint.frozen_h_isSome (material p P T) π y f _).1
        (Option.ne_none_iff_isSome.mp hne)
      exact hz (Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inl
        (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)))))
    · obtain ⟨a, ha⟩ := exists_diag_ne_zero hw0
      have hsafe := (hst.safe a a ha).1
      have hfa := (hf a a ha).1
      exact frozen_k_free π p P T y f (s := a.2) (fun c hc ↦ hsafe.2.1 none hb0 c hc) m b hfa.2
    · by_contra hne
      obtain ⟨r, hr⟩ := (Joint.frozen_k'_isSome (material p P T) π y f _).1
        (Option.ne_none_iff_isSome.mp hne)
      exact hx (Finset.mem_union.2 (.inl (Finset.mem_union.2 (.inl
        (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)))))
  · rw [hgood]
    exact hst'
  · exact freshAll_g₃ m₀ π _ _ s (u (inp b)) (List.nodup_cons.1 hnd).1
      (hfr.imp fun _ ha x hx ↦ ha x (List.mem_cons_of_mem _ hx)) _ _ _
  · exact (List.nodup_cons.1 hnd).2

/-- **The page of every reachable leaf of the guarded signing scan.** -/
theorem reached_page (m₀ : Finset (@Joint.Coord p.params) × M) (u : Mark M) (m : Req)
    (w : Word) (j : @Journal p.params) (L : List Trial.Call) (ρ : SubState (A × Store p M))
    (hs : Saved π p P T y f j L) (hst : letI := p.params; State π p P T y f t j.batches L ρ)
    (hb0 : letI := p.params; none ∈ j.batches) (hL : L.length ≤ 2^37)
    (hfresh : letI := p.params; QuerySupportedOn Prod.snd (Trial.FreshAll (S := @Joint.Coord p.params) (M := M)
      (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p)))) ρ.matrix)
    {tr : List (Base × HashOutput)} {σ : SubState (A × Store p M)}
    (hr : letI := p.params; Trial.Reached m₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) u digestLands (initialHist π L) (window id (base w) (limit p))
      ρ tr σ) :
    letI := p.params
    Cut.wt σ = 0 ∨ ∃ (L' : List Trial.Call) (a : Base → Trial.Ans),
      tr = grindR digestLands (Trial.yq π (Trial.dinp p P T y f m) a)
          (window id (base w) (limit p)) ∧
        Trial.scanCalls π (Trial.dinp p P T y f m) digestLands a (window id (base w) (limit p)) ⊆
          L' ∧ L ⊆ L' ∧ L'.length ≤ L.length + limit p ∧
        OffW (Trial.pageReg π L') (Deploy.full π p P T y f) ∧
        State π p P T y f t j.batches L' σ := by
  let _ := p.params
  have hlim : limit p ≤ 2^20 := by cases p <;> simp [limit]
  have hcn := Trial.cells_nodup p P T y f m w (n := limit p) (hlim.trans (by norm_num))
  have hinv : ScanInv π p P T y f t j.batches (Trial.dinp p P T y f m) (initialHist π L) L
      (window id (base w) (limit p)) ρ := by
    refine ⟨rfl, ?_, hs.off, hst, hfresh, hcn⟩
    rw [Trial.length_window]
    omega
  rcases Reached.calls m₀ π _ _ _ _ u digestLands
      (ScanInv π p P T y f t j.batches (Trial.dinp p P T y f m))
      (fun h L' b rest ρ' r₁ r₂ r₃ hi ↦
        scanInv_step π p P T y f t m₀ u m j.batches hb0 h L' b rest ρ' r₁ r₂ r₃ hi)
      hr (List.Nodup.of_map _ hcn) hinv with hz | ⟨h', a, rest, htr, hi⟩
  · exact .inl hz
  obtain ⟨-, -, hoff, hst', -, -⟩ := hi
  refine .inr ⟨_, a, htr, List.subset_append_right _ _, List.subset_append_left _ _, ?_, hoff, hst'⟩
  rw [List.length_append]
  have := Trial.scanCalls_length_le π (Trial.dinp p P T y f m) digestLands a
    (window id (base w) (limit p))
  rw [Trial.length_window] at this
  omega

end leanSphincs.QuantumGame.Qrpm.Book

end
