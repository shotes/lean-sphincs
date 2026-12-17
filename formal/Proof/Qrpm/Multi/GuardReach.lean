module

public import Proof.Qrpm.Multi.GuardOff
public import Proof.Qrpm.Multi.GuardRegistry
public import Proof.Qrpm.Multi.BookState

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
  Trial Pages
open QuantumGame.Qrpm.Book (Hist initialHist upd wt_eq_zero_of_matrix exists_diag_ne_zero
  initialHist_append_one offW_append_one)
open scoped Classical ENNReal

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : QReg}

/-- Physical state of one guarded scan. The visited page list is common to all users. -/
def Scan (bs : Fin n → List (@Batch p.params)) (inp : Base → GraphSigner.Input) (h : Hist)
    (L : List Trial.Call) (rest : List Base) (ρ : SubState (D × Live.State X Z S M)) : Prop :=
  letI := p.params
  h = initialHist π L ∧ L.length + rest.length ≤ 2^87 ∧
    OffW (Trial.pageReg π L) (fullJ π p A T y f) ∧
    StateJ π p A T y f t (gReg (mats p A T) y π t) bs L ρ ∧
    QuerySupportedOn Prod.snd (Trial.FreshAll (S := S) (M := M) (Trial.cells inp rest)) ρ.matrix ∧
    (Trial.cells inp rest).Nodup

variable (m₀ : Finset S × M) (u : Mark M) (i : Fin n) (m : Req)

private theorem step (bs : Fin n → List (@Batch p.params)) (hb : ∀ j, none ∈ bs j)
    (h : Hist) (L : List Trial.Call) (b : Base) (rest : List Base)
    (ρ : SubState (D × Live.State X Z S M)) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M))
    (hi : Scan π p A T y f t bs (dinp p (A i) (T i) (y i) f m) h L (b :: rest) ρ) :
    let inp := dinp p (A i) (T i) (y i) f m
    let s := inState (inp b)
    let σ := g₃ m₀ π (first π p A T y f t h) (second π p A T y f t h) s (u (inp b)) ρ r₁ r₂ r₃
    Cut.wt σ = 0 ∨ Scan π p A T y f t bs inp (upd π h s r₁ r₂)
      (L ++ [(s, rAns r₁ r₂ r₃)]) rest σ := by
  let _ := p.params
  intro inp s σ
  obtain ⟨rfl, hlen, hoff, hst, hfr, hnd⟩ := hi
  by_cases hw0 : Cut.wt ρ = 0
  · exact .inl (le_antisymm ((wt_g₃_le m₀ π _ _ s _ ρ r₁ r₂ r₃).trans hw0.le) bot_le)
  by_cases hbad : (wv π s r₁).1 ∈ guardX π p A T y f t (initialHist π L) ∨
      cv π s r₁ r₂ ∈ guardZ π p A T y f t (initialHist π L)
  · exact .inl (wt_eq_zero_of_matrix (g₃_zero π p A T y f t m₀ _ s (u (inp b)) ρ r₁ r₂ r₃ hbad))
  obtain ⟨hx, hz⟩ := not_or.mp hbad
  have hgood : σ = t₃ m₀ π true s (u (inp b)) ρ r₁ r₂ r₃ :=
    g₃_good π p A T y f t m₀ _ s _ ρ r₁ r₂ r₃ hx hz
  have hsav := guard_saved π p A T y f t ((Nat.le_add_right _ _).trans hlen)
  have hreg := guard_trials π p A T y f t (initialHist π L)
  have hf : Qrom.Assembly.Trial.Supp {a : Live.State X Z S M | Live.Fresh false s.1 a} ρ.matrix :=
    hfr.imp fun _ ha ↦ ha s.1 List.mem_cons_self
  obtain ⟨a,ha⟩ := exists_diag_ne_zero hw0
  have hf₀ := free_input π p A T y f (hst.safe a a ha).1 hb i m b (hf a a ha).1.2
  have hoff' := offW_append_one hoff (s, rAns r₁ r₂ r₃)
    (free_cap π p A T y f t _ hz) hf₀ (free_rate π p A T y f t _ hx)
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  refine ⟨?_, ?_, hoff', ?_, ?_, (List.nodup_cons.mp hnd).2⟩
  · rw [initialHist_append_one]; rfl
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  · rw [hgood] at hn ⊢
    have hv : ¬(r₁.1 = none ∨ r₂.1 = none ∨ r₃.1 = none) :=
      fun h ↦ hn (wt_eq_zero_of_matrix (hst.none_zero m₀ true s (u (inp b)) r₁ r₂ r₃ h))
    obtain ⟨_ | z₁, m₁⟩ := r₁
    · exact (hv (.inl rfl)).elim
    obtain ⟨_ | z₂, m₂⟩ := r₂
    · exact (hv (.inr (.inl rfl))).elim
    obtain ⟨_ | x₀, m₃⟩ := r₃
    · exact (hv (.inr (.inr rfl))).elim
    exact hst.extend_append m₀ s (u (inp b)) z₁ z₂ x₀ m₁ m₂ m₃ hf
      (fun h ↦ hx (hreg.1 h)) (fun h ↦ hz (hreg.2 h)) (fun h ↦ hx (hsav.1 h)) (fun h ↦ hz (hsav.2 h))
  · exact freshAll_g₃ m₀ π _ _ s (u (inp b)) (List.nodup_cons.mp hnd).1
      (hfr.imp fun _ ha x hx ↦ ha x (List.mem_cons_of_mem _ hx)) _ _ _

/-- A nonzero guarded trajectory extends the common saved list by exactly the stopped
prefix. This includes the last rejected trial if the window is exhausted. -/
theorem reached_page (w : Word) (j : Fin n → @Journal p.params) (L : List Trial.Call)
    (ρ : SubState (D × Live.State X Z S M)) (hs : SavedJ π p A T y f j L)
    (hst : letI := p.params
      StateJ π p A T y f t (gReg (mats p A T) y π t) (batchesJ j) L ρ)
    (hL : L.length + limit p ≤ 2^87)
    (hfresh : letI := p.params; QuerySupportedOn Prod.snd (Trial.FreshAll (S := S) (M := M)
      (Trial.cells (dinp p (A i) (T i) (y i) f m) (window id (base w) (limit p)))) ρ.matrix)
    {tr : List (Base × HashOutput)} {σ : SubState (D × Live.State X Z S M)}
    (hr : letI := p.params
      Reached m₀ π (first π p A T y f t) (second π p A T y f t) (upd π)
        (dinp p (A i) (T i) (y i) f m) u digestLands (initialHist π L)
        (window id (base w) (limit p)) ρ tr σ) :
    letI := p.params
    let inp := dinp p (A i) (T i) (y i) f m
    let ws := window id (base w) (limit p)
    Cut.wt σ = 0 ∨ ∃ (L' : List Trial.Call) (a : Base → Trial.Ans),
      tr = grindR digestLands (Trial.yq π inp a) ws ∧ Trial.scanCalls π inp digestLands a ws ⊆ L' ∧
      L ⊆ L' ∧ L'.length ≤ L.length + limit p ∧ OffW (Trial.pageReg π L') (fullJ π p A T y f) ∧
      StateJ π p A T y f t (gReg (mats p A T) y π t) (batchesJ j) L' σ := by
  let _ := p.params
  have hlim : limit p ≤ 2^20 := by cases p <;> simp [limit]
  have hcn := cells_nodup p (A i) (T i) (y i) f m w (n := limit p) (hlim.trans (by norm_num))
  let inp := dinp p (A i) (T i) (y i) f m
  have hinv : Scan π p A T y f t (batchesJ j) inp (initialHist π L) L (window id (base w) (limit p)) ρ :=
    ⟨rfl, by rw [Trial.length_window]; exact hL, hs.off, hst, hfresh, hcn⟩
  rcases Reached.calls m₀ π _ _ _ _ u digestLands (Scan π p A T y f t (batchesJ j) inp)
      (step π p A T y f t m₀ u i m (batchesJ j) (none_mem_batchesJ j))
      hr (List.Nodup.of_map _ hcn) hinv with hz | ⟨_, a, _, he, hscan⟩
  · exact .inl hz
  refine .inr ⟨_, a, he, List.subset_append_right _ _, List.subset_append_left _ _, ?_,
    hscan.2.2.1, hscan.2.2.2.1⟩
  rw [List.length_append]
  exact Nat.add_le_add_left ((scanCalls_length_le π inp digestLands a _).trans
    (Trial.length_window ..).le) _

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
