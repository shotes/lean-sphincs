module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.BookRepeatScan
public import Proof.Qrpm.Assembly.BookExtendStep

@[expose] public section

/-!
# The repeated scan of a saved page, on the ledger state

A page `r` of the journal was saved with the answers of its physical reads (`Saved.record`), and
the ledger state keeps them in the decompressed basis (`State.reads`). The repeated scan of the
page, by the actual calls (`Trial.scanV false`), then answers the transcript `r.scan` on every
branch and keeps the weight and the masses of the shadow events (`bad`, memory- and
hardwire-blind) exactly.

* `state_join_qpost`, `state_t₃`, `graded_t₃`: one read (one actual call) keeps the ledger state
  (`safe`, `total`, `fixed`, `reads`), the grade raised by one (three).
* `scan_repeat_book`: **the reserve through the repeated scan of a saved page**.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {A : QReg}

/-- **A read keeps the ledger state.** -/
theorem state_join_qpost (m₀ : Finset (@Joint.Coord p.params) × M)
    {bs : List (@Batch p.params)} {L : List Trial.Call}
    (c : HwRead X Z (Finset (@Joint.Coord p.params) × M)) (r : c.Result)
    {σ : SubState (A × Store p M)} (h : State π p P T y f t bs L σ) :
    State π p P T y f t bs L (Trial.join (Trial.qpost m₀ c σ r)) where
  safe := Trial.supp_join (Trial.supp_qpost_hw m₀
    (fun a b e hb ↦ by change Deploy.SafeW π p P T y f bs a.2.1; rw [e]; exact hb) c r h.safe)
  total := (Qrom.Assembly.Trial.dsupp_noBot_iff _).2 (Trial.decNoBot_join
    (Trial.decNoBot_qpost m₀ c r ((Qrom.Assembly.Trial.dsupp_noBot_iff _).1 h.total)))
  fixed := keeps3_frame (SubInstrument.relabel (Equiv.uniqueProd A Unit)) ()
    _ (keeps3_read m₀ _ t c (Trial.rsplit c A) r σ.matrix h.fixed)
  reads := Trial.dsupp_join (Trial.dsupp_qpost_page m₀ π L c r h.reads)

theorem graded_join_qpost (m₀ : Finset (@Joint.Coord p.params) × M)
    (c : HwRead X Z (Finset (@Joint.Coord p.params) × M)) (r : c.Result) {n : ℕ}
    {σ : SubState (A × Store p M)} (h : Trial.Graded π p (material p P T) y f n σ) :
    Trial.Graded π p (material p P T) y f (n + 1) (Trial.join (Trial.qpost m₀ c σ r)) :=
  Trial.grade_join π p (material p P T) y f (Trial.graded_qpost m₀ π p (material p P T) y f c r h)

/-- **An actual call keeps the ledger state.** -/
theorem state_t₃ (m₀ : Finset (@Joint.Coord p.params) × M) {bs : List (@Batch p.params)}
    {L : List Trial.Call} (s : X × Z) (u : X × Z → M → Option X → M)
    {σ : SubState (A × Store p M)} (h : State π p P T y f t bs L σ) (r₁ r₂ r₃) :
    State π p P T y f t bs L (Trial.t₃ m₀ π false s u σ r₁ r₂ r₃) := by
  have h₁ : State π p P T y f t bs L (Trial.t₁ m₀ π false s σ r₁) := by
    rw [Trial.t₁_false]
    exact state_join_qpost π p P T y f t m₀ (.readK s.1 fun m o ↦ (m.1, keepR m.2 o)) r₁ h
  have h₂ : State π p P T y f t bs L (Trial.t₂ m₀ π false s σ r₁ r₂) := by
    rw [Trial.t₂_false]
    exact state_join_qpost π p P T y f t m₀ (.readK' (Trial.wv π s r₁).1 fun m o ↦ (m.1, keepR m.2 o)) r₂ h₁
  exact state_join_qpost π p P T y f t m₀ (.readH (Trial.cv π s r₁ r₂) fun m o ↦ (m.1, u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂) m.2 o)) r₃ h₂

/-- **An actual call raises the grade by three.** -/
theorem graded_t₃ (m₀ : Finset (@Joint.Coord p.params) × M) (s : X × Z)
    (u : X × Z → M → Option X → M) {n : ℕ} {σ : SubState (A × Store p M)}
    (h : Trial.Graded π p (material p P T) y f n σ) (r₁ r₂ r₃) :
    Trial.Graded π p (material p P T) y f (n + 3) (Trial.t₃ m₀ π false s u σ r₁ r₂ r₃) := by
  have h₁ : Trial.Graded π p (material p P T) y f (n + 1) (Trial.t₁ m₀ π false s σ r₁) := by
    rw [Trial.t₁_false]
    exact graded_join_qpost π p P T y f m₀ (.readK s.1 fun m o ↦ (m.1, keepR m.2 o)) r₁ h
  have h₂ : Trial.Graded π p (material p P T) y f (n + 1 + 1) (Trial.t₂ m₀ π false s σ r₁ r₂) := by
    rw [Trial.t₂_false]
    exact graded_join_qpost π p P T y f m₀ (.readK' (Trial.wv π s r₁).1 fun m o ↦ (m.1, keepR m.2 o)) r₂ h₁
  exact graded_join_qpost π p P T y f m₀ (.readH (Trial.cv π s r₁ r₂) fun m o ↦ (m.1, u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂) m.2 o)) r₃ h₂

theorem memBlind_bad (j : @Journal p.params) (d : Multiset (@Security.ForsPrice.View p.params)) :
    Trial.MemBlind (bad (M := M) π p P T y f t j d) := by
  rintro ⟨D, W, m⟩ ⟨D', W', m'⟩ h₁ -
  change D = D' at h₁
  subst h₁
  exact mem_bad_blind

/-- **The reserve through the repeated scan of a saved page**: if the continuation at the saved
transcript `r.scan` is within the reserve on every ledger state graded `n + 3 · limit p`, the
repeated scan by the actual calls is within the same reserve. -/
theorem scan_repeat_bookB (m₀ : Finset (@Joint.Coord p.params) × M) (u : Mark M)
    {j : @Journal p.params} {L : List Trial.Call} {r : @Page p.params} {n s : ℕ}
    {ρ : SubState (A × Store p M)} (h : letI := p.params; State π p P T y f t j.batches L ρ)
    (saved : Saved π p P T y f j L) (hr : letI := p.params; r ∈ j.pages)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    {F : List (Base × HashOutput) → SubState (A × Store p M) → ℝ≥0∞}
    (hF : ∀ tr, Cut.Payoff (F tr)) {c k e : ℝ≥0∞}
    (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hB : ∀ d (s s' : Store p M), s'.1 = s.1 → s' ∈ B d → s ∈ B d)
    (hc : letI := p.params; ∀ σ : SubState (A × Store p M), State π p P T y f t j.batches L σ →
      Trial.Graded π p (material p P T) y f (n + 3 * limit p) σ →
      F r.scan σ ^ (2⁻¹ : ℝ) ≤ (
        Cut.reserve (Cut.predicted B j.seen s σ) (c * wt σ) (wt σ) k e)) :
    (letI := p.params; Trial.scanV m₀ π (Trial.dinp p P T y f r.msg) u digestLands false
        (window id (base r.word) (limit p)) F ρ) ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted B j.seen s ρ) (c * wt ρ) (wt ρ) k e) := by
  let _ := p.params
  obtain ⟨a, hscan, hsub⟩ := saved.record r hr
  set inp := Trial.dinp p P T y f r.msg
  set bs := window id (base r.word) (limit p)
  have hpage : DSupp (Set.univ ∩ Trial.PageD π (Trial.scanCalls π inp digestLands a bs))
      ρ.matrix := by
    rw [Set.univ_inter]
    exact h.reads.mono (Trial.pageD_mono π hsub)
  have hW : Supp (Trial.WFreeL π (Trial.scanCalls π inp digestLands a bs)) ρ.matrix := by
    refine QuerySupportedOn.mono h.safe fun x hx c' hc' ↦ ?_
    have hoff := offW_of_within hx.1 saved.off
    have hc'' := hsub hc'
    exact ⟨hoff.2.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ c.1.1) hc'')),
      hoff.2.2 _ (List.mem_toFinset.mpr
        (List.mem_map_of_mem (f := fun c ↦ (Trial.wq π c.1 c.2).1) hc'')),
      hoff.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ Trial.cq π c.1 c.2) hc''))⟩
  have hR := (Trial.dsupp_repV_of_page π inp digestLands a bs hpage hW).mono
    Set.inter_subset_right
  refine Trial.scan_repeat_reserve m₀ π inp u digestLands B
    (fun d s s' h₁ _ ↦ ⟨hB d s' s h₁, hB d s s' h₁.symm⟩) j.seen s a bs hF
    (fun n σ ↦ State π p P T y f t j.batches L σ ∧ Trial.Graded π p (material p P T) y f n σ)
    (fun n s' u' σ r₁ r₂ r₃ hσ ↦ ⟨state_t₃ π p P T y f t m₀ s' u' hσ.1 r₁ r₂ r₃,
      graded_t₃ π p P T y f m₀ s' u' hσ.2 r₁ r₂ r₃⟩)
    (fun n n' σ hn hσ ↦ ⟨hσ.1, Trial.graded_mono π p (material p P T) y f hn hσ.2⟩) n
    (fun σ hσ ↦ ?_) ⟨h, hg⟩ hR
  rw [← hscan]
  refine hc σ hσ.1 ?_
  have e : bs.length = limit p := Stopped.length_window _ _ _
  rw [← e]
  exact hσ.2

/-- **The reserve through the repeated scan of a saved page**: if the continuation at the saved
transcript `r.scan` is within the reserve on every ledger state graded `n + 3 · limit p`, the
repeated scan by the actual calls is within the same reserve. -/
theorem scan_repeat_book (m₀ : Finset (@Joint.Coord p.params) × M) (u : Mark M)
    {j : @Journal p.params} {L : List Trial.Call} {r : @Page p.params} {n s : ℕ}
    {ρ : SubState (A × Store p M)} (h : letI := p.params; State π p P T y f t j.batches L ρ)
    (saved : Saved π p P T y f j L) (hr : letI := p.params; r ∈ j.pages)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    {F : List (Base × HashOutput) → SubState (A × Store p M) → ℝ≥0∞}
    (hF : ∀ tr, Cut.Payoff (F tr)) {c k e : ℝ≥0∞}
    (hc : letI := p.params; ∀ σ : SubState (A × Store p M), State π p P T y f t j.batches L σ →
      Trial.Graded π p (material p P T) y f (n + 3 * limit p) σ →
      F r.scan σ ^ (2⁻¹ : ℝ) ≤ (
        Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) j.seen s σ) (c * wt σ) (wt σ) k e)) :
    (letI := p.params; Trial.scanV m₀ π (Trial.dinp p P T y f r.msg) u digestLands false
        (window id (base r.word) (limit p)) F ρ) ^ (2⁻¹ : ℝ) ≤ (letI := p.params;
      Cut.reserve (Cut.predicted (bad (M := M) π p P T y f t j) j.seen s ρ) (c * wt ρ) (wt ρ) k e) :=
  scan_repeat_bookB π p P T y f t m₀ u h saved hr hg hF _
    (fun _ ⟨_, _, _⟩ ⟨_, _, _⟩ h₁ hs ↦ by subst h₁; exact mem_bad_blind.1 hs) hc

end leanSphincs.QuantumGame.Qrpm.Book
