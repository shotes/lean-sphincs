module

public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Assembly.BookRepeatScan
public import Proof.Qrpm.Assembly.BookRepeat

@[expose] public section

/-!
# Repeated requests on the common store

A repeat of `(u, m)` reruns the stopped scan of `u`'s saved page on the actual calls, without a new
sample. The saved page lies in the **global** saved list, so its calls hold in the page event of the
book state, and its cells are off the shared register (`SavedJ.off`).

* `Kept bank`: a bank kept exactly by every actual call on its page. The completion averages of
  memory-blind events over any finite uniform tape are kept (`kept_bankOf`); in particular every
  vector forecast `Tapes.expect r d (fun e ↦ mass (E e) ρ)` (`bankOf`).
* `trial_repeat_bank`, `scan_repeat_bank`: a continuation within `reserve (bank ·) (c · wt) wt k e`
  at the page transcript gives the same reserve before the repeated scan, for any invariant kept by
  every actual call.
* `stateJ_qpost`, `stateJ_t₃`: an actual call keeps the book state of the common store (and raises
  the global grade by three, `gradedJ_t₃`).
* `scan_repeat_bookJ`: **the reserve through the repeated scan of a saved page of any user** on the
  common book state.
* `repeat_fits`, `repeat_room`, `repeat_page`, `RoomJ.repeat_scan`, `validJ_repeat`: the repeat
  appends the real reply to the tagged log, leaves journals, memo and saved list, consumes one
  attempt, and keeps the book valid on every state its scan reaches.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  GraphSigner QuantumBridge Security Keyed Shared GraphRuntime.Staged GraphRuntime.Staged.Pruning
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Live Trial
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.Trial (Supp DSupp DbFree)
open scoped Classical ENNReal

section generic

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {D : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-- **A bank kept by every actual call on its page.** -/
def Kept (bank : SubState (D × St) → ℝ≥0∞) : Prop :=
  ∀ (s : X × Z) (q : Ans) (u : X × Z → M → Option X → M) (ρ : SubState (D × St)),
    DSupp (FixCall π s q) ρ.matrix →
      ∑' r₁, ∑' r₂, ∑' r₃, bank (t₃ m₀ π false s u ρ r₁ r₂ r₃) = bank ρ

/-- The completion average of events over a finite uniform tape. -/
noncomputable def bankOf {Θ : Type} [Fintype Θ] (E : Θ → Set St) (ρ : SubState (D × St)) :
    ℝ≥0∞ :=
  avg fun τ ↦ mass (E τ) ρ

/-- **Completion averages of memory-blind events are kept.** -/
theorem kept_bankOf {Θ : Type} [Fintype Θ] [Nonempty Θ] (E : Θ → Set St) (hE : ∀ τ, MemBlind (E τ)) :
    Kept m₀ π (D := D) (bankOf E) := by
  intro s q u ρ hρ
  unfold bankOf
  calc ∑' r₁, ∑' r₂, ∑' r₃, avg (fun τ ↦ mass (E τ) (t₃ m₀ π false s u ρ r₁ r₂ r₃))
      = avg (fun τ ↦ ∑' r₁, ∑' r₂, ∑' r₃, mass (E τ) (t₃ m₀ π false s u ρ r₁ r₂ r₃)) := by
        simp only [avg_tsum]
    _ = _ := avg_congr fun τ ↦ by
        simp only [mass_diag]
        exact trial_mass m₀ π s q u (hE τ) hρ

variable {m₀ π}

/-- **A reserve through a call on its page**, for a kept bank. -/
theorem trial_repeat_bank {bank : SubState (D × St) → ℝ≥0∞} (hb : Kept m₀ π bank) (s : X × Z)
    (q : Ans) (u : X × Z → M → Option X → M) {F : HashOutput → SubState (D × St) → ℝ≥0∞}
    (hF : ∀ y, Payoff (F y)) {c k e : ℝ≥0∞} {ρ : SubState (D × St)}
    (hc : ∀ r₁ r₂ r₃, F (outq π s q) (t₃ m₀ π false s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      reserve (bank (t₃ m₀ π false s u ρ r₁ r₂ r₃))
        (c * wt (t₃ m₀ π false s u ρ r₁ r₂ r₃)) (wt (t₃ m₀ π false s u ρ r₁ r₂ r₃)) k e)
    (hρ : DSupp (FixCall π s q) ρ.matrix) :
    trial m₀ π false s u F ρ ^ (2⁻¹ : ℝ) ≤ reserve (bank ρ) (c * wt ρ) (wt ρ) k e := by
  rw [trial_fixed m₀ π s q u hF hρ]
  refine (reserve_tsum fun r₁ ↦ reserve_tsum fun r₂ ↦ reserve_tsum fun r₃ ↦ hc r₁ r₂ r₃).trans_eq ?_
  simp only [ENNReal.tsum_mul_left]
  rw [hb s q u ρ hρ, trial_wt m₀ π s q u hρ]

variable (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

/-- **A reserve through a repeated scan on its page**, for a kept bank and an invariant `I n` kept
by every actual call (`n` raised by `3`) and monotone in `n`. -/
theorem scan_repeat_bank {bank : SubState (D × St) → ℝ≥0∞} (hb : Kept m₀ π bank) (q : Base → Ans)
    (bs : List Base) {G : List (Base × HashOutput) → SubState (D × St) → ℝ≥0∞}
    (hG : ∀ tr, Payoff (G tr)) {c k e : ℝ≥0∞} (I : ℕ → SubState (D × St) → Prop)
    (hI : ∀ n s u' (ρ : SubState (D × St)) r₁ r₂ r₃, I n ρ →
      I (n + 3) (t₃ m₀ π false s u' ρ r₁ r₂ r₃))
    (hmono : ∀ n n' (σ : SubState (D × St)), n ≤ n' → I n σ → I n' σ) (n : ℕ)
    (hc : ∀ σ : SubState (D × St), I (n + 3 * bs.length) σ →
      G (grindR hit (yq π inp q) bs) σ ^ (2⁻¹ : ℝ) ≤ reserve (bank σ) (c * wt σ) (wt σ) k e)
    {ρ : SubState (D × St)} (hI₀ : I n ρ) (hρ : DSupp (RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤ reserve (bank ρ) (c * wt ρ) (wt ρ) k e := by
  induction bs generalizing G ρ n with
  | nil => exact hc ρ (by simpa using hI₀)
  | cons b bs ih =>
    show trial m₀ π false (inState (inp b)) (u (inp b)) _ ρ ^ (2⁻¹ : ℝ) ≤ _
    have hE' : DbFree (if hit (yq π inp q b) then Set.univ
        else RepV (S := S) (M := M) π inp hit q bs) := by
      by_cases h : hit (yq π inp q b) = true
      · simp only [h, ↓reduceIte]
        exact fun _ _ _ _ _ ↦ trivial
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact dbFree_repV π inp hit q bs
    refine trial_repeat_bank hb (inState (inp b)) (q b) (u (inp b))
      (payoff_scan_step m₀ π inp u hit b bs hG) (fun r₁ r₂ r₃ ↦ ?_)
      (hρ.mono Set.inter_subset_left)
    have hσI := hI n (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃ hI₀
    have hσD := dsupp_t₃ m₀ π hE' (inState (inp b)) (u (inp b)) (hρ.mono Set.inter_subset_right)
      r₁ r₂ r₃
    change (if hit (yq π inp q b) then G [(b, yq π inp q b)] _ else
      scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, yq π inp q b) :: tr)) _) ^ (2⁻¹ : ℝ) ≤ _
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      have e := hc _ (hmono _ _ _ (by simp only [List.length_cons]; omega) hσI)
      rwa [grindR_yq_cons, h, ite_eq_left rfl] at e
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih (fun tr ↦ hG _) (n + 3) (fun σ' hσ' ↦ ?_) hσI ?_
      · have e := hc σ' (by
          rw [List.length_cons, mul_add, mul_one, ← add_assoc, add_right_comm]
          exact hσ')
        rwa [grindR_yq_cons, ite_eq_right h] at e
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hσD
        exact hσD

end generic

/-! ## The common book state through actual calls -/

variable {n : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : QReg}
  {B : Triple.Registry X Z} {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call}

local notation "St" => Live.State X Z S M

/-- **A read keeps the common book state.** -/
theorem stateJ_qpost (m₀ : Finset S × M) (c : HwRead X Z (Finset S × M)) (r : c.Result)
    {σ : SubState (D × St)} (h : StateJ π p A T y f t B bs L σ) :
    StateJ π p A T y f t B bs L (join (qpost m₀ c σ r)) where
  safe := supp_join (supp_qpost_hw m₀
    (fun a b e hb ↦ by change SafeJ π p A T y f bs a.2.1; rw [e]; exact hb) c r h.safe)
  total := (Qrom.Assembly.Trial.dsupp_noBot_iff _).2 (decNoBot_join
    (decNoBot_qpost m₀ c r ((Qrom.Assembly.Trial.dsupp_noBot_iff _).1 h.total)))
  fixed := DeployTrial.keeps3_frame (SubInstrument.relabel (Equiv.uniqueProd D Unit)) ()
    _ (DeployTrial.keeps3_read m₀ _ t c (rsplit c D) r σ.matrix h.fixed)
  reads := dsupp_join (dsupp_qpost_page m₀ π L c r h.reads)

/-- **An actual call keeps the common book state.** -/
theorem stateJ_t₃ (m₀ : Finset S × M) (s : X × Z) (u : X × Z → M → Option X → M)
    {σ : SubState (D × St)} (h : StateJ π p A T y f t B bs L σ) (r₁ r₂ r₃) :
    StateJ π p A T y f t B bs L (t₃ m₀ π false s u σ r₁ r₂ r₃) := by
  have h₁ : StateJ π p A T y f t B bs L (t₁ m₀ π false s σ r₁) := by
    rw [t₁_false]
    exact stateJ_qpost m₀ (.readK s.1 fun m o ↦ (m.1, keepR m.2 o)) r₁ h
  have h₂ : StateJ π p A T y f t B bs L (t₂ m₀ π false s σ r₁ r₂) := by
    rw [t₂_false]
    exact stateJ_qpost m₀ (.readK' (wv π s r₁).1 fun m o ↦ (m.1, keepR m.2 o)) r₂ h₁
  exact stateJ_qpost m₀ (.readH (cv π s r₁ r₂) fun m o ↦
    (m.1, u ((wv π s r₁).1, cv π s r₁ r₂) m.2 o)) r₃ h₂

/-- **The reserve through the repeated scan of a saved page of user `u`**, on the common book
state with the global saved list, for any kept bank. -/
theorem scan_repeat_bookJ (m₀ : Finset S × M) (us : GraphRuntime.Staged.Mark M)
    {j : Fin n → @Journal p.params} {u : Fin n} {r : @Page p.params} {k : ℕ}
    {ρ : SubState (D × St)} (h : StateJ π p A T y f t B bs L ρ)
    (saved : SavedJ π p A T y f j L) (hr : letI := p.params; r ∈ (j u).pages)
    (hg : GradedJ π p A T y f k ρ)
    {F : List (Base × HashOutput) → SubState (D × St) → ℝ≥0∞} (hF : ∀ tr, Payoff (F tr))
    {bank : SubState (D × St) → ℝ≥0∞} (hb : Kept m₀ π bank) {c κ e : ℝ≥0∞}
    (hc : letI := p.params; ∀ σ : SubState (D × St), StateJ π p A T y f t B bs L σ →
      GradedJ π p A T y f (k + 3 * limit p) σ →
      F r.scan σ ^ (2⁻¹ : ℝ) ≤ reserve (bank σ) (c * wt σ) (wt σ) κ e) :
    (letI := p.params; scanV m₀ π (dinp p (A u) (T u) (y u) f r.msg) us digestLands false
        (window id (base r.word) (limit p)) F ρ) ^ (2⁻¹ : ℝ) ≤
      reserve (bank ρ) (c * wt ρ) (wt ρ) κ e := by
  let _ := p.params
  obtain ⟨a, hscan, hsub⟩ := saved.record u r hr
  set inp := dinp p (A u) (T u) (y u) f r.msg
  set bw := window id (base r.word) (limit p)
  have hpage : DSupp (Set.univ ∩ PageD π (scanCalls π inp digestLands a bw)) ρ.matrix := by
    rw [Set.univ_inter]
    exact h.reads.mono (pageD_mono π hsub)
  have hW : Supp (WFreeL π (scanCalls π inp digestLands a bw)) ρ.matrix := by
    refine QuerySupportedOn.mono h.safe fun x hx c' hc' ↦ ?_
    have hoff := DeployTrial.offW_of_within hx.1 saved.off
    have hc'' := hsub hc'
    exact ⟨hoff.2.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ c.1.1) hc'')),
      hoff.2.2 _ (List.mem_toFinset.mpr
        (List.mem_map_of_mem (f := fun c ↦ (wq π c.1 c.2).1) hc'')),
      hoff.1 _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ cq π c.1 c.2) hc''))⟩
  have hR := (dsupp_repV_of_page π inp digestLands a bw hpage hW).mono Set.inter_subset_right
  refine scan_repeat_bank inp us digestLands hb a bw hF
    (fun k σ ↦ StateJ π p A T y f t B bs L σ ∧ GradedJ π p A T y f k σ)
    (fun k s' u' σ r₁ r₂ r₃ hσ ↦ ⟨stateJ_t₃ m₀ s' u' hσ.1 r₁ r₂ r₃,
      gradedJ_t₃ m₀ false s' u' hσ.2 r₁ r₂ r₃⟩)
    (fun k k' σ hk hσ ↦ ⟨hσ.1, hσ.2.mono hk⟩) k (fun σ hσ ↦ ?_) ⟨h, hg⟩ hR
  rw [← hscan]
  refine hc σ hσ.1 ?_
  have e : bw.length = limit p := Stopped.length_window _ _ _
  rw [← e]
  exact hσ.2

/-! ## The classical side of a repeat -/

/-- **A repeat fits**: the real reply of `u`'s page appended to the tagged log. -/
theorem repeat_fits {j : Fin n → @Journal p.params} {l : Multi.Log n} {mo : Memo (Key n)}
    (h : FitsJ π p A T y t j l mo) {u : Fin n} {r : @Page p.params}
    (hr : letI := p.params; r ∈ (j u).pages) :
    letI := p.params
    FitsJ π p A T y t j (l ++ [(u, r.msg, replyJ p A T y u r)]) mo := by
  let _ := p.params
  exact Fitsₙ.reuse h hr

/-- **A repeat consumes one attempt** of the room, with the same saved list. -/
theorem repeat_room {C c s : ℕ} {ρ : SubState (D × St)}
    (h : RoomJ π p A T y f C c (s + 1) L ρ) : RoomJ π p A T y f C c s L ρ :=
  h.attempt

/-- **A memo hit is a saved page** of the requesting user. -/
theorem repeat_page {j : Fin n → @Journal p.params} {l : Multi.Log n} {mo : Memo (Key n)}
    (h : FitsJ π p A T y t j l mo) {u : Fin n} {m : Req} {w : Word} (hw : mo (u, m) = some w) :
    letI := p.params
    ∃ r ∈ (j u).pages, r.msg = m ∧ r.word = w := by
  let _ := p.params
  exact Fitsₙ.used h hw

theorem three_limit_le_calls : 3 * limit p ≤ Book.calls p 1 := by
  unfold Book.calls
  rw [Nat.mul_one]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- **A repeated scan pays its room** with one attempt: no new saved call, grade raised by the
`3 · limit p` actual reads of the window. -/
theorem RoomJ.repeat_scan {C c s : ℕ} {ρ σ : SubState (D × St)}
    (h : RoomJ π p A T y f C c (s + 1) L ρ)
    (hg : ∀ m, GradedJ π p A T y f m ρ → GradedJ π p A T y f (m + 3 * limit p) σ) :
    RoomJ π p A T y f C c s L σ :=
  h.page (Nat.le_add_right _ _) fun m hm ↦ (hg m hm).mono
    (Nat.add_le_add_left (three_limit_le_calls (p := p)) m)

/-- **A repeat keeps the book valid**: on every state reached by the repeated scan of the saved page
(book state at the same saved list, grade raised by the window reads), with the real reply appended
to the tagged log and one attempt consumed. -/
theorem validJ_repeat {C c s : ℕ} {j : Fin n → @Journal p.params} {l : Multi.Log n}
    {mo : Memo (Key n)} {ρ σ : SubState (D × St)} (hfit : FitsJ π p A T y t j l mo)
    (hs : SavedJ π p A T y f j L) (hroom : RoomJ π p A T y f C c (s + 1) L ρ) {u : Fin n}
    {r : @Page p.params} (hr : letI := p.params; r ∈ (j u).pages)
    (hσ : StateJ π p A T y f t B (@batchesJ n p.params j) L σ)
    (hg : ∀ m, GradedJ π p A T y f m ρ → GradedJ π p A T y f (m + 3 * limit p) σ) :
    letI := p.params
    ValidJ π p A T y f t B C c j (l ++ [(u, r.msg, replyJ p A T y u r)]) mo s σ :=
  ⟨repeat_fits hfit hr, L, hs, hroom.repeat_scan hg, hσ⟩

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
