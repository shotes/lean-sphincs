module

public import Proof.Qrpm.Multi.Saved
public import Proof.Qrpm.Multi.GuardStep
public import Proof.Qrpm.Assembly.BookExtendStep
public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.BookReached

@[expose] public section

/-!
# The common store of all users: grade, room and the book state

One store carries the live databases, the shared hardwired register and the marks of all users.

* **Grade** (`gradeJ`, `GradedJ`): the full grade with the **global** structural exclusions
  `hwHJ`, `hwKJ`, `hwK'J` (unions over users of the scalar exclusion sets). At most `2^104` cells
  each for `n ≤ 2^40` (`card_hwJ_le`), so every user's scalar grade is at most the global grade plus
  `3 · 2^104` (`GradedJ.selected`). Each read raises it by one (`gradedJ_qpost`), a digest call by
  three (`gradedJ_t₃`); join, keep and the ceiling are monotone.
* **Room** (`RoomJ C c s L ρ`): the saved list and `s` further fully exposed signing attempts fit
  `2^87` cells (`pages`; the global page history of `Guards.guardX` is uncut, `RoomJ.guard_saved`),
  and the grade, `c` further physical calls and the exposed paths of `s` attempts fit the ceiling
  `C`. Moves between ceilings (`RoomJ.mono`), drops an attempt (`RoomJ.attempt`), pays one exposed
  attempt by the calls of a new page (`RoomJ.page`).
* **The book state** (`StateJ B bs L ρ`): safe shared register for the installed batches of every
  user, no decompressed `⊥`, `Inv3` on the global static registry `B`, and the page event of the
  global saved list. A guarded projected call adds its call (`StateJ.extend`, `extend_append`); a
  call with an empty answer is zero (`StateJ.none_zero`); the saved list and batch lists move by
  inclusion and membership (`mono_pages`, `batches`).
* **Validity** (`ValidJ`): fits of every journal against the tagged log and memo, and one saved
  list with room and the book state at the installed batches of every user (`batchesJ`).
* **Entry** (`stateJ_start`, `roomJ_start`, `validJ_start`): the label-level conditions after the
  setup of all users (`initJ`), with every saved list, journal and log empty.
* `window_offJ`: on a safe register, a free `k` cell at a digest input of user `u` is off the frozen
  `k` rows of **every** user (setup installs all multi-block first rows; a hidden one-block row is
  apart from every `H_msg` input).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm Paths Core Load Spec Private Stopped StaticWave StaticWave.Cut
  GraphSigner QuantumBridge Security Keyed Shared GraphRuntime.Staged GraphRuntime.Staged.Pruning
  _root_.Quantum _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid FullPrior
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal Kronecker

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-! ## The global grade -/

/-- The structural `h` cells of all users. -/
noncomputable def hwHJ : Finset Z :=
  letI := p.params
  Finset.univ.biUnion fun i ↦ hwH (material p (A i) (T i)) π (keys f).1 (keys f).2 (y i)

/-- The structural entering rates of all users. -/
noncomputable def hwKJ : Finset X :=
  letI := p.params
  Finset.univ.biUnion fun i ↦ hwK (material p (A i) (T i)) (y i)

/-- The structural middle rates of all users. -/
noncomputable def hwK'J : Finset X :=
  letI := p.params
  Finset.univ.biUnion fun i ↦ hwK' (material p (A i) (T i)) π (keys f).1 (keys f).2 (y i)

/-- **The global grade**: every live cell, and the hardwired cells off the structural forest. -/
noncomputable def gradeJ {N : Type} (s : HwReg X Z N) : ℕ :=
  fullGrade (hwHJ π p A T y f) (hwKJ p A T y) (hwK'J π p A T y f) s

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- Global grade support. -/
def GradedJ (m : ℕ) {B : Type} [Fintype B] (σ : SubState (B × Live.State X Z S M)) : Prop :=
  QuerySupportedOn (fun a ↦ gradeJ π p A T y f a.2) (Set.Iic m) σ.matrix

variable {π p A T y f}

private theorem card_biUnion_rounds {α : Type} [DecidableEq α] (g : Fin n → @Round p.params → α)
    (hn : n ≤ 2^40) : (Finset.univ.biUnion fun i ↦ Finset.univ.image (g i)).card ≤ 2^104 := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦
    Finset.card_image_le.trans (Finset.card_univ.trans_le (card_round_le p))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hn).trans_eq (by norm_num)

/-- **At most `2^104` global structural cells per channel.** -/
theorem card_hwJ_le (hn : n ≤ 2^40) :
    (hwHJ π p A T y f).card ≤ 2^104 ∧ (hwKJ p A T y).card ≤ 2^104 ∧
      (hwK'J π p A T y f).card ≤ 2^104 := by
  let _ := p.params
  exact ⟨card_biUnion_rounds _ hn, card_biUnion_rounds _ hn, card_biUnion_rounds _ hn⟩

/-- **The selected user's scalar grade** is at most the global grade plus the forest. -/
theorem GradedJ.selected (hn : n ≤ 2^40) (i : Fin n) {m : ℕ} {D : QReg}
    {σ : SubState (D × Live.State X Z S M)} (h : GradedJ π p A T y f m σ) :
    Trial.Graded π p (material p (A i) (T i)) (y i) f (m + 3 * 2^104) σ := by
  obtain ⟨h1, h2, h3⟩ := card_hwJ_le (π := π) (A := A) (T := T) (y := y) (f := f) hn
  exact Trial.graded_mono π p _ _ f (by omega) (Guards.selected_grade π p A T y f i h)

theorem GradedJ.mono {m m' : ℕ} {B : Type} [Fintype B] {σ : SubState (B × Live.State X Z S M)}
    (h : GradedJ π p A T y f m σ) (hm : m ≤ m') : GradedJ π p A T y f m' σ :=
  QuerySupportedOn.mono h (Set.Iic_subset_Iic.mpr hm)

section calls

variable (m₀ : Finset S × M) {D : QReg}

local notation "St" => Live.State X Z S M

theorem gradedJ_qpost (c : HwRead X Z (Finset S × M)) (r : c.Result) {m : ℕ}
    {σ : SubState (D × St)} (h : GradedJ π p A T y f m σ) :
    GradedJ π p A T y f (m + 1) (Trial.qpost m₀ c σ r) :=
  Prior.Growth.query (FullPrior.growth (hwHJ π p A T y f) (hwKJ p A T y) (hwK'J π p A T y f) m₀)
    (Trial.rport c) D (Trial.rsplit c D) r h

theorem gradedJ_keep (G : Set St) {m : ℕ} {τ : SubState ((Unit × D) × St)}
    (h : GradedJ π p A T y f m τ) : GradedJ π p A T y f m (Trial.keep G τ) := by
  have h' := (retain_supp {a | a.2 ∈ G} h).imp (q' := Prod.snd)
    (S' := {s | gradeJ π p A T y f s ∈ Set.Iic m}) fun _ h ↦ h
  exact (Trial.supp_join h').imp fun _ h ↦ h

theorem gradedJ_join {m : ℕ} {τ : SubState ((Unit × D) × St)} (h : GradedJ π p A T y f m τ) :
    GradedJ π p A T y f m (Trial.join τ) := by
  have h' := h.imp (q' := Prod.snd) (S' := {s | gradeJ π p A T y f s ∈ Set.Iic m}) fun _ h ↦ h
  exact (Trial.supp_join h').imp fun _ h ↦ h

/-- **A digest call raises the global grade by three**, guarded or not. -/
theorem gradedJ_t₃ (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M) {m : ℕ}
    {ρ : SubState (D × St)} (h : GradedJ π p A T y f m ρ) (r₁ r₂ r₃) :
    GradedJ π p A T y f (m + 3) (Trial.t₃ m₀ π pr s u ρ r₁ r₂ r₃) := by
  have h₁ := gradedJ_keep (Trial.guard pr {t | Live.Fresh true (Trial.wv π s r₁).1 t})
    (gradedJ_qpost m₀ (liftRead (.readK s.1 keepR)) r₁ h)
  have h₂ := gradedJ_keep (Trial.guard pr {t | FreshH (Trial.cv π s r₁ r₂) t})
    (gradedJ_qpost m₀ (liftRead (.readK' (Trial.wv π s r₁).1 keepR)) r₂ h₁)
  exact gradedJ_join (gradedJ_qpost m₀
    (liftRead (.readH (Trial.cv π s r₁ r₂) (u ((Trial.wv π s r₁).1, Trial.cv π s r₁ r₂))))
    r₃ h₂)

end calls

/-! ## Room -/

variable (π p A T y f) in
/-- **Room** under the ceiling `C` for `c` further physical calls and `s` further fully exposed
signing attempts, with the global saved list `L`. -/
structure RoomJ (C c s : ℕ) (L : List Trial.Call) {D : QReg}
    (ρ : SubState (D × Live.State X Z S M)) : Prop where
  pages : L.length + s * limit p ≤ 2^87
  space : ∃ m : ℕ, m + c + Book.calls p s ≤ C ∧ GradedJ π p A T y f m ρ

section room

variable {D : QReg} {C C' c c' s : ℕ} {L L' : List Trial.Call} {ρ σ : SubState (D × Live.State X Z S M)}

theorem RoomJ.mono (h : RoomJ π p A T y f C c s L ρ) (hC : C + c' ≤ C' + c) :
    RoomJ π p A T y f C' c' s L ρ := by
  obtain ⟨hl, m, hm, hg⟩ := h
  exact ⟨hl, m, by omega, hg⟩

theorem calls_succ (s : ℕ) : Book.calls p (s + 1) = Book.calls p s + Book.calls p 1 := by
  unfold Book.calls
  rw [Nat.mul_succ, Nat.mul_one]

/-- A remaining attempt may be dropped (a repeat consumes its budget without a page). -/
theorem RoomJ.attempt (h : RoomJ π p A T y f C c (s + 1) L ρ) : RoomJ π p A T y f C c s L ρ := by
  obtain ⟨hl, m, hm, hg⟩ := h
  rw [calls_succ] at hm
  exact ⟨le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ s)) _) hl, m,
    by omega, hg⟩

/-- **A fresh attempt pays its exposed path**: at most `limit p` new saved calls and grade raised
by at most the calls of one attempt. -/
theorem RoomJ.page (h : RoomJ π p A T y f C c (s + 1) L ρ) (hL : L'.length ≤ L.length + limit p)
    (hg : ∀ m, GradedJ π p A T y f m ρ → GradedJ π p A T y f (m + Book.calls p 1) σ) :
    RoomJ π p A T y f C c s L' σ := by
  obtain ⟨hl, m, hm, hgm⟩ := h
  rw [calls_succ] at hm
  refine ⟨?_, m + Book.calls p 1, by omega, hg m hgm⟩
  rw [Nat.succ_mul] at hl
  omega

/-- **The global page history is uncut** under the room. -/
theorem RoomJ.guard_saved (h : RoomJ π p A T y f C c s L ρ) :
    (Trial.pageReg π L).2.2 ⊆ Guards.guardX π p A T y f t (Book.initialHist π L) ∧
      (Trial.pageReg π L).1 ⊆ Guards.guardZ π p A T y f t (Book.initialHist π L) :=
  Guards.guard_saved π p A T y f t (le_trans (Nat.le_add_right _ _) h.pages)

/-- The selected user's scalar grade under the room. -/
theorem RoomJ.selected (h : RoomJ π p A T y f C c s L ρ) (hn : n ≤ 2^40) (i : Fin n) :
    ∃ m, m + c + Book.calls p s ≤ C ∧
      Trial.Graded π p (material p (A i) (T i)) (y i) f (m + 3 * 2^104) ρ :=
  let ⟨m, hm, hg⟩ := h.space; ⟨m, hm, hg.selected hn i⟩

end room

/-! ## The book state -/

variable (π p A T y f) in
/-- **The book state of the common store**: safe shared register for the installed batches `bs` of
every user, no decompressed `⊥`, `Inv3` on the global static registry `B`, and the event of the
global saved list. -/
structure StateJ (B : Triple.Registry X Z) (bs : Fin n → List (@Batch p.params))
    (L : List Trial.Call) {D : QReg} (ρ : SubState (D × Live.State X Z S M)) : Prop where
  safe : Supp {s | SafeJ π p A T y f bs s.2.1} ρ.matrix
  total : DSupp {s | NoBotDb s.1} ρ.matrix
  fixed : DeployTrial.Inv3 B t ρ.matrix
  reads : DSupp (Trial.PageD π L) ρ.matrix

variable {t}

section state

variable {B : Triple.Registry X Z} {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call}
  {D : QReg} {ρ : SubState (D × Live.State X Z S M)}

/-- **A guarded projected call adds its call** to the saved list. -/
theorem StateJ.extend (h : StateJ π p A T y f t B bs L ρ) (m₀ : Finset S × M) (s : X × Z)
    (u : X × Z → M → Option X → M) (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset S × M)
    (hf : Supp {a : Live.State X Z S M | Live.Fresh false s.1 a} ρ.matrix)
    (hx : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ B.2.2) (hc : Trial.cq π s (z₁, z₂, x₀) ∉ B.1)
    (hxL : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (Trial.pageReg π L).2.2)
    (hcL : Trial.cq π s (z₁, z₂, x₀) ∉ (Trial.pageReg π L).1) :
    StateJ π p A T y f t B bs ((s, (z₁, z₂, x₀)) :: L)
      (Trial.t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)) where
  safe := Trial.supp_t₃_hw m₀ π (fun a b e hb ↦ by
    change SafeJ π p A T y f bs a.2.1; rw [e]; exact hb) true s u h.safe _ _ _
  total := Trial.dsupp_t₃_noBot m₀ π true s u h.total _ _ _
  fixed := Trial.inv3_t₃ m₀ π s u h.fixed _ _ _ hx hc
  reads := Trial.dsupp_t₃_page_cons m₀ π L s u z₁ z₂ x₀ m₁ m₂ m₃ h.reads hf hxL hcL

theorem StateJ.mono_pages (h : StateJ π p A T y f t B bs L ρ) {L' : List Trial.Call}
    (hL : ∀ c ∈ L', c ∈ L) : StateJ π p A T y f t B bs L' ρ :=
  ⟨h.safe, h.total, h.fixed, h.reads.mono (Trial.pageD_mono π hL)⟩

/-- **A guarded projected call appends its call** to the saved list. -/
theorem StateJ.extend_append (h : StateJ π p A T y f t B bs L ρ) (m₀ : Finset S × M) (s : X × Z)
    (u : X × Z → M → Option X → M) (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset S × M)
    (hf : Supp {a : Live.State X Z S M | Live.Fresh false s.1 a} ρ.matrix)
    (hx : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ B.2.2) (hc : Trial.cq π s (z₁, z₂, x₀) ∉ B.1)
    (hxL : (Trial.wq π s (z₁, z₂, x₀)).1 ∉ (Trial.pageReg π L).2.2)
    (hcL : Trial.cq π s (z₁, z₂, x₀) ∉ (Trial.pageReg π L).1) :
    StateJ π p A T y f t B bs (L ++ [(s, (z₁, z₂, x₀))])
      (Trial.t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)) :=
  (h.extend m₀ s u z₁ z₂ x₀ m₁ m₂ m₃ hf hx hc hxL hcL).mono_pages fun c hc ↦ by
    rcases List.mem_append.1 hc with hc | hc
    · exact List.mem_cons_of_mem _ hc
    · rw [List.mem_singleton.1 hc]; exact List.mem_cons_self

/-- **On a book state, every branch of a call with an empty answer is zero.** -/
theorem StateJ.none_zero (h : StateJ π p A T y f t B bs L ρ) (m₀ : Finset S × M) (pr : Bool)
    (s : X × Z) (u : X × Z → M → Option X → M) (r₁ r₂ : Option Z × (Finset S × M))
    (r₃ : Option X × (Finset S × M)) (hn : r₁.1 = none ∨ r₂.1 = none ∨ r₃.1 = none) :
    (Trial.t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix = 0 :=
  Trial.t₃_none_zero_noBot m₀ π pr s u h.total r₁ r₂ r₃ hn

/-- **The book state depends on the batch lists only through their membership.** -/
theorem StateJ.batches (h : StateJ π p A T y f t B bs L ρ) {bs' : Fin n → List (@Batch p.params)}
    (he : ∀ i g, g ∈ bs i ↔ g ∈ bs' i) : StateJ π p A T y f t B bs' L ρ :=
  ⟨QuerySupportedOn.mono h.safe fun _ hs ↦ SafeJ.batches hs he, h.total, h.fixed, h.reads⟩

/-- **A free `k` cell at a digest input of `u` is off the frozen `k` rows of every user**, on a
safe register (which holds every user's setup programs). -/
theorem frozen_k_freeJ {W : Hw X Z} (hW : SafeJ π p A T y f bs W) (hnone : ∀ i, none ∈ bs i)
    (v u : Fin n) (m : Req) (b : Base)
    (hfree : W.2.1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none) :
    (Deploy.full π p (A v) (T v) (y v) f).2.1
      (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none := by
  let _ := p.params
  by_contra hne
  obtain ⟨r, hr⟩ := (Joint.frozen_k_isSome (material p (A v) (T v)) π (y v) f _).1
    (Option.ne_none_iff_isSome.mp hne)
  by_cases hrow : r.1.1 ∈ pathRows none
  · have hp := hW.2.1 v none (hnone v) _ (Book.roundProgs_mem_batch π (material p (A v) (T v))
      (y v) f r hrow _ List.mem_cons_self)
    change W.2.1 (entr (material p (A v) (T v)) π (keys f).1 (keys f).2 (y v) r.1.1
      r.1.2.val).1 = _ at hp
    rw [entr_fst, ← xp, hr, hfree] at hp
    cases hp
  · have h1 := hidden_single_block hrow
    have h0 : r.1.2.val = 0 := by have := r.2; omega
    apply cell_head_ne_hmsg (material p (A v) (T v)).P (material p (A u) (T u)).P
      (material p (A v) (T v)).ots (material p (A v) (T v)).fts h1
      (lab (material p (A v) (T v)) (y v)) (Trial.pdata p (A u) (T u) (y u) f).root
      (decMessage m) (toRand b)
    rw [head_blocks, head_blocks]
    congr 1
    rw [← xp_first (material p (A v) (T v)) (y v) r h0, hr]
    have hin : Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b) =
        firstState Keccak.padFirst (Trial.dinp p (A u) (T u) (y u) f m b).val := rfl
    rw [hin, firstState_eq]
    rfl

/-- **The digest window of `u` is off the shared frozen `k` rows** on a nonzero book state whose
window cells are fresh. -/
theorem StateJ.window_off (h : StateJ π p A T y f t B bs L ρ) (hnone : ∀ i, none ∈ bs i)
    (u : Fin n) (m : Req) (bs₀ : List Base)
    (hf : QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) (T u) (y u) f m) bs₀)) ρ.matrix)
    (hw : wt ρ ≠ 0) (b : Base) (hb : b ∈ bs₀) :
    (fullJ π p A T y f).2.1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none := by
  obtain ⟨a, ha⟩ := Book.exists_diag_ne_zero hw
  have hk := (hf a a ha).1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1
    (List.mem_map_of_mem hb)
  have hs := (h.safe a a ha).1
  simp only [fullJ]
  rw [ite_eq_right_iff]
  rintro ⟨v, hv⟩
  rw [frozen_k_freeJ hs hnone v u m b hk.2] at hv
  cases hv

end state

/-! ## Validity -/

variable (π p A T y f t) in
/-- **A valid book of the common store** under the ceiling `C`, with `c` further physical calls and
`s` further attempts. -/
structure ValidJ (B : Triple.Registry X Z) (C c : ℕ) (j : Fin n → @Journal p.params)
    (l : Multi.Log n) (mo : Memo (Key n)) (s : ℕ) {D : QReg}
    (ρ : SubState (D × Live.State X Z S M)) : Prop where
  fits : FitsJ π p A T y t j l mo
  live : ∃ L : List Trial.Call, SavedJ π p A T y f j L ∧ RoomJ π p A T y f C c s L ρ ∧
    StateJ π p A T y f t B (@batchesJ n p.params j) L ρ

/-! ## Entry -/

section entry

variable {B : Triple.Registry X Z} {D : QReg} {ρ : SubState (D × Live.State X Z S M)}

/-- **The book state after the setup of all users**: on states whose register is `initJ`, fixed by
the triple sector of a static registry off the shared register, with no decompressed `⊥`. -/
theorem stateJ_start (hi : Function.Injective (capJ π p A T y f))
    (hB : DeployTrial.OffW B (fullJ π p A T y f))
    (hW : Supp {s : Live.State X Z S M | s.2.1 = initJ π p A T y f} ρ.matrix)
    (hsec : MatrixMap.conj ((1 : Matrix D D ℂ) ⊗ₖ
      hwDecProj (Triple.secSet3 (Finset S × M) B t)) ρ.matrix = ρ.matrix)
    (htot : DSupp {s : Live.State X Z S M | NoBotDb s.1} ρ.matrix) :
    StateJ π p A T y f t B (fun _ ↦ [none]) [] ρ where
  safe := hW.imp fun s hs ↦ by
    change SafeJ π p A T y f _ s.2.2.1
    rw [show s.2.2.1 = initJ π p A T y f from hs]
    exact safeJ_initJ hi
  total := htot
  fixed := ⟨hsec, hW.imp fun s hs ↦ by
    change DeployTrial.OffW B s.2.2.1
    rw [show s.2.2.1 = initJ π p A T y f from hs]
    exact (safeJ_initJ hi).offW hB⟩
  reads := fun _ _ _ ↦ ⟨fun _ hc ↦ absurd hc List.not_mem_nil, fun _ hc ↦ absurd hc List.not_mem_nil⟩

/-- At most `2^67` signing attempts expose at most `2^87` cells. -/
theorem pages_start {s : ℕ} (hs : s ≤ 2^67) : s * limit p ≤ 2^87 := by
  have hp : limit p ≤ 2^20 := by cases p <;> decide
  exact (Nat.mul_le_mul hs hp).trans_eq (by norm_num)

/-- The calls of `s ≤ 2^67` exposed attempts fit `2^90`. -/
theorem calls_le {s : ℕ} (hs : s ≤ 2^67) : Book.calls p s ≤ 2^90 := by
  have h1 : Book.calls p 1 ≤ 2^23 := by cases p <;> decide
  have e : Book.calls p s = Book.calls p 1 * s := by unfold Book.calls; ring
  rw [e]
  exact (Nat.mul_le_mul h1 hs).trans_eq (by norm_num)

/-- **The room after setup**: entry grade `m`, `c` further calls and `s` attempts. -/
theorem roomJ_start {C c s m : ℕ} (hg : GradedJ π p A T y f m ρ) (hC : m + c + Book.calls p s ≤ C)
    (hs : s * limit p ≤ 2^87) : RoomJ π p A T y f C c s [] ρ :=
  ⟨by rw [List.length_nil, Nat.zero_add]; exact hs, m, hC, hg⟩

/-- **The global ceiling after setup**: entry grade `≤ 2^92`, at most `6 · 2^151` physical calls,
and `s ≤ 2^67` attempts fit `2^155`. -/
theorem room_arithJ {m c s : ℕ} (hm : m ≤ 2^92) (hc : c ≤ 6 * 2^151) (hs : s ≤ 2^67) :
    m + c + Book.calls p s ≤ 2^155 := by
  have := calls_le (p := p) hs
  omega

/-- **The valid book after setup**, every journal, the log and the memo empty. -/
theorem validJ_start (hi : Function.Injective (capJ π p A T y f))
    (hB : DeployTrial.OffW B (fullJ π p A T y f)) {C c s m : ℕ}
    (hW : Supp {s : Live.State X Z S M | s.2.1 = initJ π p A T y f} ρ.matrix)
    (hsec : MatrixMap.conj ((1 : Matrix D D ℂ) ⊗ₖ
      hwDecProj (Triple.secSet3 (Finset S × M) B t)) ρ.matrix = ρ.matrix)
    (htot : DSupp {s : Live.State X Z S M | NoBotDb s.1} ρ.matrix)
    (hg : GradedJ π p A T y f m ρ) (hC : m + c + Book.calls p s ≤ C) (hs : s * limit p ≤ 2^87) :
    ValidJ π p A T y f t B C c (fun _ ↦ @Journal.start p.params) [] (fun _ ↦ none) s ρ :=
  ⟨fitsJ_start, [], savedJ_start, roomJ_start hg hC hs,
    (stateJ_start hi hB hW hsec htot).batches fun _ _ ↦ Iff.rfl⟩

end entry

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
