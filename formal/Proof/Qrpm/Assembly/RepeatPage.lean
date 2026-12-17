module

public import Proof.Qrpm.Assembly.RepeatScan
public import Proof.Quantum.StaticWave.Triple

@[expose] public section

/-!
# Pages of digest calls in the decompressed basis, and their persistence

A page is a list of calls `(s, q)` (input state, answers of the reads of `k`, `k'`, `h`). Its event
`PageD π L` reads the database only (no hardwired cell): every `k` input cell, `k'` intermediate
cell and `h` capacity cell holds its answer. It looks only at the registry `pageReg π L`.

* **Persistence** (`dsupp_post_page`, `dsupp_qpost_page`, `dsupp_retain_page`, `dsupp_run_page`,
  `dsupp_frame`): every call off the registry (sponge/direct calls, every read, records,
  programs of other cells), every local operation, the `retain` of every set invariant under the
  registry (in particular a clear projection on the clean branch: `dsupp_clear_page`), and every
  zero-charge run keep `DSupp (PageD π L)`.
* **Calls**: the actual call keeps every page (`dsupp_trial_page`); the projected call keeps every
  page whose `k'` and `h` cells avoid its new `k'` and `h` cells (`dsupp_trial_proj_page`), and
  **adds its own call** at its outcomes (`dsupp_trial_proj_new`), from the input `k` cell not
  hardwired.
* **Bridge to the repeated scan**: with the page cells not hardwired, the page of the visited calls
  of a scan gives `RepV` (`dsupp_repV_of_page`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree dsupp_frame ecut_eq_iff
  dsupp_inter_iff dsupp_iff_supp supp_retain_of)
open scoped Kronecker ENNReal

/-! ## Decompressed events on a registry -/

section generic

variable {X₀ Z₀ S M : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]
  [Nonempty X₀] [Nonempty Z₀] (m₀ : Finset S × M)

/-- **A call off the registry of a decompressed event keeps its support.** -/
theorem dsupp_post_off3 (E : Set (HwReg X₀ Z₀ (Finset S × M))) [DecidablePred (· ∈ E)]
    {B : Triple.Registry X₀ Z₀} {F : DbReg X₀ Z₀ → Prop} (hF : Triple.On B F)
    (hE : ∀ s, s ∈ E ↔ F s.1) {i : (recHwSpec X₀ Z₀ S M).Port}
    (hi : Triple.OffTriple (Finset S × M) B i) {A E' : QReg}
    (ℓ : A ≃ (recHwSpec X₀ Z₀ S M).In i × E') (r : (recHwSpec X₀ Z₀ S M).Result i)
    {ρ : SubState (A × HwReg X₀ Z₀ (Finset S × M))} (hρ : DSupp E ρ.matrix) :
    DSupp E (((runtimeR (X := X₀) (Z := Z₀) m₀).queryStep i E' ℓ).post ρ r).matrix := by
  rw [← ecut_eq_iff] at hρ
  refine (ecut_eq_iff E _).mp ?_
  rw [← Triple.runtimeR_post_ecut3 m₀ E hF hE hi E' ℓ r ρ, hρ]

/-- **A read keeps every decompressed database event.** -/
theorem dsupp_qpost3 (E : Set (HwReg X₀ Z₀ (Finset S × M))) [DecidablePred (· ∈ E)]
    {B : Triple.Registry X₀ Z₀} {F : DbReg X₀ Z₀ → Prop} (hF : Triple.On B F)
    (hE : ∀ s, s ∈ E ↔ F s.1) (c : HwRead X₀ Z₀ (Finset S × M)) (r : c.Result) {A : QReg}
    {σ : SubState (A × HwReg X₀ Z₀ (Finset S × M))} (hσ : DSupp E σ.matrix) :
    DSupp E (qpost m₀ c σ r).matrix :=
  dsupp_post_off3 m₀ E hF hE (i := rport c) trivial (rsplit c A) r hσ

/-- **The `retain` of a set invariant under the registry keeps the event.** -/
theorem dsupp_retain3 {N : Type} [Fintype N] [DecidableEq N] (E : Set (HwReg X₀ Z₀ (Finset S × M)))
    [DecidablePred (· ∈ E)] {B : Triple.Registry X₀ Z₀} {F : DbReg X₀ Z₀ → Prop}
    (hF : Triple.On B F) (hE : ∀ s, s ∈ E ↔ F s.1) {G : Set (N × HwReg X₀ Z₀ (Finset S × M))}
    (hG : Triple.Invariant B G) {ρ : SubState (N × HwReg X₀ Z₀ (Finset S × M))}
    (hρ : DSupp E ρ.matrix) : DSupp E (Cut.retain G ρ).matrix := by
  rw [← ecut_eq_iff] at hρ ⊢
  rw [← Triple.retain_ecut3 E hF hE hG ρ, hρ]

/-- **A zero-charge run keeps the event**, if every port of zero charge is off the registry. -/
theorem dsupp_run3 (E : Set (HwReg X₀ Z₀ (Finset S × M))) [DecidablePred (· ∈ E)]
    {B : Triple.Registry X₀ Z₀} {F : DbReg X₀ Z₀ → Prop} (hF : Triple.On B F)
    (hE : ∀ s, s ∈ E ↔ F s.1) (κ : (recHwSpec X₀ Z₀ S M).Port → ℕ)
    (hκ : ∀ i, κ i = 0 → Triple.OffTriple (Finset S × M) B i) {A C : QReg} {β : Type}
    (x : QComp (recHwSpec X₀ Z₀ S M) A C β) (hx : IPFunctor.IFreeM.IsChargeBound x (portCharge κ) 0)
    (a : β) {ρ : SubState (A × HwReg X₀ Z₀ (Finset S × M))} (hρ : DSupp E ρ.matrix) :
    DSupp E (((runtimeR (X := X₀) (Z := Z₀) m₀).run₂ .instruments x).post ρ a).matrix := by
  rw [← ecut_eq_iff] at hρ
  refine (ecut_eq_iff E _).mp ?_
  rw [← Triple.preserves_run₂_ecut3 m₀ κ hκ E hF hE x hx a ρ, hρ]

end generic

/-! ## Pages -/

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-- A recorded call: its input state and the answers of its three reads. -/
abbrev Call := (X × Z) × Ans

/-- The database event of one call: its three physical read cells hold its answers. -/
def FixD (c : Call) (D : DbReg X Z) : Prop :=
  D.2.1 c.1.1 = some c.2.1 ∧ D.2.2 (wq π c.1 c.2).1 = some c.2.2.1 ∧
    D.1 (cq π c.1 c.2) = some c.2.2.2

/-- The database event of a page. -/
def PageEv (L : List Call) (D : DbReg X Z) : Prop := ∀ c ∈ L, FixD π c D

/-- The physical read cells of a page: `h` capacity cells, `k` input cells, `k'` cells. -/
noncomputable def pageReg (L : List Call) : Triple.Registry X Z :=
  ((L.map fun c ↦ cq π c.1 c.2).toFinset, (L.map fun c ↦ c.1.1).toFinset,
    (L.map fun c ↦ (wq π c.1 c.2).1).toFinset)

/-- **The page** in the decompressed basis, on the databases only. -/
def PageD (L : List Call) : Set St := {s | PageEv π L s.1}

noncomputable instance (L : List Call) : DecidablePred (· ∈ PageD (S := S) (M := M) π L) :=
  Classical.decPred _

theorem on_pageEv (L : List Call) : Triple.On (pageReg π L) (PageEv π L) := by
  intro D D' h₁ h₂ h₃
  refine forall₂_congr fun c hc ↦ ?_
  unfold FixD
  rw [h₂ _ (List.mem_toFinset.mpr (List.mem_map_of_mem hc)),
    h₃ _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ (wq π c.1 c.2).1) hc)),
    h₁ _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun c ↦ cq π c.1 c.2) hc))]

theorem pageD_cons (c : Call) (L : List Call) :
    PageD (S := S) (M := M) π (c :: L) = PageD π L ∩ {s | FixD π c s.1} := by
  ext s
  simp only [PageD, PageEv, Set.mem_ofPred_eq, Set.mem_inter_iff, List.mem_cons, forall_eq_or_imp]
  exact and_comm

theorem dbFree_pageD (L : List Call) : DbFree (PageD (S := S) (M := M) π L) :=
  fun s s' hs h1 _ ↦ by change PageEv π L s'.1; rw [h1]; exact hs

/-! ## Persistence of a page -/

/-- Every call off the page registry keeps the page. -/
theorem dsupp_post_page (L : List Call) {i : (recHwSpec X Z S M).Port}
    (hi : Triple.OffTriple (Finset S × M) (pageReg π L) i) {E' : QReg}
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    {ρ : SubState (A × St)} (hρ : DSupp (PageD π L) ρ.matrix) :
    DSupp (PageD π L) (((runtimeR (X := X) (Z := Z) m₀).queryStep i E' ℓ).post ρ r).matrix :=
  dsupp_post_off3 m₀ (PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) hi ℓ r hρ

/-- Every read keeps the page. -/
theorem dsupp_qpost_page (L : List Call) (c : HwRead X Z (Finset S × M)) (r : c.Result)
    {σ : SubState (A × St)} (hσ : DSupp (PageD π L) σ.matrix) :
    DSupp (PageD π L) (qpost m₀ c σ r).matrix :=
  dsupp_qpost3 m₀ (PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) c r hσ

/-- The `retain` of every set invariant under the page registry keeps the page. -/
theorem dsupp_retain_page {N : Type} [Fintype N] [DecidableEq N] (L : List Call)
    {G : Set (N × St)} (hG : Triple.Invariant (pageReg π L) G) {ρ : SubState (N × St)}
    (hρ : DSupp (PageD π L) ρ.matrix) : DSupp (PageD π L) (Cut.retain G ρ).matrix :=
  dsupp_retain3 (PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) hG hρ

/-- Every zero-charge run, whose zero-charge ports do not program the page cells, keeps the page. -/
theorem dsupp_run_page (L : List Call) (κ : (recHwSpec X Z S M).Port → ℕ)
    (hκ : ∀ i, κ i = 0 → Triple.OffTriple (Finset S × M) (pageReg π L) i) {C : QReg} {β : Type}
    (x : QComp (recHwSpec X Z S M) A C β) (hx : IPFunctor.IFreeM.IsChargeBound x (portCharge κ) 0)
    (a : β) {ρ : SubState (A × St)} (hρ : DSupp (PageD π L) ρ.matrix) :
    DSupp (PageD π L) (((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments x).post ρ a).matrix :=
  dsupp_run3 m₀ (PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) κ hκ x hx a hρ

/-- **A clear projection on the clean branch keeps the page**: `Clean` is any hypothesis making the
clear set invariant under the page registry (the clear tests no visited physical cell). -/
theorem dsupp_clear_page (L : List Call) {G : Set (A × St)}
    (hG : Triple.Invariant (pageReg π L) G) {ρ : SubState (A × St)}
    (hρ : DSupp (PageD π L) ρ.matrix) : DSupp (PageD π L) (Cut.retain G ρ).matrix :=
  dsupp_retain_page π L hG hρ

/-! ## The guards of the projected call -/

theorem invariant_freshK' {N : Type} {B : Triple.Registry X Z} {x : X} (hx : x ∉ B.2.2) :
    Triple.Invariant B {a : N × St | a.2 ∈ {t : St | Fresh true x t}} := by
  rintro ⟨n, s⟩ ⟨n', s'⟩ ⟨-, -, -, h₃, h₄⟩
  simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte]
  rw [h₃ x hx, h₄]

theorem invariant_freshH {N : Type} {B : Triple.Registry X Z} {z : Z} (hz : z ∉ B.1) :
    Triple.Invariant B {a : N × St | a.2 ∈ {t : St | FreshH z t}} := by
  rintro ⟨n, s⟩ ⟨n', s'⟩ ⟨-, h₁, -, -, h₄⟩
  simp only [Set.mem_ofPred_eq, FreshH]
  rw [h₁ z hz, h₄]

theorem dsupp_keep {E : Set St} [DecidablePred (· ∈ E)] {B : Triple.Registry X Z}
    {F : DbReg X Z → Prop} (hF : Triple.On B F) (hE : ∀ s, s ∈ E ↔ F s.1) {G : Set St}
    (hG : Triple.Invariant B {a : (Unit × A) × St | a.2 ∈ G}) {τ : SubState ((Unit × A) × St)}
    (hτ : DSupp E τ.matrix) : DSupp E (keep G τ).matrix :=
  dsupp_join (dsupp_retain3 E hF hE hG hτ)

/-! ## The actual and the projected call keep a page -/

/-- **The actual call keeps every page.** -/
theorem dsupp_trial_page (L : List Call) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (hρ : DSupp (PageD π L) ρ.matrix) (r₁ r₂ r₃) :
    DSupp (PageD π L) (t₃ m₀ π false s u ρ r₁ r₂ r₃).matrix := by
  have h₁ : DSupp (PageD π L) (t₁ m₀ π false s ρ r₁).matrix := by
    rw [t₁_false]
    exact dsupp_join (dsupp_qpost_page m₀ π L (.readK s.1 fun m o ↦ (m.1, keepR m.2 o)) r₁ hρ)
  have h₂ : DSupp (PageD π L) (t₂ m₀ π false s ρ r₁ r₂).matrix := by
    rw [t₂_false]
    exact dsupp_join (dsupp_qpost_page m₀ π L (.readK' (wv π s r₁).1 fun m o ↦ (m.1, keepR m.2 o)) r₂ h₁)
  exact dsupp_join (dsupp_qpost_page m₀ π L (.readH (cv π s r₁ r₂) fun m o ↦ (m.1, u ((wv π s r₁).1, cv π s r₁ r₂) m.2 o)) r₃ h₂)

/-- **The projected call keeps every page whose `k'` and `h` cells avoid its new cells.** -/
theorem dsupp_trial_proj_page (L : List Call) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (hρ : DSupp (PageD π L) ρ.matrix) (r₁ r₂ r₃)
    (hk' : (wv π s r₁).1 ∉ (pageReg π L).2.2) (hh : cv π s r₁ r₂ ∉ (pageReg π L).1) :
    DSupp (PageD π L) (t₃ m₀ π true s u ρ r₁ r₂ r₃).matrix := by
  have h₁ : DSupp (PageD π L) (t₁ m₀ π true s ρ r₁).matrix := by
    unfold t₁
    simp only [guard, ↓reduceIte]
    exact dsupp_keep (E := PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) (invariant_freshK' hk')
      (dsupp_qpost_page m₀ π L (.readK s.1 fun m o ↦ (m.1, keepR m.2 o)) r₁ hρ)
  have h₂ : DSupp (PageD π L) (t₂ m₀ π true s ρ r₁ r₂).matrix := by
    unfold t₂
    simp only [guard, ↓reduceIte]
    exact dsupp_keep (E := PageD π L) (on_pageEv π L) (fun _ ↦ Iff.rfl) (invariant_freshH hh)
      (dsupp_qpost_page m₀ π L (.readK' (wv π s r₁).1 fun m o ↦ (m.1, keepR m.2 o)) r₂ h₁)
  exact dsupp_join (dsupp_qpost_page m₀ π L (.readH (cv π s r₁ r₂) fun m o ↦ (m.1, u ((wv π s r₁).1, cv π s r₁ r₂) m.2 o)) r₃ h₂)

/-! ## The projected call adds its own call -/

theorem pageD_mono {L L' : List Call} (h : ∀ c ∈ L', c ∈ L) :
    PageD (S := S) (M := M) π L ⊆ PageD π L' :=
  fun _ ht c hc ↦ ht c (h c hc)

theorem on_cellK (x : X) (v : Option Z) :
    Triple.On ((∅, {x}, ∅) : Triple.Registry X Z) (fun D : DbReg X Z ↦ D.2.1 x = v) :=
  fun D D' _ h₂ _ ↦ by show D.2.1 x = v ↔ D'.2.1 x = v; rw [h₂ x (Finset.mem_singleton_self x)]

theorem on_cellK' (x : X) (v : Option Z) :
    Triple.On ((∅, ∅, {x}) : Triple.Registry X Z) (fun D : DbReg X Z ↦ D.2.2 x = v) :=
  fun D D' _ _ h₃ ↦ by show D.2.2 x = v ↔ D'.2.2 x = v; rw [h₃ x (Finset.mem_singleton_self x)]

theorem on_cellH (z : Z) (v : Option X) :
    Triple.On (({z}, ∅, ∅) : Triple.Registry X Z) (fun D : DbReg X Z ↦ D.1 z = v) :=
  fun D D' h₁ _ _ ↦ by show D.1 z = v ↔ D'.1 z = v; rw [h₁ z (Finset.mem_singleton_self z)]

/-- The hardwired cells do not move along a read. -/
theorem supp_qpost_hw {Q : Set St} (hQ : ∀ t s : St, t.2.1 = s.2.1 → s ∈ Q → t ∈ Q)
    (c : HwRead X Z (Finset S × M)) (r : c.Result) {σ : SubState (A × St)}
    (hσ : Supp Q σ.matrix) : Supp Q (qpost m₀ c σ r).matrix :=
  supp_qpost m₀ c r (fun t s hk hs ↦ hQ t s (kraus_hw hk) hs) hσ

theorem supp_keep_self (G : Set St) (τ : SubState ((Unit × A) × St)) :
    Supp G (keep G τ).matrix :=
  supp_join (supp_retain_self Prod.snd G τ)

theorem dsupp_dbK {N : Type} [Fintype N] [DecidableEq N] {x : X} {v : Option Z}
    {σ : Matrix (N × St) (N × St) ℂ}
    (h : DSupp {t | cK x t = v} σ) (hW : Supp {t : St | t.2.1.2.1 x = none} σ) :
    DSupp {t : St | t.1.2.1 x = v} σ := by
  have hW' : DSupp {t : St | t.2.1.2.1 x = none} σ :=
    (dsupp_iff_supp (fun s s' e hs ↦ by change s'.2.1.2.1 x = none; rw [← e]; exact hs)
      σ).mpr hW
  refine (dsupp_inter_iff.mpr ⟨h, hW'⟩).mono ?_
  rintro t ⟨h₁, h₂⟩
  change (t.2.1.2.1 x).or (t.1.2.1 x) = v at h₁
  change t.1.2.1 x = v
  rwa [h₂, Option.none_or] at h₁

theorem dsupp_dbK' {N : Type} [Fintype N] [DecidableEq N] {x : X} {v : Option Z}
    {σ : Matrix (N × St) (N × St) ℂ}
    (h : DSupp {t | cK' x t = v} σ) (hW : Supp {t : St | t.2.1.2.2 x = none} σ) :
    DSupp {t : St | t.1.2.2 x = v} σ := by
  have hW' : DSupp {t : St | t.2.1.2.2 x = none} σ :=
    (dsupp_iff_supp (fun s s' e hs ↦ by change s'.2.1.2.2 x = none; rw [← e]; exact hs)
      σ).mpr hW
  refine (dsupp_inter_iff.mpr ⟨h, hW'⟩).mono ?_
  rintro t ⟨h₁, h₂⟩
  change (t.2.1.2.2 x).or (t.1.2.2 x) = v at h₁
  change t.1.2.2 x = v
  rwa [h₂, Option.none_or] at h₁

theorem dsupp_dbH {N : Type} [Fintype N] [DecidableEq N] {z : Z} {v : Option X}
    {σ : Matrix (N × St) (N × St) ℂ}
    (h : DSupp {t | cH z t = v} σ) (hW : Supp {t : St | t.2.1.1 z = none} σ) :
    DSupp {t : St | t.1.1 z = v} σ := by
  have hW' : DSupp {t : St | t.2.1.1 z = none} σ :=
    (dsupp_iff_supp (fun s s' e hs ↦ by change s'.2.1.1 z = none; rw [← e]; exact hs)
      σ).mpr hW
  refine (dsupp_inter_iff.mpr ⟨h, hW'⟩).mono ?_
  rintro t ⟨h₁, h₂⟩
  change (t.2.1.1 z).or (t.1.1 z) = v at h₁
  change t.1.1 z = v
  rwa [h₂, Option.none_or] at h₁

/-- **The projected call adds its own call to every page avoiding its new cells**: at outcomes
`(some z₁, some z₂, some x₀)`, its three physical read cells hold these answers in the
decompressed basis, given the input `k` cell not hardwired (its `k'` and `h` cells are not
hardwired on the kept branches by the guards). -/
theorem dsupp_trial_proj_new (L : List Call) (s : X × Z) (u : X × Z → M → Option X → M)
    (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset S × M) {ρ : SubState (A × St)}
    (hρ : DSupp (PageD π L) ρ.matrix) (hW : Supp {t : St | t.2.1.2.1 s.1 = none} ρ.matrix)
    (hk' : (wq π s (z₁, z₂, x₀)).1 ∉ (pageReg π L).2.2)
    (hh : cq π s (z₁, z₂, x₀) ∉ (pageReg π L).1) :
    DSupp (PageD π ((s, (z₁, z₂, x₀)) :: L))
      (t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)).matrix := by
  set q : Ans := (z₁, z₂, x₀)
  set w : X := (wq π s q).1
  set c : Z := cq π s q
  have hEk : DbFree {t : St | t.1.2.1 s.1 = some z₁} :=
    fun t t' ht e _ ↦ by change t'.1.2.1 s.1 = some z₁; rw [e]; exact ht
  have hEk' : DbFree {t : St | t.1.2.2 w = some z₂} :=
    fun t t' ht e _ ↦ by change t'.1.2.2 w = some z₂; rw [e]; exact ht
  -- the read of `k`
  have a₁ : DSupp {t : St | t.1.2.1 s.1 = some z₁}
      (qK m₀ s.1 ρ (some z₁, m₁)).matrix := by
    refine dsupp_dbK (x := s.1) (v := some z₁) (σ := (qK m₀ s.1 ρ (some z₁, m₁)).matrix) ?_ ?_
    · exact (dsupp_readK m₀ (dbFree_pageD π L) s.1 (fun m o ↦ (m.1, keepR m.2 o)) (some z₁, m₁)
        hρ).mono Set.inter_subset_right
    · exact supp_qpost_hw m₀
        (fun t t' e ht ↦ by change t.2.1.2.1 s.1 = none; rw [e]; exact ht) _ _ hW
  have b₁ : DSupp {t : St | t.1.2.1 s.1 = some z₁} (t₁ m₀ π true s ρ (some z₁, m₁)).matrix := by
    unfold t₁
    simp only [guard, ↓reduceIte]
    exact dsupp_keep (on_cellK s.1 (some z₁)) (fun _ ↦ Iff.rfl)
      (invariant_freshK' (Finset.notMem_empty _)) a₁
  have f₁ : Supp {t : St | t.2.1.2.2 w = none} (t₁ m₀ π true s ρ (some z₁, m₁)).matrix := by
    unfold t₁
    simp only [guard, ↓reduceIte]
    exact QuerySupportedOn.mono (supp_keep_self _ _) fun t ht ↦ by
      simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte] at ht
      exact ht.2
  -- the read of `k'`
  have a₂ : DSupp {t : St | t.1.2.2 w = some z₂}
      (qK' m₀ w (t₁ m₀ π true s ρ (some z₁, m₁)) (some z₂, m₂)).matrix :=
    dsupp_dbK' ((dsupp_readK' m₀ hEk w _ (some z₂, m₂) b₁).mono Set.inter_subset_right)
      (supp_qpost_hw m₀ (fun t t' e ht ↦ by change t.2.1.2.2 w = none; rw [e]; exact ht) _ _ f₁)
  have a₂' : DSupp {t : St | t.1.2.1 s.1 = some z₁}
      (qK' m₀ w (t₁ m₀ π true s ρ (some z₁, m₁)) (some z₂, m₂)).matrix :=
    dsupp_qpost3 m₀ _ (on_cellK s.1 (some z₁)) (fun _ ↦ Iff.rfl) _ _ b₁
  have b₂ : DSupp {t : St | t.1.2.2 w = some z₂}
      (t₂ m₀ π true s ρ (some z₁, m₁) (some z₂, m₂)).matrix := by
    unfold t₂
    simp only [guard, ↓reduceIte]
    exact dsupp_keep (on_cellK' w (some z₂)) (fun _ ↦ Iff.rfl)
      (invariant_freshH (Finset.notMem_empty _)) a₂
  have b₂' : DSupp {t : St | t.1.2.1 s.1 = some z₁}
      (t₂ m₀ π true s ρ (some z₁, m₁) (some z₂, m₂)).matrix := by
    unfold t₂
    simp only [guard, ↓reduceIte]
    exact dsupp_keep (on_cellK s.1 (some z₁)) (fun _ ↦ Iff.rfl)
      (invariant_freshH (Finset.notMem_empty _)) a₂'
  have f₂ : Supp {t : St | t.2.1.1 c = none}
      (t₂ m₀ π true s ρ (some z₁, m₁) (some z₂, m₂)).matrix := by
    unfold t₂
    simp only [guard, ↓reduceIte]
    exact QuerySupportedOn.mono (supp_keep_self _ _) fun t ht ↦ ht.1
  -- the read of `h`
  set u' : Finset S × M → Option X → Finset S × M := fun m o ↦ (m.1, u (w, c) m.2 o)
  have a₃ : DSupp {t : St | t.1.1 c = some x₀}
      (qpost m₀ (.readH c u') (t₂ m₀ π true s ρ (some z₁, m₁) (some z₂, m₂))
        (some x₀, m₃)).matrix :=
    dsupp_dbH ((dsupp_readH m₀ hEk' c u' (some x₀, m₃) b₂).mono Set.inter_subset_right)
      (supp_qpost_hw m₀ (fun t t' e ht ↦ by change t.2.1.1 c = none; rw [e]; exact ht) _ _ f₂)
  have e₃ : t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃) =
      join (qpost m₀ (.readH c u') (t₂ m₀ π true s ρ (some z₁, m₁) (some z₂, m₂))
        (some x₀, m₃)) := rfl
  have hp := dsupp_trial_proj_page m₀ π L s u hρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃) hk' hh
  rw [e₃] at hp ⊢
  have h₁ := dsupp_join (dsupp_qpost3 m₀ _ (on_cellK s.1 (some z₁)) (fun _ ↦ Iff.rfl)
    (.readH c u') (some x₀, m₃) b₂')
  have h₂ := dsupp_join (dsupp_qpost3 m₀ _ (on_cellK' w (some z₂)) (fun _ ↦ Iff.rfl)
    (.readH c u') (some x₀, m₃) b₂)
  have h₃ := dsupp_join a₃
  rw [pageD_cons]
  refine dsupp_inter_iff.mpr ⟨hp, ?_⟩
  refine (dsupp_inter_iff.mpr ⟨h₁, dsupp_inter_iff.mpr ⟨h₂, h₃⟩⟩).mono ?_
  rintro t ⟨g₁, g₂, g₃⟩
  exact ⟨g₁, g₂, g₃⟩

/-! ## The bridge to the repeated scan -/

variable (inp : Base → GraphSigner.Input) (hit : HashOutput → Bool)

/-- The calls of the candidates visited by a scan on the page `q`. -/
noncomputable def scanCalls (q : Base → Ans) : List Base → List Call
  | [] => []
  | b :: bs => (inState (inp b), q b) :: if hit (yq π inp q b) then [] else scanCalls q bs

/-- The physical read cells of a page are not hardwired. -/
def WFreeL (L : List Call) : Set St :=
  {t | ∀ c ∈ L, t.2.1.2.1 c.1.1 = none ∧ t.2.1.2.2 (wq π c.1 c.2).1 = none ∧
    t.2.1.1 (cq π c.1 c.2) = none}

theorem fixCall_of_fixD {c : Call} {t : St} (h : FixD π c t.1)
    (hW : t.2.1.2.1 c.1.1 = none ∧ t.2.1.2.2 (wq π c.1 c.2).1 = none ∧
      t.2.1.1 (cq π c.1 c.2) = none) : t ∈ FixCall π c.1 c.2 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨w₁, w₂, w₃⟩ := hW
  refine ⟨?_, ?_, ?_⟩
  · change (t.2.1.2.1 c.1.1).or (t.1.2.1 c.1.1) = _
    rw [w₁, Option.none_or, h₁]
  · change (t.2.1.2.2 (wq π c.1 c.2).1).or (t.1.2.2 (wq π c.1 c.2).1) = _
    rw [w₂, Option.none_or, h₂]
  · change (t.2.1.1 (cq π c.1 c.2)).or (t.1.1 (cq π c.1 c.2)) = _
    rw [w₃, Option.none_or, h₃]

theorem page_sub_repV (q : Base → Ans) (bs : List Base) :
    PageD π (scanCalls π inp hit q bs) ∩ WFreeL π (scanCalls π inp hit q bs) ⊆
      RepV (S := S) (M := M) π inp hit q bs := by
  induction bs with
  | nil => exact fun _ _ ↦ trivial
  | cons b bs ih =>
    rintro t ⟨hp, hw⟩
    refine ⟨fixCall_of_fixD π (hp _ List.mem_cons_self) (hw _ List.mem_cons_self), ?_⟩
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      trivial
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih ⟨fun c hc ↦ hp c ?_, fun c hc ↦ hw c ?_⟩ <;>
      · change c ∈ (inState (inp b), q b) ::
          (if hit (yq π inp q b) then [] else scanCalls π inp hit q bs)
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_of_mem _ hc

/-- **The page of the visited calls of a scan, with its cells not hardwired, is its `RepV`.** -/
theorem dsupp_repV_of_page {E : Set St} (q : Base → Ans) (bs : List Base)
    {ρ : SubState (A × St)} (hρ : DSupp (E ∩ PageD π (scanCalls π inp hit q bs)) ρ.matrix)
    (hW : Supp (WFreeL π (scanCalls π inp hit q bs)) ρ.matrix) :
    DSupp (E ∩ RepV π inp hit q bs) ρ.matrix := by
  have hW' : DSupp (WFreeL (S := S) (M := M) π (scanCalls π inp hit q bs)) ρ.matrix :=
    (dsupp_iff_supp (fun s s' e hs c hc ↦ by rw [← e]; exact hs c hc) ρ.matrix).mpr hW
  refine (dsupp_inter_iff.mpr ⟨hρ, hW'⟩).mono ?_
  rintro t ⟨⟨h₁, h₂⟩, h₃⟩
  exact ⟨h₁, page_sub_repV π inp hit q bs ⟨h₂, h₃⟩⟩

end leanSphincs.QuantumGame.Qrpm.Trial
