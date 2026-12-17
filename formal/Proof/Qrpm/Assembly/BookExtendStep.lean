module

public import Proof.Qrpm.Assembly.RepeatPage
public import Proof.Qrpm.Assembly.KeepTriple
public import Proof.Qrpm.Assembly.DeployTrialRead
public import Proof.Qrom.Assembly.KeepBook

@[expose] public section

/-!
# What one projected call keeps

For the projected call `t₃ m₀ π true s u ρ r₁ r₂ r₃` (the `k` read at `s.1`, the `k'` read at the
intermediate rate `(wv π s r₁).1` kept fresh, the `h` read at the capacity `cv π s r₁ r₂` kept
fresh):

* `supp_t₃_hw`: every support depending only on the hardwired cells is kept (any `pr`);
* `dsupp_t₃_noBot`: no empty decompressed cell appears (any `pr`);
* `t₃_eq_t₃S`, `inv3_t₃`: for a registry `B` missing the intermediate rate (`k'`) and the capacity
  (`h`), the call is the strong call at `Kx = B.2.2`, `Kh = B.1`, so it keeps the invariant
  `Inv3 B t`;
* `t₃_none_zero`: from a compressed-fresh `k` cell, every branch with an empty answer is zero;
  `t₃_none_zero_noBot`: the same from no empty decompressed cell (any `pr`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree eq_zero_of_dsupp_empty)
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-! ## Hardwired supports -/

/-- **The call keeps every support on the hardwired cells.** -/
theorem supp_t₃_hw {Q : Set St} (hQ : ∀ t s : St, t.2.1 = s.2.1 → s ∈ Q → t ∈ Q) (pr : Bool)
    (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} (hρ : Supp Q ρ.matrix)
    (r₁ r₂ r₃) : Supp Q (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix :=
  supp_join (supp_qpost_hw m₀ hQ _ _ (supp_keep _ (supp_qpost_hw m₀ hQ _ _
    (supp_keep _ (supp_qpost_hw m₀ hQ _ _ hρ)))))

/-! ## No empty decompressed cell -/

theorem shapeInvariant_guard_fresh (pr : Bool) (x : X) :
    TotalDB.ShapeInvariant {a : (Unit × A) × St | a.2 ∈ guard pr {t : St | Fresh true x t}} := by
  intro a b _ hs hw
  cases pr
  · simp [guard]
  · have e : (a.2.1.2.2 x).isSome = (b.2.1.2.2 x).isSome :=
      congrFun (congrArg (fun d : (Z → Bool) × (X → Bool) × (X → Bool) ↦ d.2.2) hs) x
    simp only [guard, ↓reduceIte, Set.mem_ofPred_eq, Fresh, ← Option.not_isSome_iff_eq_none, e, hw]

theorem shapeInvariant_guard_freshH (pr : Bool) (z : Z) :
    TotalDB.ShapeInvariant {a : (Unit × A) × St | a.2 ∈ guard pr {t : St | FreshH z t}} := by
  intro a b _ hs hw
  cases pr
  · simp [guard]
  · have e : (a.2.1.1 z).isSome = (b.2.1.1 z).isSome :=
      congrFun (congrArg (fun d : (Z → Bool) × (X → Bool) × (X → Bool) ↦ d.1) hs) z
    simp only [guard, ↓reduceIte, Set.mem_ofPred_eq, FreshH, ← Option.not_isSome_iff_eq_none, e,
      hw]

theorem decNoBot_qpost (c : HwRead X Z (Finset S × M)) (r : c.Result) {σ : SubState (A × St)}
    (hσ : TotalDB.DecNoBot σ.matrix) : TotalDB.DecNoBot (qpost m₀ c σ r).matrix :=
  TotalDB.runtimeR_queryStep_post_decNoBot m₀ (rport c) A (rsplit c A) r hσ

theorem decNoBot_join {τ : SubState ((Unit × A) × St)} (hτ : TotalDB.DecNoBot τ.matrix) :
    TotalDB.DecNoBot (join τ).matrix :=
  TotalDB.decNoBot_frame_post LocalSig.Interp.instruments (joinOp A) () hτ

theorem decNoBot_keep {G : Set St}
    (hG : TotalDB.ShapeInvariant {a : (Unit × A) × St | a.2 ∈ G}) {τ : SubState ((Unit × A) × St)}
    (hτ : TotalDB.DecNoBot τ.matrix) : TotalDB.DecNoBot (keep G τ).matrix :=
  decNoBot_join (TotalDB.decNoBot_retain hG hτ)

theorem decNoBot_t₁ (pr : Bool) (s : X × Z) {ρ : SubState (A × St)}
    (hρ : TotalDB.DecNoBot ρ.matrix) (r₁) : TotalDB.DecNoBot (t₁ m₀ π pr s ρ r₁).matrix :=
  decNoBot_keep (shapeInvariant_guard_fresh pr _) (decNoBot_qpost m₀ _ _ hρ)

theorem decNoBot_t₂ (pr : Bool) (s : X × Z) {ρ : SubState (A × St)}
    (hρ : TotalDB.DecNoBot ρ.matrix) (r₁ r₂) : TotalDB.DecNoBot (t₂ m₀ π pr s ρ r₁ r₂).matrix :=
  decNoBot_keep (shapeInvariant_guard_freshH pr _)
    (decNoBot_qpost m₀ _ _ (decNoBot_t₁ m₀ π pr s hρ r₁))

theorem decNoBot_t₃ (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (hρ : TotalDB.DecNoBot ρ.matrix) (r₁ r₂ r₃) :
    TotalDB.DecNoBot (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix :=
  decNoBot_join (decNoBot_qpost m₀ _ _ (decNoBot_t₂ m₀ π pr s hρ r₁ r₂))

/-- **The call keeps no empty decompressed cell.** -/
theorem dsupp_t₃_noBot (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (hρ : DSupp {t : St | NoBotDb t.1} ρ.matrix) (r₁ r₂ r₃) :
    DSupp {t : St | NoBotDb t.1} (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix :=
  (Qrom.Assembly.Trial.dsupp_noBot_iff _).2
    (decNoBot_t₃ m₀ π pr s u ((Qrom.Assembly.Trial.dsupp_noBot_iff _).1 hρ) r₁ r₂ r₃)

/-! ## The invariant on a registry off the new cells -/

/-- **Off the registry, the projected call is the strong call.** -/
theorem t₃_eq_t₃S (Kx : Finset X) (Kh : Finset Z) (s : X × Z) (u : X × Z → M → Option X → M)
    (ρ : SubState (A × St)) (r₁ r₂ r₃) (hx : (wv π s r₁).1 ∉ Kx) (hc : cv π s r₁ r₂ ∉ Kh) :
    t₃ m₀ π true s u ρ r₁ r₂ r₃ = t₃S m₀ π Kx Kh true s u ρ r₁ r₂ r₃ := by
  have e₁ : guard true {t : St | Fresh true (wv π s r₁).1 t} =
      guard true (missK Kx (wv π s r₁).1) := by
    ext t
    simp [guard, missK, hx]
  have e₂ : guard true {t : St | FreshH (cv π s r₁ r₂) t} =
      guard true (missH Kh (cv π s r₁ r₂)) := by
    ext t
    simp [guard, missH, hc]
  unfold t₃ t₃S t₂ t₂S t₁ t₁S
  rw [e₁, e₂]

/-- **The projected call keeps the invariant of a registry missing its new `k'` and `h` cells.** -/
theorem inv3_t₃ {B : Triple.Registry X Z} {t : SpongeKeys X Z} (s : X × Z)
    (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} (hρ : DeployTrial.Inv3 B t ρ.matrix)
    (r₁ r₂ r₃) (hx : (wv π s r₁).1 ∉ B.2.2) (hc : cv π s r₁ r₂ ∉ B.1) :
    DeployTrial.Inv3 B t (t₃ m₀ π true s u ρ r₁ r₂ r₃).matrix := by
  refine ⟨?_, supp_t₃_hw m₀ π (fun a b e h ↦ by
    change DeployTrial.OffW B a.2.1; rw [e]; exact h) true s u hρ.2 r₁ r₂ r₃⟩
  have hfix : Sector.ecut (Triple.secSet3 (Finset S × M) B t) ρ = ρ := SubState.ext hρ.1
  rw [t₃_eq_t₃S m₀ π B.2.2 B.1 s u ρ r₁ r₂ r₃ hx hc]
  exact congrArg SubState.matrix (t₃S_fixed m₀ π B.2.2 B.1 (Triple.on_secEvent3 B t)
    (Triple.secSet3 (Finset S × M) B t) (fun _ ↦ Iff.rfl) subset_rfl subset_rfl true s u hfix
    r₁ r₂ r₃)

/-! ## Empty answers carry no weight -/

theorem qpost_matrix_eq_zero (c : HwRead X Z (Finset S × M)) (r : c.Result)
    {σ : SubState (A × St)} (h : σ.matrix = 0) : (qpost m₀ c σ r).matrix = 0 := by
  refine qpost_none_zero m₀ c r ∅ ?_ (by rw [h]; exact querySupportedOn_zero _ _)
  ext a b
  simp [setProj]

theorem join_matrix_eq_zero {τ : SubState ((Unit × A) × St)} (h : τ.matrix = 0) :
    (join τ).matrix = 0 := by
  rw [join_eq, h]
  rfl

theorem keep_matrix_eq_zero (G : Set St) {τ : SubState ((Unit × A) × St)} (h : τ.matrix = 0) :
    (keep G τ).matrix = 0 := by
  refine join_matrix_eq_zero ?_
  ext a b
  rw [retain_apply, h]
  simp

theorem t₂_matrix_eq_zero (pr : Bool) (s : X × Z) {ρ : SubState (A × St)} (r₁ r₂)
    (h : (t₁ m₀ π pr s ρ r₁).matrix = 0) : (t₂ m₀ π pr s ρ r₁ r₂).matrix = 0 :=
  keep_matrix_eq_zero _ (qpost_matrix_eq_zero m₀ _ _ h)

theorem t₃_matrix_eq_zero (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (r₁ r₂ r₃) (h : (t₂ m₀ π pr s ρ r₁ r₂).matrix = 0) :
    (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix = 0 :=
  join_matrix_eq_zero (qpost_matrix_eq_zero m₀ _ _ h)

/-- **From a fresh compressed `k` cell, the projected call has no empty answer.** -/
theorem t₃_none_zero (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : Supp {t : St | Fresh false s.1 t} ρ.matrix) (r₁ r₂ r₃)
    (h : r₁.1 = none ∨ r₂.1 = none ∨ r₃.1 = none) :
    (t₃ m₀ π true s u ρ r₁ r₂ r₃).matrix = 0 := by
  obtain ⟨o₁, m₁⟩ := r₁
  obtain ⟨o₂, m₂⟩ := r₂
  obtain ⟨o₃, m₃⟩ := r₃
  rcases h with h | h | h
  · cases h
    refine t₃_matrix_eq_zero m₀ π true s u _ _ _ (t₂_matrix_eq_zero m₀ π true s _ _ ?_)
    exact keep_matrix_eq_zero _ (none_readK m₀ m₁ hρ)
  · cases h
    refine t₃_matrix_eq_zero m₀ π true s u _ _ _ ?_
    exact keep_matrix_eq_zero _ (none_readK' m₀ m₂ (supp_keep_self _ _))
  · cases h
    exact join_matrix_eq_zero (none_readH m₀ m₃ (supp_keep_self _ _))

theorem dbFree_noBot : DbFree {t : St | NoBotDb t.1} :=
  fun _ _ h e _ ↦ by change NoBotDb _; rw [e]; exact h

theorem or_ne_none {Y : Type} {w d : Option Y} (h : d.isSome) : w.or d ≠ none := by
  cases w with
  | some _ => exact Option.some_ne_none _
  | none => exact Option.isSome_iff_ne_none.1 h

/-- **With no empty decompressed cell, the call has no empty answer** (any `pr`). -/
theorem t₃_none_zero_noBot (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {ρ : SubState (A × St)} (hρ : DSupp {t : St | NoBotDb t.1} ρ.matrix) (r₁ r₂ r₃)
    (h : r₁.1 = none ∨ r₂.1 = none ∨ r₃.1 = none) :
    (t₃ m₀ π pr s u ρ r₁ r₂ r₃).matrix = 0 := by
  have hd := (Qrom.Assembly.Trial.dsupp_noBot_iff ρ.matrix).1 hρ
  obtain ⟨o₁, m₁⟩ := r₁
  obtain ⟨o₂, m₂⟩ := r₂
  obtain ⟨o₃, m₃⟩ := r₃
  rcases h with h | h | h
  · cases h
    refine t₃_matrix_eq_zero m₀ π pr s u _ _ _ (t₂_matrix_eq_zero m₀ π pr s _ _ ?_)
    refine keep_matrix_eq_zero _ (eq_zero_of_dsupp_empty ((dsupp_readK m₀ dbFree_noBot s.1
      (fun m o ↦ (m.1, keepR m.2 o)) (none, m₁) hρ).mono ?_))
    rintro t ⟨hb, he⟩
    exact or_ne_none (hb.2.1 s.1) he
  · cases h
    refine t₃_matrix_eq_zero m₀ π pr s u _ _ _ ?_
    refine keep_matrix_eq_zero _ (eq_zero_of_dsupp_empty ((dsupp_readK' m₀ dbFree_noBot _
      (fun m o ↦ (m.1, keepR m.2 o)) (none, m₂)
      ((Qrom.Assembly.Trial.dsupp_noBot_iff _).2 (decNoBot_t₁ m₀ π pr s hd _))).mono ?_))
    rintro t ⟨hb, he⟩
    exact or_ne_none (hb.2.2 _) he
  · cases h
    refine join_matrix_eq_zero (eq_zero_of_dsupp_empty ((dsupp_readH m₀ dbFree_noBot _
      (fun m o ↦ (m.1, u ((wv π s (o₁, m₁)).1, cv π s (o₁, m₁) (o₂, m₂)) m.2 o)) (none, m₃)
      ((Qrom.Assembly.Trial.dsupp_noBot_iff _).2 (decNoBot_t₂ m₀ π pr s hd _ _))).mono ?_))
    rintro t ⟨hb, he⟩
    exact or_ne_none (hb.1 _) he

/-! ## The page grows by the call -/

/-- **The projected call adds its call to the page**, from a compressed-fresh `k` cell. -/
theorem dsupp_t₃_page_cons (L : List Call) (s : X × Z) (u : X × Z → M → Option X → M)
    (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset S × M) {ρ : SubState (A × St)}
    (hρ : DSupp (PageD π L) ρ.matrix) (hf : Supp {t : St | Fresh false s.1 t} ρ.matrix)
    (hk' : (wq π s (z₁, z₂, x₀)).1 ∉ (pageReg π L).2.2)
    (hh : cq π s (z₁, z₂, x₀) ∉ (pageReg π L).1) :
    DSupp (PageD π ((s, (z₁, z₂, x₀)) :: L))
      (t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)).matrix :=
  dsupp_trial_proj_new m₀ π L s u z₁ z₂ x₀ m₁ m₂ m₃ hρ
    (QuerySupportedOn.mono hf fun _ h ↦ h.2) hk' hh

/-- The page of a call appended at the end. -/
theorem dsupp_t₃_page_append (L : List Call) (s : X × Z) (u : X × Z → M → Option X → M)
    (z₁ z₂ : Z) (x₀ : X) (m₁ m₂ m₃ : Finset S × M) {ρ : SubState (A × St)}
    (hρ : DSupp (PageD π L) ρ.matrix) (hf : Supp {t : St | Fresh false s.1 t} ρ.matrix)
    (hk' : (wq π s (z₁, z₂, x₀)).1 ∉ (pageReg π L).2.2)
    (hh : cq π s (z₁, z₂, x₀) ∉ (pageReg π L).1) :
    DSupp (PageD π (L ++ [(s, (z₁, z₂, x₀))]))
      (t₃ m₀ π true s u ρ (some z₁, m₁) (some z₂, m₂) (some x₀, m₃)).matrix :=
  (dsupp_t₃_page_cons m₀ π L s u z₁ z₂ x₀ m₁ m₂ m₃ hρ hf hk' hh).mono
    (pageD_mono π fun c hc ↦ by
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_cons_of_mem _ hc
      · rw [List.mem_singleton.1 hc]; exact List.mem_cons_self)

end leanSphincs.QuantumGame.Qrpm.Trial

end
