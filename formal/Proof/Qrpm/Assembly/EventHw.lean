module

public import Proof.Quantum.Sponge.Target
public import Proof.Quantum.Sponge.Oracle.Hardwired
public import Proof.Quantum.Hybrid.Empty

@[expose] public section

/-!
# Target events of the hardwired register

The QRPM event is a set of states `(D, W, m)` of the hardwired register: the adversary's compressed
databases `D`, the hardwired (programmed) cells `W` and a classical memory `m`. The graded event
bounds (`Quantum.Sponge.eventWeight_spongeHardwiredRuntime_le`, Stopped's
`Costs.eventWeight_runtimeR_le_ledger`, Read's `rpow_inv_two_eventWeight_keepReads_le`) ask of it:
every slice upward closed, the start outside, a fresh-cell bound of every slice.

* **Target events** (`HwTargetBad π out tgt N`): at most `N` hardwired cells per function, and the
  union of the hardwired and the database cells (`union W D`) in `TargetBad π out (tgt W m)`, the
  targets read off the classical data. Every slice is upward closed
  (`upClosed_slice_hwTargetBad`), the start is outside (`empty_not_mem_hwTargetBad`).
* **Fresh bounds with fibers at the targets** (`freshBound_targetBad_of_tgt`,
  `freshBound_slice_hwTargetBad_of_tgt`): the rate `preimageRateBound (N + T) G F` with `F` a
  bound on the fibers of `out` **at the targets only**, so that `out` may be an indicator (a
  coverage predicate) whose target `true` has a small fiber and `false` a large one. Without the cap
  `N` on the hardwired cells the capacity rates fail: the bound holds for every `W`.
* **Unions** (`upClosed_of_union`, `freshBound_of_union`): the rates add.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Event

open _root_.Quantum _root_.Quantum.Sponge

/-! ## Sizes and updates -/

section Size

variable {A Y : Type}

theorem size_or_le [Fintype A] [DecidableEq A] (w d : Database A Y) :
    Database.size (fun a ↦ (w a).or (d a) : Database A Y) ≤ w.size + d.size := by
  unfold Database.size
  refine (Finset.card_le_card fun a ha ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
  cases h : w a <;> simp_all

theorem update_some_of_none [DecidableEq A] {f : Database A Y} {a b : A} {v : Option Y} {w : Y}
    (ha : f a = none) (h : f b = some w) : Function.update f a v b = some w := by
  by_cases hb : b = a
  · subst hb
    simp [ha] at h
  · rwa [Function.update_of_ne hb]

end Size

theorem or_eq_some_of_or_eq_some {Y : Type} {a b b' : Option Y} {w : Y}
    (hb : ∀ v, b = some v → b' = some v) (h : a.or b = some w) : a.or b' = some w := by
  cases a with
  | none => exact hb w h
  | some _ => exact h

variable {X Z : Type}

/-- A larger database gives a larger union. -/
theorem extendsAll_union [AddCommGroup Z] (W : Hw X Z) {D D' : DbReg X Z}
    (h1 : ∀ z w, D.1 z = some w → D'.1 z = some w)
    (h2 : ∀ x a, D.2.1 x = some a → D'.2.1 x = some a)
    (h3 : ∀ x a, D.2.2 x = some a → D'.2.2 x = some a) : ExtendsAll (union W D') (union W D) :=
  ⟨⟨fun x _ h ↦ or_eq_some_of_or_eq_some (h2 x) h, fun x _ h ↦ or_eq_some_of_or_eq_some (h3 x) h⟩,
    fun z _ h ↦ or_eq_some_of_or_eq_some (h1 z) h⟩

/-- Changing a database `h` cell that is not hardwired changes the union's cell. -/
theorem union_updateH [DecidableEq Z] (W : Hw X Z) {z : Z} (hW : W.1 z = none)
    (dh : Database Z X) (dk dk' : Database X Z) (u : Option X) :
    union W (Function.update dh z u, dk, dk') =
      { union W (dh, dk, dk') with h := Function.update (union W (dh, dk, dk')).h z u } := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext z'
  by_cases h : z' = z
  · subst h
    simp [union, hwView, DbReg.toDbs, hW]
  · simp [union, hwView, DbReg.toDbs, Function.update_of_ne h]

/-- Changing a database `h` cell that is hardwired leaves the union. -/
theorem union_updateH_of_hw [DecidableEq Z] (W : Hw X Z) {z : Z} {w : X} (hW : W.1 z = some w)
    (dh : Database Z X) (dk dk' : Database X Z) (u : Option X) :
    union W (Function.update dh z u, dk, dk') = union W (dh, dk, dk') := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext z'
  by_cases h : z' = z
  · subst h
    simp [hwView, hW]
  · simp [hwView, Function.update_of_ne h]

/-- Changing a database `k` cell that is not hardwired changes the union's cell. -/
theorem union_updateK [DecidableEq X] (W : Hw X Z) {x : X} (hW : W.2.1 x = none)
    (dh : Database Z X) (dk dk' : Database X Z) (u : Option Z) :
    union W (dh, Function.update dk x u, dk') =
      { union W (dh, dk, dk') with k := Function.update (union W (dh, dk, dk')).k x u } := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext x'
  by_cases h : x' = x
  · subst h
    simp [union, hwView, DbReg.toDbs, hW]
  · simp [union, hwView, DbReg.toDbs, Function.update_of_ne h]

/-- Changing a database `k` cell that is hardwired leaves the union. -/
theorem union_updateK_of_hw [DecidableEq X] (W : Hw X Z) {x : X} {w : Z}
    (hW : W.2.1 x = some w) (dh : Database Z X) (dk dk' : Database X Z) (u : Option Z) :
    union W (dh, Function.update dk x u, dk') = union W (dh, dk, dk') := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext x'
  by_cases h : x' = x
  · subst h
    simp [hwView, hW]
  · simp [hwView, Function.update_of_ne h]

/-- Changing a database `k'` cell that is not hardwired changes the union's cell. -/
theorem union_updateK' [DecidableEq X] (W : Hw X Z) {x : X} (hW : W.2.2 x = none)
    (dh : Database Z X) (dk dk' : Database X Z) (u : Option Z) :
    union W (dh, dk, Function.update dk' x u) =
      { union W (dh, dk, dk') with k' := Function.update (union W (dh, dk, dk')).k' x u } := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext x'
  by_cases h : x' = x
  · subst h
    simp [union, hwView, DbReg.toDbs, hW]
  · simp [union, hwView, DbReg.toDbs, Function.update_of_ne h]

/-- Changing a database `k'` cell that is hardwired leaves the union. -/
theorem union_updateK'_of_hw [DecidableEq X] (W : Hw X Z) {x : X} {w : Z}
    (hW : W.2.2 x = some w) (dh : Database Z X) (dk dk' : Database X Z) (u : Option Z) :
    union W (dh, dk, Function.update dk' x u) = union W (dh, dk, dk') := by
  show Dbs.mk _ _ _ = Dbs.mk _ _ _
  congr 1
  funext x'
  by_cases h : x' = x
  · subst h
    simp [hwView, hW]
  · simp [hwView, Function.update_of_ne h]

/-! ## Unions of events -/

section Union

/-- A filter for a predicate implying `Q ∨ R` has at most the two filters' elements. -/
theorem card_filter_le_add {γ : Type} [Fintype γ] [DecidableEq γ] {P Q R : γ → Prop}
    {_ : DecidablePred P} {_ : DecidablePred Q} {_ : DecidablePred R} (h : ∀ a, P a → Q a ∨ R a) :
    #(univ.filter P) ≤ #(univ.filter Q) + #(univ.filter R) :=
  (card_le_card fun a ha ↦ by
    rcases h a (mem_filter.1 ha).2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)).trans (card_union_le _ _)

theorem natCast_div_le_add {a b c : ℕ} (e : ℝ≥0∞) (h : a ≤ b + c) :
    (a : ℝ≥0∞) / e ≤ (b : ℝ≥0∞) / e + (c : ℝ≥0∞) / e := by
  rw [← ENNReal.add_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast h) _

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {S T U : Set (Dbs α β)}

omit [Fintype α] [Fintype β] in
/-- A union of upward-closed events is upward closed. -/
theorem upClosed_of_union (hU : ∀ D, D ∈ U ↔ D ∈ S ∨ D ∈ T) (hS : UpClosed S)
    (hT : UpClosed T) : UpClosed U where
  h D hD z u hz := (hU _).2 (((hU D).1 hD).imp (hS.h D · z u hz) (hT.h D · z u hz))
  k D hD x u hx := (hU _).2 (((hU D).1 hD).imp (hS.k D · x u hx) (hT.k D · x u hx))
  k' D hD x u hx := (hU _).2 (((hU D).1 hD).imp (hS.k' D · x u hx) (hT.k' D · x u hx))

/-- **The fresh bound of a union** is the sum of the fresh bounds. -/
theorem freshBound_of_union {_ : DecidablePred (· ∈ S)} {_ : DecidablePred (· ∈ T)}
    {_ : DecidablePred (· ∈ U)} (hU : ∀ D, D ∈ U ↔ D ∈ S ∨ D ∈ T) {t : ℕ} {ε ε' : ℝ≥0∞}
    (hS : FreshBound S t ε) (hT : FreshBound T t ε') : FreshBound U t (ε + ε') where
  h D hD h₁ h₂ h₃ z hz :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.h D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ z hz)
        (hT.h D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ z hz))
  k D hD h₁ h₂ h₃ x hx :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.k D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ x hx)
        (hT.k D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ x hx))
  k' D hD h₁ h₂ h₃ x hx :=
    (natCast_div_le_add _ (card_filter_le_add fun _ hu ↦ (hU _).1 hu)).trans
      (add_le_add (hS.k' D (fun h ↦ hD ((hU D).2 (.inl h))) h₁ h₂ h₃ x hx)
        (hT.k' D (fun h ↦ hD ((hU D).2 (.inr h))) h₁ h₂ h₃ x hx))

end Union

/-! ## Target events with fiber bounds at the targets -/

section Generic

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X] [AddCommGroup Z]
  {Y M : Type} {π : Equiv.Perm (X × Z)} {out : X → Y}

omit [Fintype Z] [DecidableEq X] in
open scoped Classical in
/-- `card_targetBad_updateH_le` with fiber bounds at the targets only: the flipping values of a
fresh `h` cell lie in one translate of the fiber of the target of the cell's head-tail. -/
theorem card_targetBad_updateH_le_of_tgt [DecidableEq Y] {tgt : List X → Option Y} {F : ℕ}
    (hF : ∀ t y, tgt t = some y → (Finset.univ.filter fun x ↦ out x = y).card ≤ F)
    {D : Dbs X Z} (hD : D ∉ TargetBad π out tgt) {z : Z} (hz : D.h z = none) :
    (Finset.univ.filter fun u : X ↦
      { D with h := Function.update D.h z (some u) } ∈ TargetBad π out tgt).card ≤ F := by
  obtain ⟨hG, hT⟩ := not_mem_targetBad_iff.1 hD
  have key : ∀ u, { D with h := Function.update D.h z (some u) } ∈ TargetBad π out tgt →
      ∃ s xi y, IsHeadTail π D s z xi ∧ tgt s = some y ∧ y = out (xi + u) := by
    rintro u (h | ⟨s, y, hs, hr⟩)
    · exact absurd ((good_update_h_iff _).2 hG) h
    rcases (reaches_updateH_iff hz).1 hr with hr | ⟨xi, hi, he⟩
    · exact absurd hr (hT s y hs)
    · exact ⟨s, xi, y, hi, hs, he⟩
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun u : X ↦
      { D with h := Function.update D.h z (some u) } ∈ TargetBad π out tgt) with he | ⟨u0, hu0⟩
  · simp [he]
  obtain ⟨s0, xi0, y0, hi0, hs0, -⟩ := key u0 (Finset.mem_filter.1 hu0).2
  have hsub : ∀ u ∈ (Finset.univ.filter fun u : X ↦
      { D with h := Function.update D.h z (some u) } ∈ TargetBad π out tgt),
      out (xi0 + u) = y0 := by
    intro u hu
    obtain ⟨s, xi, y, hi, hs, he⟩ := key u (Finset.mem_filter.1 hu).2
    obtain ⟨rfl, rfl⟩ := hG.isHeadTail_unique hi hi0
    obtain rfl := Option.some_injective _ (hs.symm.trans hs0)
    exact he.symm
  exact (Finset.card_le_card_of_injOn (xi0 + ·) (fun u hu ↦ by simp [hsub u hu])
    fun _ _ _ _ he ↦ add_left_cancel he).trans (hF s0 y0 hs0)

open scoped Classical in
/-- `freshBound_targetBad` with fiber bounds at the targets only. -/
theorem freshBound_targetBad_of_tgt [DecidableEq Y] {tgt : List X → Option Y} {G F : ℕ}
    (hπ : PermGood π G)
    (hF : ∀ t y, tgt t = some y → (Finset.univ.filter fun x ↦ out x = y).card ≤ F) (T : ℕ) :
    FreshBound (TargetBad π out tgt) T (preimageRateBound (X := X) (Z := Z) T G F) where
  h D hD _ _ _ z hz := by
    refine le_trans ?_ (le_max_left _ _)
    gcongr
    exact_mod_cast card_targetBad_updateH_le_of_tgt hF hD hz
  k D hD _ hk hk' x hx := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_targetBad_updateK_le hπ hD hk.le hk'.le hx
  k' D hD hh hk hk' x hx := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
    exact_mod_cast card_targetBad_updateK'_le hπ hD hh.le hk.le hk'.le hx

variable (π out) in
/-- **A target event of the hardwired register**: at most `N` hardwired cells per function, and
the union of the hardwired and the database cells in `TargetBad` for the targets of `(W, m)`. -/
def HwTargetBad (tgt : Hw X Z → M → List X → Option Y) (N : ℕ) : Set (HwReg X Z M) :=
  {x | dbGrade x.2.1 ≤ N ∧ union x.2.1 x.1 ∈ TargetBad π out (tgt x.2.1 x.2.2)}

variable {tgt : Hw X Z → M → List X → Option Y} {N : ℕ}

theorem mem_hwTargetBad_iff {D : DbReg X Z} {W : Hw X Z} {m : M} :
    (D, W, m) ∈ HwTargetBad π out tgt N ↔
      dbGrade W ≤ N ∧ union W D ∈ TargetBad π out (tgt W m) :=
  Iff.rfl

/-- The start without hardwired cells is outside the event. -/
theorem empty_not_mem_hwTargetBad (m : M) :
    ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m) ∉
      HwTargetBad π out tgt N :=
  fun h ↦ not_mem_targetBad_emptyDbs h.2

/-- **Every slice is upward closed**: a filled database cell is shadowed by a hardwired cell or
fills the union's cell. -/
theorem upClosed_slice_hwTargetBad (W : Hw X Z) (m : M) :
    UpClosed (slice (HwTargetBad π out tgt N) W m) where
  h D hD z u hz := ⟨hD.1, TargetBad.mono (extendsAll_union W (D := (D.h, D.k, D.k'))
    (D' := (Function.update D.h z (some u), D.k, D.k')) (fun _ _ h ↦ update_some_of_none hz h)
    (fun _ _ h ↦ h) fun _ _ h ↦ h) hD.2⟩
  k D hD x u hx := ⟨hD.1, TargetBad.mono (extendsAll_union W (D := (D.h, D.k, D.k'))
    (D' := (D.h, Function.update D.k x (some u), D.k')) (fun _ _ h ↦ h)
    (fun _ _ h ↦ update_some_of_none hx h) fun _ _ h ↦ h) hD.2⟩
  k' D hD x u hx := ⟨hD.1, TargetBad.mono (extendsAll_union W (D := (D.h, D.k, D.k'))
    (D' := (D.h, D.k, Function.update D.k' x (some u))) (fun _ _ h ↦ h)
    (fun _ _ h ↦ h) fun _ _ h ↦ update_some_of_none hx h) hD.2⟩

open scoped Classical in
/-- **The fresh bound of every slice** below `T` database entries, with fiber bounds at the
targets only: the rates of `preimageRateBound` for the union, which has fewer than `N + T` entries
per function. -/
theorem freshBound_slice_hwTargetBad_of_tgt [DecidableEq Y]
    [DecidablePred (· ∈ HwTargetBad π out tgt N)] {G F : ℕ} (hπ : PermGood π G)
    (hF : ∀ W m t y, tgt W m t = some y → (Finset.univ.filter fun x ↦ out x = y).card ≤ F)
    (T : ℕ) (W : Hw X Z) (m : M) :
    FreshBound (slice (HwTargetBad π out tgt N) W m) T
      (preimageRateBound (X := X) (Z := Z) (N + T) G F) := by
  have fb := freshBound_targetBad_of_tgt (tgt := tgt W m) hπ (hF W m) (N + T)
  by_cases hN : dbGrade W ≤ N
  swap
  · have hE : ∀ D, D ∉ slice (HwTargetBad π out tgt N) W m := fun D hD ↦ hN hD.1
    refine ⟨fun D _ _ _ _ z _ ↦ ?_, fun D _ _ _ _ x _ ↦ ?_, fun D _ _ _ _ x _ ↦ ?_⟩ <;>
    · rw [Finset.filter_false_of_mem fun u _ ↦ hE _]
      simp
  have hWh : W.1.size ≤ N := by simp only [dbGrade] at hN; omega
  have hWk : W.2.1.size ≤ N := by simp only [dbGrade] at hN; omega
  have hWk' : W.2.2.size ≤ N := by simp only [dbGrade] at hN; omega
  refine ⟨fun D hD hh hk hk' z hz ↦ ?_, fun D hD hh hk hk' x hx ↦ ?_, fun D hD hh hk hk' x hx ↦ ?_⟩
  · have hU : union W (D.h, D.k, D.k') ∉ TargetBad π out (tgt W m) := fun h ↦ hD ⟨hN, h⟩
    rcases hWz : W.1 z with _ | w
    · have hUz : (union W (D.h, D.k, D.k')).h z = none := by
        change (W.1 z).or (D.h z) = none
        rw [hWz, hz]
        rfl
      refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.2
        (Finset.card_le_card fun u hu ↦ ?_)) _) (fb.h _ hU ((size_or_le W.1 D.h).trans_lt
          (by omega)) ((size_or_le W.2.1 D.k).trans_lt (by omega))
          ((size_or_le W.2.2 D.k').trans_lt (by omega)) z hUz)
      have h2 : union W (Function.update D.h z (some u), D.k, D.k') ∈
          TargetBad π out (tgt W m) := (Finset.mem_filter.1 hu).2.2
      rw [union_updateH W hWz] at h2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
    · rw [Finset.filter_false_of_mem fun u _ hu ↦ hU ?_]
      · simp
      have h2 : union W (Function.update D.h z (some u), D.k, D.k') ∈
          TargetBad π out (tgt W m) := hu.2
      rwa [union_updateH_of_hw W hWz] at h2
  · have hU : union W (D.h, D.k, D.k') ∉ TargetBad π out (tgt W m) := fun h ↦ hD ⟨hN, h⟩
    rcases hWx : W.2.1 x with _ | w
    · have hUx : (union W (D.h, D.k, D.k')).k x = none := by
        change (W.2.1 x).or (D.k x) = none
        rw [hWx, hx]
        rfl
      refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.2
        (Finset.card_le_card fun u hu ↦ ?_)) _) (fb.k _ hU ((size_or_le W.1 D.h).trans_lt
          (by omega)) ((size_or_le W.2.1 D.k).trans_lt (by omega))
          ((size_or_le W.2.2 D.k').trans_lt (by omega)) x hUx)
      have h2 : union W (D.h, Function.update D.k x (some u), D.k') ∈
          TargetBad π out (tgt W m) := (Finset.mem_filter.1 hu).2.2
      rw [union_updateK W hWx] at h2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
    · rw [Finset.filter_false_of_mem fun u _ hu ↦ hU ?_]
      · simp
      have h2 : union W (D.h, Function.update D.k x (some u), D.k') ∈
          TargetBad π out (tgt W m) := hu.2
      rwa [union_updateK_of_hw W hWx] at h2
  · have hU : union W (D.h, D.k, D.k') ∉ TargetBad π out (tgt W m) := fun h ↦ hD ⟨hN, h⟩
    rcases hWx : W.2.2 x with _ | w
    · have hUx : (union W (D.h, D.k, D.k')).k' x = none := by
        change (W.2.2 x).or (D.k' x) = none
        rw [hWx, hx]
        rfl
      refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.2
        (Finset.card_le_card fun u hu ↦ ?_)) _) (fb.k' _ hU ((size_or_le W.1 D.h).trans_lt
          (by omega)) ((size_or_le W.2.1 D.k).trans_lt (by omega))
          ((size_or_le W.2.2 D.k').trans_lt (by omega)) x hUx)
      have h2 : union W (D.h, D.k, Function.update D.k' x (some u)) ∈
          TargetBad π out (tgt W m) := (Finset.mem_filter.1 hu).2.2
      rw [union_updateK' W hWx] at h2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
    · rw [Finset.filter_false_of_mem fun u _ hu ↦ hU ?_]
      · simp
      have h2 : union W (D.h, D.k, Function.update D.k' x (some u)) ∈
          TargetBad π out (tgt W m) := hu.2
      rwa [union_updateK'_of_hw W hWx] at h2

end Generic

end leanSphincs.QuantumGame.Qrpm.Event

end
