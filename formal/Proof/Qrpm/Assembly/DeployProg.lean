module

public import Proof.Qrom.Assembly.DeployMoves

@[expose] public section

/-!
# Programming all three channels: exact label transport

Extends `Qrom.Assembly.Deploy` (the label `(databases, hardwired cells)` of `runtimeR`) from `h`
programs to every program port. Programming a cell discards its database content and hardwires it
(`progEff`, `moves_prog`); a realized template program moves the label accordingly (`runs_prog`).
A list of programs whose values are those of a register `F` stamps `F` on its cells
(`listEff_eq_stamp3`): the databases are erased there, the hardwired cells take the values of `F`,
nothing else changes. The stamp keeps `W ⊆ F`, contains the programmed rows, shrinks the databases,
and keeps the databases free on the rows of `F` not yet hardwired (`sub_stamp3`, `progOf_stamp3`,
`db_sub_stamp3`, `noContact_stamp3`, stated field by field as `Shadow.Sub` / `Shadow.NoContact`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Deploy

open Matrix IPFunctor StaticWave GraphSigner _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

/-! ## Programs and their stamps -/

section prog

variable {X Z : Type} [DecidableEq X] [DecidableEq Z]

/-- Programming a cell: its database content is discarded and the cell is hardwired. -/
def progEff : HwProg X Z → DbReg X Z × Hw X Z → DbReg X Z × Hw X Z
  | .programH z x, c => ((Function.update c.1.1 z none, c.1.2), progUpdate (.programH z x) c.2)
  | .programK x z, c =>
    ((c.1.1, Function.update c.1.2.1 x none, c.1.2.2), progUpdate (.programK x z) c.2)
  | .programK' x z, c =>
    ((c.1.1, c.1.2.1, Function.update c.1.2.2 x none), progUpdate (.programK' x z) c.2)

/-- The effect of a list of programs, run in order. -/
def listEff (cs : List (HwProg X Z)) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  cs.foldl (fun c p ↦ progEff p c) c

theorem listEff_append (l₁ l₂ : List (HwProg X Z)) (c : DbReg X Z × Hw X Z) :
    listEff (l₁ ++ l₂) c = listEff l₂ (listEff l₁ c) := by
  simp only [listEff, List.foldl_append]

theorem foldl_listEff {ι : Type} (P : ι → List (HwProg X Z)) (l : List ι)
    (c : DbReg X Z × Hw X Z) :
    l.foldl (fun c i ↦ listEff (P i) c) c = listEff (l.flatMap P) c := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, List.flatMap_cons, listEff_append]

/-- The `h` cells programmed by `cs`. -/
def cellsH : List (HwProg X Z) → List Z
  | [] => []
  | .programH z _ :: cs => z :: cellsH cs
  | .programK _ _ :: cs => cellsH cs
  | .programK' _ _ :: cs => cellsH cs

/-- The `k` cells programmed by `cs`. -/
def cellsK : List (HwProg X Z) → List X
  | [] => []
  | .programH _ _ :: cs => cellsK cs
  | .programK x _ :: cs => x :: cellsK cs
  | .programK' _ _ :: cs => cellsK cs

/-- The `k'` cells programmed by `cs`. -/
def cellsK' : List (HwProg X Z) → List X
  | [] => []
  | .programH _ _ :: cs => cellsK' cs
  | .programK _ _ :: cs => cellsK' cs
  | .programK' x _ :: cs => x :: cellsK' cs

/-- Stamping `F` on the cells of `cs`: databases erased there, hardwired cells set from `F`. -/
def stamp3 (cs : List (HwProg X Z)) (F : Hw X Z) (c : DbReg X Z × Hw X Z) :
    DbReg X Z × Hw X Z :=
  ((fun z ↦ if z ∈ cellsH cs then none else c.1.1 z,
      fun x ↦ if x ∈ cellsK cs then none else c.1.2.1 x,
      fun x ↦ if x ∈ cellsK' cs then none else c.1.2.2 x),
    (fun z ↦ if z ∈ cellsH cs then F.1 z else c.2.1 z,
      fun x ↦ if x ∈ cellsK cs then F.2.1 x else c.2.2.1 x,
      fun x ↦ if x ∈ cellsK' cs then F.2.2 x else c.2.2.2 x))

/-- **Programs agreeing with `F` stamp `F`.** -/
theorem listEff_eq_stamp3 (F : Hw X Z) (cs : List (HwProg X Z)) (h : ∀ p ∈ cs, ProgOf F p)
    (c : DbReg X Z × Hw X Z) : listEff cs c = stamp3 cs F c := by
  induction cs generalizing c with
  | nil => simp [listEff, stamp3, cellsH, cellsK, cellsK']
  | cons p cs ih =>
    have hp := h p List.mem_cons_self
    have ht := ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq))
    change listEff cs (progEff p c) = _
    rw [ht]
    cases p with
    | programH z x =>
      change F.1 z = some x at hp
      refine Prod.ext (Prod.ext (funext fun a ↦ ?_) rfl) (Prod.ext (funext fun a ↦ ?_) rfl) <;>
        by_cases ha : a = z <;>
        simp [stamp3, progEff, progUpdate, cellsH, cellsK, cellsK', ha, hp]
    | programK x z =>
      change F.2.1 x = some z at hp
      refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun a ↦ ?_) rfl))
        (Prod.ext rfl (Prod.ext (funext fun a ↦ ?_) rfl)) <;>
        by_cases ha : a = x <;>
        simp [stamp3, progEff, progUpdate, cellsH, cellsK, cellsK', ha, hp]
    | programK' x z =>
      change F.2.2 x = some z at hp
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun a ↦ ?_)))
        (Prod.ext rfl (Prod.ext rfl (funext fun a ↦ ?_))) <;>
        by_cases ha : a = x <;>
        simp [stamp3, progEff, progUpdate, cellsH, cellsK, cellsK', ha, hp]

variable (cs : List (HwProg X Z)) (F : Hw X Z) (c : DbReg X Z × Hw X Z)

theorem mem_cellsH {z : Z} {x : X} (h : HwProg.programH z x ∈ cs) : z ∈ cellsH cs := by
  induction cs with
  | nil => cases h
  | cons q cs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · cases q <;> simp only [cellsH] <;>
        first | exact List.mem_cons_of_mem _ (ih hm) | exact ih hm

theorem mem_cellsK {x : X} {z : Z} (h : HwProg.programK x z ∈ cs) : x ∈ cellsK cs := by
  induction cs with
  | nil => cases h
  | cons q cs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · cases q <;> simp only [cellsK] <;>
        first | exact List.mem_cons_of_mem _ (ih hm) | exact ih hm

theorem mem_cellsK' {x : X} {z : Z} (h : HwProg.programK' x z ∈ cs) : x ∈ cellsK' cs := by
  induction cs with
  | nil => cases h
  | cons q cs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.mem_cons_self
    · cases q <;> simp only [cellsK'] <;>
        first | exact List.mem_cons_of_mem _ (ih hm) | exact ih hm

/-- **Every programmed row is hardwired** after the stamp, with its value in `F`. -/
theorem progOf_stamp3 {p : HwProg X Z} (hp : p ∈ cs) (hF : ProgOf F p) :
    ProgOf (stamp3 cs F c).2 p := by
  cases p with
  | programH z x =>
    change (if z ∈ cellsH cs then F.1 z else c.2.1 z) = some x
    rw [ite_eq_left (mem_cellsH cs hp)]
    exact hF
  | programK x z =>
    change (if x ∈ cellsK cs then F.2.1 x else c.2.2.1 x) = some z
    rw [ite_eq_left (mem_cellsK cs hp)]
    exact hF
  | programK' x z =>
    change (if x ∈ cellsK' cs then F.2.2 x else c.2.2.2 x) = some z
    rw [ite_eq_left (mem_cellsK' cs hp)]
    exact hF

/-- `W` is inside `F` in all three channels (`Shadow.Sub W F`, field by field). -/
def Within (W F : DbReg X Z) : Prop :=
  (∀ z w, W.1 z = some w → F.1 z = some w) ∧ (∀ x a, W.2.1 x = some a → F.2.1 x = some a) ∧
    ∀ x a, W.2.2 x = some a → F.2.2 x = some a

/-- The databases `D` hold no cell at a key `F` holds and `W` does not
(`Shadow.NoContact F W D`, field by field). -/
def Free (F W D : DbReg X Z) : Prop :=
  (∀ z, W.1 z = none → F.1 z ≠ none → D.1 z = none) ∧
    (∀ x, W.2.1 x = none → F.2.1 x ≠ none → D.2.1 x = none) ∧
    ∀ x, W.2.2 x = none → F.2.2 x ≠ none → D.2.2 x = none

/-- **Every hardwired cell stays in `F`.** -/
theorem within_stamp3 (h : Within c.2 F) : Within (stamp3 cs F c).2 F := by
  refine ⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩
  · by_cases hm : z ∈ cellsH cs
    · simpa [stamp3, hm] using hz
    · exact h.1 z w (by simpa [stamp3, hm] using hz)
  · by_cases hm : x ∈ cellsK cs
    · simpa [stamp3, hm] using hx
    · exact h.2.1 x a (by simpa [stamp3, hm] using hx)
  · by_cases hm : x ∈ cellsK' cs
    · simpa [stamp3, hm] using hx
    · exact h.2.2 x a (by simpa [stamp3, hm] using hx)

/-- **The hardwired cells only grow** (inside `F`). -/
theorem within_stamp3_self (h : Within c.2 F) : Within c.2 (stamp3 cs F c).2 := by
  refine ⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩
  · by_cases hm : z ∈ cellsH cs
    · simpa [stamp3, hm] using h.1 z w hz
    · simpa [stamp3, hm] using hz
  · by_cases hm : x ∈ cellsK cs
    · simpa [stamp3, hm] using h.2.1 x a hx
    · simpa [stamp3, hm] using hx
  · by_cases hm : x ∈ cellsK' cs
    · simpa [stamp3, hm] using h.2.2 x a hx
    · simpa [stamp3, hm] using hx

/-- **The live databases shrink**: the stamp only erases database cells. -/
theorem db_within_stamp3 : Within (stamp3 cs F c).1 c.1 := by
  refine ⟨fun z w hz ↦ ?_, fun x a hx ↦ ?_, fun x a hx ↦ ?_⟩
  · by_cases hm : z ∈ cellsH cs
    · simp [stamp3, hm] at hz
    · simpa [stamp3, hm] using hz
  · by_cases hm : x ∈ cellsK cs
    · simp [stamp3, hm] at hx
    · simpa [stamp3, hm] using hx
  · by_cases hm : x ∈ cellsK' cs
    · simp [stamp3, hm] at hx
    · simpa [stamp3, hm] using hx

/-- **No contact persists**: free on the rows of `F` not hardwired before, the databases are
free on those not hardwired after. -/
theorem free_stamp3 (h : Free F c.2 c.1) : Free F (stamp3 cs F c).2 (stamp3 cs F c).1 := by
  refine ⟨fun z hw hF ↦ ?_, fun x hw hF ↦ ?_, fun x hw hF ↦ ?_⟩
  · by_cases hm : z ∈ cellsH cs
    · simp [stamp3, hm]
    · simp only [stamp3, hm, ite_false] at hw ⊢
      exact h.1 z hw hF
  · by_cases hm : x ∈ cellsK cs
    · simp [stamp3, hm]
    · simp only [stamp3, hm, ite_false] at hw ⊢
      exact h.2.1 x hw hF
  · by_cases hm : x ∈ cellsK' cs
    · simp [stamp3, hm]
    · simp only [stamp3, hm, ite_false] at hw ⊢
      exact h.2.2 x hw hF

end prog

/-! ## Program ports on the comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M)

private theorem eq_of_one_ne {n : Type} [DecidableEq n] {a b : n}
    (h : (1 : Matrix n n ℂ) a b ≠ 0) : a = b := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

private theorem eq_of_discard_ne {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] {a : A} {o : Option Y}
    {D' D : Database A Y} (h : cellDiscard a o D' D ≠ 0) : D' = Function.update D a none := by
  by_contra hne
  exact h (ite_eq_right fun h ↦ hne h.2)

/-- **Every program port moves the label by its effect.** -/
theorem moves_prog (c : HwProg X Z) :
    MovesR m₀ ((runtimeR (X := X) (Z := Z) (S := S) (M := M) m₀).step (.inl (.inr c)))
      (progEff c) := by
  cases c with
  | programH z y => exact moves_progStep m₀ z y
  | programK x y =>
    refine moves_conj (α := Option Z × Option Z) _ (hwProgKraus (M := Finset S × M) (.programK x y))
      (fun r ↦ runtime2_branch m₀ (.inr (.programK x y)) r) (sum_programKrausK x y)
      fun r q p h ↦ ?_
    obtain ⟨u', s'⟩ := q
    obtain ⟨u, s⟩ := p
    have h2 := (one_kronecker_ne_zero h).2
    have hc := clsKraus_ne_zero_cls h2
    simp only [programKrausK] at h2 hc
    erw [clsKraus_apply, ite_eq_left hc] at h2
    rw [kroneckerMap_apply] at h2
    have h1 := eq_of_one_ne (left_ne_zero_of_mul h2)
    have h3 := right_ne_zero_of_mul h2
    rw [kroneckerMap_apply] at h3
    have hd := eq_of_discard_ne (left_ne_zero_of_mul h3)
    have ho := eq_of_one_ne (right_ne_zero_of_mul h3)
    change (s'.1, s'.2.1) = ((s.1.1, Function.update s.1.2.1 x none, s.1.2.2),
      (s.2.1.1, Function.update s.2.1.2.1 x (some y), s.2.1.2.2))
    rw [hc.2, ← h1, ← hd, ← ho]
  | programK' x y =>
    refine moves_conj (α := Option Z × Option Z) _
      (hwProgKraus (M := Finset S × M) (.programK' x y))
      (fun r ↦ runtime2_branch m₀ (.inr (.programK' x y)) r) (sum_programKrausK' x y)
      fun r q p h ↦ ?_
    obtain ⟨u', s'⟩ := q
    obtain ⟨u, s⟩ := p
    have h2 := (one_kronecker_ne_zero h).2
    have hc := clsKraus_ne_zero_cls h2
    simp only [programKrausK'] at h2 hc
    erw [clsKraus_apply, ite_eq_left hc] at h2
    rw [kroneckerMap_apply] at h2
    have h1 := eq_of_one_ne (left_ne_zero_of_mul h2)
    have h3 := right_ne_zero_of_mul h2
    rw [kroneckerMap_apply] at h3
    have ho := eq_of_one_ne (left_ne_zero_of_mul h3)
    have hd := eq_of_discard_ne (right_ne_zero_of_mul h3)
    change (s'.1, s'.2.1) = ((s.1.1, s.1.2.1, Function.update s.1.2.2 x none),
      (s.2.1.1, s.2.1.2.1, Function.update s.2.1.2.2 x (some y)))
    rw [hc.2, ← h1, ← hd, ← ho]

variable {B : QReg} {α : Type} {g g' : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}

theorem Runs.congr {x : QComp (tmplSpec X Z S D M good) B B α} (h : Runs v m₀ x g)
    (hg : ∀ c, g c = g' c) : Runs v m₀ x g' := by
  rwa [← funext hg]

/-- **A realized program port moves the label by its effect.** -/
theorem runs_prog (p : LazyProg X Z S D) (hp : good p) {k : QComp (tmplSpec X Z S D M good) B B α}
    (hk : Runs v m₀ k g) : Runs v m₀ (progThen p hp k) (g ∘ progEff (p.realize v)) := by
  unfold Runs
  have he : realizeT v (progThen p hp k) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (.inl (.inr (p.realize v))) B (Equiv.uniqueProd B Unit).symm).bind fun _ ↦
          (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out (.inl (.inr (p.realize v))) × B))
            (B := B) (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦
              realizeT v k := by
    cases p <;> rfl
  erw [he, run₂_query_bind]
  refine (moves_queryStep m₀ _ B _ (moves_prog m₀ _)).bind fun _ ↦ ?_
  erw [run₂_act_bind]
  exact (moves_relabel_frame m₀ _).bind fun _ ↦ hk

end runtime

end leanSphincs.QuantumGame.Qrom.Assembly.Deploy
