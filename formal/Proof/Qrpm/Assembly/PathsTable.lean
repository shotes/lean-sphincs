module

public import Proof.Quantum.Games.Compare

@[expose] public section

/-!
# The masked shifted table law

An honest computation against a uniform function `H : D → Y` (`Y` an additive group) reads, at
each position `s`, the cell `cell s y` and produces the value `y s = off s y + H (cell s y)`; the
cell and the shift read only the values at the predecessors of `s` (well founded). Unlike a lazy
table the cells need not be distinct for every `y`: they are distinct on the **mask** `Inj y`.

* `tab H`: the honest values (`tab_eq`), the only consistent assignment (`tab_unique`).
* `fillV y H`: `H` with the cell of every `s` overwritten so that the computation returns `y s`;
  on the mask its table is `y` (`tab_fillV`).
* `maskEquiv`: on the mask, `(y, H) ↦ (fillV y H, H ∘ cell · y)` is a bijection onto the pairs
  `(H', u)` whose table is on the mask.
* **The law** `avg_mask`: averaging over uniform `H` on the mask of its table is averaging over
  uniform values `y` on the mask of the run against `fillV y H`; `avg_flag_not_tab`: the mask fails
  for the honest table of a uniform function exactly as often as for uniform values.
-/

namespace leanSphincs.QuantumGame.Qrpm.Paths

open scoped ENNReal

/-- A ranked computation whose position `s` produces `off s y + H (cell s y)`. -/
structure MaskTable (Pos D Y : Type) [AddCommGroup Y] where
  /-- The input read at position `s`, given the values `y`. -/
  cell : Pos → (Pos → Y) → D
  /-- The shift added to the read answer. -/
  off : Pos → (Pos → Y) → Y
  /-- `pre s' s`: position `s'` precedes `s`. -/
  pre : Pos → Pos → Prop
  wf : WellFounded pre
  /-- The cell and the shift of `s` read only the values at the predecessors of `s`. -/
  dep : ∀ s y y', (∀ s', pre s' s → y s' = y' s') → cell s y = cell s y' ∧ off s y = off s y'

theorem sum_flag_mul {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → ℝ≥0∞) :
    ∑ x, flag (P x) * f x = ∑ x : {x // P x}, f x.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : P x
  · simp [h]
  · simp [h]

namespace MaskTable

variable {Pos D Y : Type} [AddCommGroup Y] (T : MaskTable Pos D Y)

/-- The mask: the cells of distinct positions differ. -/
def Inj (y : Pos → Y) : Prop := Function.Injective fun s ↦ T.cell s y

/-- `H` with the cell of each `s` overwritten by `w s`. -/
noncomputable def fill (y w : Pos → Y) (H : D → Y) : D → Y := fun z ↦
  @dite _ (∃ s, T.cell s y = z) (Classical.propDecidable _) (fun h ↦ w h.choose) fun _ ↦ H z

variable {T}

theorem fill_cell {y : Pos → Y} (hy : T.Inj y) (w : Pos → Y) (H : D → Y) (s : Pos) :
    T.fill y w H (T.cell s y) = w s := by
  have h : ∃ s', T.cell s' y = T.cell s y := ⟨s, rfl⟩
  unfold fill
  rw [dite_eq_left h, hy h.choose_spec]

theorem fill_of_forall_ne {y w : Pos → Y} {H : D → Y} {z : D} (hz : ∀ s, T.cell s y ≠ z) :
    T.fill y w H z = H z := by
  unfold fill
  rw [dite_eq_right]
  rintro ⟨s, hs⟩
  exact hz s hs

theorem fill_fill {y : Pos → Y} (hy : T.Inj y) (w w' : Pos → Y) (H : D → Y) :
    T.fill y w (T.fill y w' H) = T.fill y w H := by
  funext z
  by_cases hz : ∃ s, T.cell s y = z
  · obtain ⟨s, rfl⟩ := hz
    rw [fill_cell hy, fill_cell hy]
  · push Not at hz
    rw [fill_of_forall_ne hz, fill_of_forall_ne hz, fill_of_forall_ne hz]

theorem fill_of_cell {y w : Pos → Y} (hy : T.Inj y) {H : D → Y}
    (hH : ∀ s, H (T.cell s y) = w s) : T.fill y w H = H := by
  funext z
  by_cases hz : ∃ s, T.cell s y = z
  · obtain ⟨s, rfl⟩ := hz
    rw [fill_cell hy, hH]
  · push Not at hz
    rw [fill_of_forall_ne hz]

variable (T)

/-- **The honest values** `y s = off s y + H (cell s y)`, by well-founded recursion. -/
noncomputable def tab (H : D → Y) : Pos → Y :=
  T.wf.fix fun s ih ↦
    T.off s (fun s' ↦ @dite _ (T.pre s' s) (Classical.propDecidable _) (fun h ↦ ih s' h) fun _ ↦ 0) +
      H (T.cell s fun s' ↦
        @dite _ (T.pre s' s) (Classical.propDecidable _) (fun h ↦ ih s' h) fun _ ↦ 0)

theorem tab_eq (H : D → Y) (s : Pos) : T.tab H s = T.off s (T.tab H) + H (T.cell s (T.tab H)) := by
  have hd := T.dep s (fun s' ↦ @dite _ (T.pre s' s) (Classical.propDecidable _)
    (fun _ ↦ T.tab H s') fun _ ↦ 0) (T.tab H) fun s' hs' ↦ dite_eq_left hs'
  refine (WellFounded.fix_eq T.wf _ s).trans ?_
  exact congrArg₂ (fun a b ↦ a + H b) hd.2 hd.1

variable {T}

/-- **The table is the only consistent assignment.** -/
theorem tab_unique {H : D → Y} {y : Pos → Y} (hy : ∀ s, T.off s y + H (T.cell s y) = y s) :
    T.tab H = y :=
  funext fun s ↦ T.wf.induction (C := fun s ↦ T.tab H s = y s) s fun s ih ↦ by
    obtain ⟨h1, h2⟩ := T.dep s _ _ ih
    rw [tab_eq, h1, h2, hy s]

/-- The function whose honest values are `y`, on the mask. -/
noncomputable def fillV (T : MaskTable Pos D Y) (y : Pos → Y) (H : D → Y) : D → Y :=
  T.fill y (fun s ↦ y s - T.off s y) H

theorem tab_fillV {y : Pos → Y} (hy : T.Inj y) (H : D → Y) : T.tab (T.fillV y H) = y :=
  tab_unique fun s ↦ by rw [fillV, fill_cell hy, add_sub_cancel]

theorem cell_tab (H : D → Y) (s : Pos) : H (T.cell s (T.tab H)) = T.tab H s - T.off s (T.tab H) :=
  eq_sub_of_add_eq' (T.tab_eq H s).symm

variable (T)

/-- **On the mask, overwriting and reading back is a bijection.** -/
noncomputable def maskEquiv :
    {p : (Pos → Y) × (D → Y) // T.Inj p.1} ≃ {q : (D → Y) × (Pos → Y) // T.Inj (T.tab q.1)} where
  toFun p := ⟨(T.fillV p.1.1 p.1.2, fun s ↦ p.1.2 (T.cell s p.1.1)), by
    change T.Inj (T.tab (T.fillV p.1.1 p.1.2))
    rw [tab_fillV p.2]
    exact p.2⟩
  invFun q := ⟨(T.tab q.1.1, T.fill (T.tab q.1.1) q.1.2 q.1.1), q.2⟩
  left_inv p := by
    obtain ⟨⟨y, H⟩, hy⟩ := p
    refine Subtype.ext (Prod.ext (tab_fillV hy H) ?_)
    change T.fill (T.tab (T.fillV y H)) (fun s ↦ H (T.cell s y)) (T.fillV y H) = H
    rw [tab_fillV hy, fillV, fill_fill hy]
    exact fill_of_cell hy fun _ ↦ rfl
  right_inv q := by
    obtain ⟨⟨H, u⟩, hq⟩ := q
    refine Subtype.ext (Prod.ext ?_ (funext fun s ↦ fill_cell hq u H s))
    show T.fillV (T.tab H) (T.fill (T.tab H) u H) = H
    rw [fillV, fill_fill hq]
    exact fill_of_cell hq fun s ↦ cell_tab (T := T) H s

variable [Fintype Pos] [DecidableEq Pos] [Fintype D] [DecidableEq D] [Fintype Y]

/-- **The masked sum law**: every function whose table is on the mask arises `|Y|^|Pos|` times. -/
theorem sum_mask (F : (Pos → Y) → (D → Y) → ℝ≥0∞) :
    ∑ y, ∑ H, flag (T.Inj y) * F y (T.fillV y H) =
      (Fintype.card (Pos → Y) : ℝ≥0∞) * ∑ H, flag (T.Inj (T.tab H)) * F (T.tab H) H := by
  classical
  calc ∑ y, ∑ H, flag (T.Inj y) * F y (T.fillV y H)
      = ∑ p : (Pos → Y) × (D → Y), flag (T.Inj p.1) * F p.1 (T.fillV p.1 p.2) :=
        (Fintype.sum_prod_type' _).symm
    _ = ∑ p : {p : (Pos → Y) × (D → Y) // T.Inj p.1}, F p.1.1 (T.fillV p.1.1 p.1.2) :=
        sum_flag_mul _ _
    _ = ∑ p : {p : (Pos → Y) × (D → Y) // T.Inj p.1},
          (fun q : {q : (D → Y) × (Pos → Y) // T.Inj (T.tab q.1)} ↦ F (T.tab q.1.1) q.1.1)
            (T.maskEquiv p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change _ = F (T.tab (T.fillV p.1.1 p.1.2)) (T.fillV p.1.1 p.1.2)
        rw [tab_fillV p.2]
    _ = ∑ q : {q : (D → Y) × (Pos → Y) // T.Inj (T.tab q.1)}, F (T.tab q.1.1) q.1.1 := by
        convert (T.maskEquiv).sum_comp (fun q ↦ F (T.tab q.1.1) q.1.1)
    _ = ∑ q : (D → Y) × (Pos → Y), flag (T.Inj (T.tab q.1)) * F (T.tab q.1) q.1 :=
        (sum_flag_mul (fun q : (D → Y) × (Pos → Y) ↦ T.Inj (T.tab q.1))
          (fun q ↦ F (T.tab q.1) q.1)).symm
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The masked table law.** -/
theorem avg_mask (F : (Pos → Y) → (D → Y) → ℝ≥0∞) :
    avg (fun y ↦ flag (T.Inj y) * avg fun H ↦ F y (T.fillV y H)) =
      avg fun H ↦ flag (T.Inj (T.tab H)) * F (T.tab H) H := by
  have hc : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (Pos → Y) := Fintype.card_pos
    exact_mod_cast this.ne'
  have key : (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * Fintype.card (Pos → Y) = 1 :=
    ENNReal.inv_mul_cancel hc (by simp)
  simp only [avg]
  calc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
        ∑ y, flag (T.Inj y) * ((Fintype.card (D → Y) : ℝ≥0∞)⁻¹ * ∑ H, F y (T.fillV y H))
      = (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ((Fintype.card (D → Y) : ℝ≥0∞)⁻¹ *
          ∑ y, ∑ H, flag (T.Inj y) * F y (T.fillV y H)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ ↦ ?_
        ring
    _ = _ := by
        rw [sum_mask]
        calc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ((Fintype.card (D → Y) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (Pos → Y) : ℝ≥0∞) *
                ∑ H, flag (T.Inj (T.tab H)) * F (T.tab H) H))
            = ((Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * Fintype.card (Pos → Y)) *
                ((Fintype.card (D → Y) : ℝ≥0∞)⁻¹ *
                  ∑ H, flag (T.Inj (T.tab H)) * F (T.tab H) H) := by ring
          _ = _ := by rw [key, one_mul]

/-- The law for a test of the function alone. -/
theorem avg_mask_fn (f : (D → Y) → ℝ≥0∞) :
    avg (fun H ↦ flag (T.Inj (T.tab H)) * f H) =
      avg fun y ↦ flag (T.Inj y) * avg fun H ↦ f (T.fillV y H) :=
  (T.avg_mask fun _ H ↦ f H).symm

/-- **The bad mass of the honest table is the bad mass of uniform values.** -/
theorem avg_flag_not_tab :
    avg (fun H ↦ flag (¬T.Inj (T.tab H))) = avg fun y ↦ flag (¬T.Inj y) := by
  have one {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
      avg (fun x ↦ flag (P x)) + avg (fun x ↦ flag (¬P x)) = 1 := by
    rw [← avg_add, ← avg_const (T := α) 1]
    refine avg_congr fun x ↦ ?_
    by_cases h : P x
    · rw [flag_true h, flag_false (not_not.mpr h), add_zero]
    · rw [flag_false h, flag_true h, zero_add]
  have e : avg (fun H ↦ flag (T.Inj (T.tab H))) = avg fun y ↦ flag (T.Inj y) := by
    have := T.avg_mask fun _ _ ↦ 1
    simp only [mul_one, avg_const] at this
    exact this.symm
  have hfin : avg (fun H ↦ flag (T.Inj (T.tab H))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le fun H ↦
      show flag (T.Inj (T.tab H)) ≤ 1 by by_cases h : T.Inj (T.tab H) <;> simp [h])
  have h1 := one fun H : D → Y ↦ T.Inj (T.tab H)
  have h2 := one fun y : Pos → Y ↦ T.Inj y
  rw [← e] at h2
  exact (ENNReal.add_right_inj hfin).mp (h1.trans h2.symm)

end MaskTable

end leanSphincs.QuantumGame.Qrpm.Paths
