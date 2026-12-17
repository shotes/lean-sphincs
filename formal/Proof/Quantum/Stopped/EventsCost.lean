module

public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Stopped.Basic
public import Proof.Quantum.Bounds.Scalar

@[expose] public section

/-! # Aggregating event costs: selected and fixed targets

The charged meetings of the event analysis are of two kinds, which must not be mixed.

* **Qualifying selections** (`Target.selected w`): a meeting whose target is picked by a selection
  that qualifies at rate `α`; it costs `1/α` times its selection weight `w` times the cell fraction
  `u`.
* **Fresh fixed targets** (`Target.fixed`): a meeting with a target fixed before a fresh uniform
  value is drawn; it costs `u = 2^-160` (`avg_flag_eq_base`, `avg_flag_mem_base_le`), with no `1/α`.

`avg_flag_targets_le`: the averaged union of the meetings of a list is at most
`(1/α) · (∑ selected weights) · u + #fixed · u` (`sum_cost`); the selection factor multiplies only
the selected part.

`CostLedger` keeps the costs of the stages separate in the order of Gate 0:
`classical = (√(selection + jump) + √recorded)² + program`,
`event = (fresh + verifier + √(classical + linear))² + errors`,
`total = (√event + hidden + reads + scan + comparisons + √bad)²`. Every combination is monotone in
every component (`CostLedger.total_mono`), and a target list enters only through its selected part in
`selection` and its fixed part in `recorded` (`CostLedger.addTargets`, `CostLedger.total_addTargets_mono`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Stopped

/-! ### Selected and fixed targets -/

/-- The kind of a charged meeting. -/
inductive Target
  /-- A qualifying selection with selection weight `w`. -/
  | selected (w : ℝ≥0∞)
  /-- A fresh fixed target. -/
  | fixed

namespace Target

/-- The cost of a meeting at selection factor `invα` and cell fraction `u`. -/
noncomputable def cost (invα u : ℝ≥0∞) : Target → ℝ≥0∞
  | selected w => invα * w * u
  | fixed => u

/-- The selection weight of a meeting, `0` for a fixed target. -/
def weight : Target → ℝ≥0∞
  | selected w => w
  | fixed => 0

/-- `1` for a fixed target, `0` for a selection. -/
def isFixed : Target → ℕ
  | selected _ => 0
  | fixed => 1

end Target

/-- The total selection weight of a list. -/
def selWeight (L : List Target) : ℝ≥0∞ := (L.map Target.weight).sum

/-- The number of fixed targets of a list. -/
def fixedCount (L : List Target) : ℕ := (L.map Target.isFixed).sum

/-- **The costs separate**: `1/α` multiplies the selection weights only. -/
theorem sum_cost (invα u : ℝ≥0∞) (L : List Target) :
    (L.map (Target.cost invα u)).sum = invα * selWeight L * u + fixedCount L * u := by
  induction L with
  | nil => simp [selWeight, fixedCount]
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, ih, selWeight, fixedCount]
    cases t with
    | selected w => simp only [Target.cost, Target.weight, Target.isFixed]; push_cast; ring
    | fixed => simp only [Target.cost, Target.weight, Target.isFixed]; push_cast; ring

variable {Θ : Type} [Fintype Θ] [Nonempty Θ]

/-- **Union aggregation.** If each meeting of the list has averaged probability at most the cost
of its kind, the averaged union is at most `(1/α) · (∑ selected weights) · u + #fixed · u`. -/
theorem avg_flag_targets_le {T : Type} (L : List T) (kind : T → Target) (P : T → Θ → Prop)
    (invα u : ℝ≥0∞) (hp : ∀ x ∈ L, avg (fun θ ↦ flag (P x θ)) ≤ (kind x).cost invα u) :
    avg (fun θ ↦ flag (∃ x ∈ L, P x θ)) ≤
      invα * selWeight (L.map kind) * u + fixedCount (L.map kind) * u := by
  rw [← sum_cost]
  induction L with
  | nil => simp [avg_const]
  | cons x xs ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, List.map_cons,
      List.sum_cons]
    refine avg_flag_union.trans (add_le_add (hp x List.mem_cons_self) ?_)
    simpa [List.map_map] using ih fun y hy ↦ hp y (List.mem_cons_of_mem _ hy)

/-! ### The fresh fixed-target cost of a base -/

theorem card_base : Fintype.card Base = 2 ^ 160 := by
  rw [Fintype.card_congr (BitVec.equivFin (m := 160)).toEquiv, Fintype.card_fin]

/-- **A fresh base meets a fixed target with probability `2^-160`.** -/
theorem avg_flag_eq_base (b₀ : Base) : avg (fun b : Base ↦ flag (b = b₀)) = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  unfold avg
  rw [Finset.sum_eq_single (f := fun b : Base ↦ flag (b = b₀)) b₀ (fun b _ hb ↦ flag_false hb)
    (fun h ↦ absurd (Finset.mem_univ b₀) h), flag_true rfl, mul_one, card_base]
  norm_num

/-- A fresh base meets a fixed set of `c` targets with probability at most `c · 2^-160`. -/
theorem avg_flag_mem_base_le (s : Finset Base) :
    avg (fun b : Base ↦ flag (b ∈ s)) ≤ s.card * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have h := avg_flag_targets_le (Θ := Base) s.toList (fun _ ↦ Target.fixed) (fun b₀ b ↦ b = b₀)
    0 (2 ^ 160 : ℝ≥0∞)⁻¹ fun b₀ _ ↦ (avg_flag_eq_base b₀).le
  have hc : fixedCount (s.toList.map fun _ ↦ Target.fixed) = s.card := by
    simp [fixedCount, Target.isFixed]
  rw [hc, zero_mul, zero_mul, zero_add] at h
  refine le_trans (avg_mono fun b ↦ flag_mono fun hb ↦ ⟨b, Finset.mem_toList.mpr hb, rfl⟩) h

/-! ### The staged ledger -/

namespace CostLedger

/-- Componentwise order. -/
def Le (a b : CostLedger) : Prop :=
  a.selection ≤ b.selection ∧ a.jump ≤ b.jump ∧ a.recorded ≤ b.recorded ∧ a.program ≤ b.program ∧
    a.fresh ≤ b.fresh ∧ a.verifier ≤ b.verifier ∧ a.linear ≤ b.linear ∧ a.errors ≤ b.errors ∧
    a.hidden ≤ b.hidden ∧ a.reads ≤ b.reads ∧ a.scan ≤ b.scan ∧ a.comparisons ≤ b.comparisons ∧
    a.bad ≤ b.bad

theorem classical_mono {a b : CostLedger} (h : a.Le b) : a.classical ≤ b.classical := by
  obtain ⟨hs, hj, hr, hp, -⟩ := h
  unfold classical
  gcongr

theorem event_mono {a b : CostLedger} (h : a.Le b) : a.event ≤ b.event := by
  have hc := classical_mono h
  obtain ⟨-, -, -, -, hf, hv, hl, he, -⟩ := h
  unfold event
  gcongr

/-- **Monotonicity**: bounding every component bounds the total. -/
theorem total_mono {a b : CostLedger} (h : a.Le b) : a.total ≤ b.total := by
  have he := event_mono h
  obtain ⟨-, -, -, -, -, -, -, -, hh, hr, hs, hc, hb⟩ := h
  unfold total
  gcongr

/-- Charge a list of targets: its selected part to `selection` (at `1/α`), its fixed part to
`recorded` (at `u`, no `1/α`). -/
noncomputable def addTargets (l : CostLedger) (invα u : ℝ≥0∞) (L : List Target) : CostLedger :=
  { l with
    selection := l.selection + invα * selWeight L * u
    recorded := l.recorded + fixedCount L * u }

theorem le_refl' (l : CostLedger) : l.Le l := by
  unfold Le
  simp only [le_refl, and_self]

/-- Bounding the selected weights and the number of fixed targets bounds the total. -/
theorem total_addTargets_mono (l : CostLedger) {invα u : ℝ≥0∞} {L L' : List Target}
    (hw : selWeight L ≤ selWeight L') (hf : fixedCount L ≤ fixedCount L') :
    (l.addTargets invα u L).total ≤ (l.addTargets invα u L').total := by
  refine total_mono ?_
  obtain ⟨-, hj, -, hp, hfr, hv, hl, he, hh, hr, hs, hc, hb⟩ := le_refl' l
  refine ⟨?_, hj, ?_, hp, hfr, hv, hl, he, hh, hr, hs, hc, hb⟩
  · exact add_le_add le_rfl (by gcongr)
  · exact add_le_add le_rfl (by gcongr)

end CostLedger

end leanSphincs.QuantumGame.Stopped
