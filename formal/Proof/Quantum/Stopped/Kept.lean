module

public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-! Stopped kept-view law on fresh uniform functions. A scan reads distinct cells of a uniform
`f : D → Y` until the first hit. The full transcript, including every rejected cell, has the
explicit law `trLaw`. With uniform accepted fibers, the kept view is `none` with probability
`miss ^ n` and otherwise uniform, jointly with the exact stopping time. -/

namespace leanSphincs.QuantumGame.Stopped

open scoped ENNReal

variable {D Y V : Type}

/-- Every accepted view has the same number `c` of accepting preimages. -/
def Fibers (hit : Y → Bool) (view : Y → V) (c : ℕ) : Prop :=
  ∀ v, Nat.card {y // hit y = true ∧ view y = v} = c

/-- Probability that one fresh uniform cell is rejected. -/
noncomputable def miss [Fintype Y] (hit : Y → Bool) : ℝ≥0∞ :=
  avg fun y ↦ if hit y then 0 else 1

/-- Exact law of the stopped transcript on distinct fresh cells. -/
noncomputable def trLaw [Fintype Y] (hit : Y → Bool) :
    List D → (List (D × Y) → ℝ≥0∞) → ℝ≥0∞
  | [], G => G []
  | d :: ds, G => avg fun y ↦ if hit y then G [(d, y)] else trLaw hit ds fun tr ↦ G ((d, y) :: tr)

theorem grindR_congr (hit : Y → Bool) {f f' : D → Y} :
    ∀ {ds : List D}, (∀ d ∈ ds, f d = f' d) → grindR hit f ds = grindR hit f' ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : f d = f' d := h d List.mem_cons_self
    have ht : grindR hit f ds = grindR hit f' ds :=
      grindR_congr hit fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [grindR, hd, ht]

theorem kept_cons (hit : Y → Bool) (view : Y → V) (d : D) (y : Y) (tr : List (D × Y)) :
    kept hit view ((d, y) :: tr) = if hit y then some (view y) else kept hit view tr := by
  cases h : hit y <;> simp [kept, accepted, h]

section fresh

variable [Fintype Y] [Nonempty Y]

theorem miss_le_one (hit : Y → Bool) : miss hit ≤ 1 :=
  avg_le fun y ↦ by split <;> simp

theorem one_sub_miss (hit : Y → Bool) : 1 - miss hit = avg fun y ↦ if hit y then 1 else 0 := by
  refine ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top (miss_le_one hit)) ?_
  calc (1 : ℝ≥0∞) = avg fun _ : Y ↦ (1 : ℝ≥0∞) := (avg_const 1).symm
    _ = _ := by
      rw [miss, ← avg_add]
      exact avg_congr fun y ↦ by cases hit y <;> simp

/-- Split a fresh cell's value off the rejection probability. -/
theorem avg_ite_hit (hit : Y → Bool) (a : Y → ℝ≥0∞) (b : ℝ≥0∞) :
    avg (fun y ↦ if hit y then a y else b) =
      avg (fun y ↦ if hit y then a y else 0) + miss hit * b := by
  rw [miss, mul_comm, ← avg_mul, ← avg_add]
  exact avg_congr fun y ↦ by cases hit y <;> simp

theorem sum_hit_view [Fintype V] {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    (h : V → ℝ≥0∞) : ∑ y, (if hit y then h (view y) else 0) = c * ∑ v, h v := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise (Finset.univ.filter fun y ↦ hit y = true) view,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.filter_filter]
  have hcard : (Finset.univ.filter fun y ↦ hit y = true ∧ view y = v).card = c := by
    rw [← hc v, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2.2], Finset.sum_const,
    hcard, nsmul_eq_mul]

/-- With uniform accepted fibers, an accepted view is uniform. -/
theorem avg_hit_view [Fintype V] {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    (h : V → ℝ≥0∞) :
    avg (fun y ↦ if hit y then h (view y) else 0) = (1 - miss hit) * avg h := by
  have h1 := sum_hit_view hc fun _ ↦ (1 : ℝ≥0∞)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  rw [one_sub_miss, avg, avg, avg, sum_hit_view hc, h1]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hV0 : (Fintype.card V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc (Fintype.card Y : ℝ≥0∞)⁻¹ * (c * ∑ v, h v)
      = (Fintype.card Y : ℝ≥0∞)⁻¹ * (c * ((Fintype.card V : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹)) *
          ∑ v, h v := by
        rw [ENNReal.mul_inv_cancel hV0 (ENNReal.natCast_ne_top _), mul_one, mul_assoc]
    _ = _ := by ring

variable [Fintype D] [DecidableEq D]

/-- Resampling one coordinate of a uniform function preserves its average. -/
theorem avg_update (d : D) (Φ : (D → Y) → ℝ≥0∞) :
    avg Φ = avg fun y ↦ avg fun f ↦ Φ (Function.update f d y) := by
  let e := Equiv.piSplitAt d fun _ : D ↦ Y
  have hu : ∀ y y' (r : {j // j ≠ d} → Y),
      Function.update (e.symm (y', r)) d y = e.symm (y, r) := by
    intro y y' r
    funext j
    by_cases hj : j = d
    · subst hj
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, Function.update, hj]
  rw [← avg_equiv e.symm Φ, avg_prod]
  refine avg_congr fun y ↦ ?_
  rw [← avg_equiv e.symm, avg_prod]
  simp only [hu]
  rw [avg_const]

/-- One step of a scan on a fresh cell: its value is uniform and independent of the rest. -/
theorem avg_grindR_cons (hit : Y → Bool) {d : D} {ds : List D} (hd : d ∉ ds)
    (G : (D → Y) → List (D × Y) → ℝ≥0∞) :
    avg (fun f ↦ G f (grindR hit f (d :: ds))) =
      avg fun y ↦ avg fun f ↦
        G (Function.update f d y) ((d, y) :: if hit y then [] else grindR hit f ds) := by
  rw [avg_update d]
  refine avg_congr fun y ↦ avg_congr fun f ↦ ?_
  have hr : grindR hit (Function.update f d y) ds = grindR hit f ds :=
    grindR_congr hit fun x hx ↦ Function.update_of_ne (fun h ↦ hd (by rwa [← h])) _ _
  simp only [grindR, Function.update_self, hr]

/-- **Exact stopped-transcript law**, including every rejected cell. -/
theorem avg_grindR (hit : Y → Bool) :
    ∀ {ds : List D}, ds.Nodup → ∀ G : List (D × Y) → ℝ≥0∞,
      avg (fun f ↦ G (grindR hit f ds)) = trLaw hit ds G
  | [], _, G => by simp only [grindR, trLaw, avg_const]
  | d :: ds, hds, G => by
    rw [List.nodup_cons] at hds
    rw [avg_grindR_cons hit hds.1 fun _ ↦ G, trLaw]
    refine avg_congr fun y ↦ ?_
    cases hit y <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact avg_grindR hit hds.2 fun tr ↦ G ((d, y) :: tr)
    · exact avg_const _

/-- **Stopped kept-view law with the exact stopping time.** The scan stops after `k + 1` reads
with a uniform kept view with probability `miss ^ k * (1 - miss)`, and exhausts all `n` cells with
nothing kept with probability `miss ^ n`. -/
theorem avg_kept_stop [Fintype V] {hit : Y → Bool} {view : Y → V} {c : ℕ}
    (hc : Fibers hit view c) :
    ∀ {ds : List D}, ds.Nodup → ∀ g : ℕ → Option V → ℝ≥0∞,
      avg (fun f ↦ g (grindR hit f ds).length (kept hit view (grindR hit f ds))) =
        ∑ k ∈ Finset.range ds.length,
            miss hit ^ k * (1 - miss hit) * avg (fun v ↦ g (k + 1) (some v)) +
          miss hit ^ ds.length * g ds.length none
  | [], _, g => by simp [grindR, kept, accepted, avg_const]
  | d :: ds, hds, g => by
    rw [List.nodup_cons] at hds
    rw [avg_grindR_cons hit hds.1 fun _ tr ↦ g tr.length (kept hit view tr)]
    have hs : ∀ y, (avg fun f : D → Y ↦
        g ((d, y) :: if hit y then [] else grindR hit f ds).length
          (kept hit view ((d, y) :: if hit y then [] else grindR hit f ds))) =
        if hit y then g 1 (some (view y)) else
          avg fun f ↦ g ((grindR hit f ds).length + 1) (kept hit view (grindR hit f ds)) := by
      intro y
      cases hy : hit y
      · simp [kept_cons, hy]
      · simp [kept_cons, hy, avg_const]
    simp only [hs]
    rw [avg_ite_hit, avg_hit_view hc fun v ↦ g 1 (some v),
      avg_kept_stop hc hds.2 fun k o ↦ g (k + 1) o,
      List.length_cons, Finset.sum_range_succ']
    rw [mul_add, Finset.mul_sum]
    simp only [pow_zero, one_mul, zero_add]
    have e : ∀ k, miss hit * (miss hit ^ k * (1 - miss hit) * avg fun v ↦ g (k + 1 + 1) (some v)) =
        miss hit ^ (k + 1) * (1 - miss hit) * avg fun v ↦ g (k + 1 + 1) (some v) := fun k ↦ by
      ring
    simp only [e]
    ring

/-- **Stopped kept-view law**: nothing is kept with probability `miss ^ n`; otherwise the kept
view is uniform. -/
theorem avg_kept [Fintype V] {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c) :
    ∀ {ds : List D}, ds.Nodup → ∀ g : Option V → ℝ≥0∞,
      avg (fun f ↦ g (kept hit view (grindR hit f ds))) =
        miss hit ^ ds.length * g none + (1 - miss hit ^ ds.length) * avg fun v ↦ g (some v)
  | [], _, g => by simp [grindR, kept, accepted, avg_const]
  | d :: ds, hds, g => by
    rw [List.nodup_cons] at hds
    rw [avg_grindR_cons hit hds.1 fun _ tr ↦ g (kept hit view tr)]
    have hs : ∀ y, (avg fun f : D → Y ↦
        g (kept hit view ((d, y) :: if hit y then [] else grindR hit f ds))) =
        if hit y then g (some (view y)) else avg fun f ↦ g (kept hit view (grindR hit f ds)) := by
      intro y
      cases hy : hit y
      · simp [kept_cons, hy]
      · simp [kept_cons, hy, avg_const]
    simp only [hs]
    rw [avg_ite_hit, avg_hit_view hc fun v ↦ g (some v), avg_kept hc hds.2, List.length_cons]
    have hm := miss_le_one hit
    have hmt : miss hit ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hm
    have hsub : miss hit * (1 - miss hit ^ ds.length) = miss hit - miss hit ^ (ds.length + 1) := by
      rw [ENNReal.mul_sub fun _ _ ↦ hmt, mul_one, pow_succ']
    have hgeo : 1 - miss hit ^ (ds.length + 1) =
        (1 - miss hit) + miss hit * (1 - miss hit ^ ds.length) := by
      rw [hsub, tsub_add_tsub_cancel hm
        (pow_le_of_le_one (by simp) hm (Nat.succ_ne_zero _))]
    rw [hgeo, pow_succ']
    ring

end fresh

end leanSphincs.QuantumGame.Stopped
