module

public import Proof.Quantum.Stopped.Scan

@[expose] public section

/-!
# Stopped-trajectory programming on uniform tables

For a uniform table `f`, the stopped trial transcript `grindR hit f ds` records every visited
cell, including all rejected (non-landing) reads. Re-sampling the table off the recorded cells
and overwriting the recorded cells with their recorded values (`program`) leaves the joint law of
transcript and table unchanged. Rejected outputs are preserved exactly, and the unvisited tail is
an independent uniform table. Previously exposed side cells are handled the same way.
-/

namespace leanSphincs.QuantumGame.Stopped

open scoped ENNReal

variable {D Y α : Type}

section Splice

variable [DecidableEq D]

/-- Take `f` on the cells `C` and `u` elsewhere. -/
def splice (C : List D) (f u : D → Y) : D → Y := fun d ↦ if d ∈ C then f d else u d

theorem splice_splice (C : List D) (f u : D → Y) :
    splice C (splice C f u) (splice C u f) = f := by
  funext d; by_cases h : d ∈ C <;> simp [splice, h]

theorem splice_of_mem {C : List D} {d : D} (h : d ∈ C) (f u : D → Y) : splice C f u d = f d := by
  simp [splice, h]

theorem splice_of_not_mem {C : List D} {d : D} (h : d ∉ C) (f u : D → Y) :
    splice C f u d = u d := by
  simp [splice, h]

/-- A transcript consistent with `f` programs exactly `f` on its cells and `u` elsewhere. -/
theorem program_eq_splice {tr : List (D × Y)} {f : D → Y} (u : D → Y)
    (h : ∀ p ∈ tr, f p.1 = p.2) : program tr u = splice (tr.map Prod.fst) f u := by
  funext d
  induction tr with
  | nil => simp [program, splice]
  | cons p tr ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := ih h.2
    simp only [program, splice] at ih ⊢
    by_cases hd : d = a
    · subst hd; simp [← h.1]
    · simp only [List.lookup_cons, beq_false_of_ne hd, ih, List.map_cons, List.mem_cons, hd,
        false_or]

end Splice

section Grind

variable (hit : Y → Bool)

/-- Every recorded pair, accepted or rejected, is a true read of the table. -/
theorem grindR_graph (f : D → Y) (ds : List D) : ∀ p ∈ grindR hit f ds, f p.1 = p.2 :=
  fun _ hp ↦ (snd_of_mem_grindR hit f hp).symm

theorem grindR_cells (f : D → Y) (ds : List D) : ∀ p ∈ grindR hit f ds, p.1 ∈ ds :=
  fun p hp ↦ (keys_grindR_prefix hit f ds).subset (List.mem_map.2 ⟨p, hp, rfl⟩)

theorem grindR_of_graph {f f' : D → Y} {ds : List D}
    (h : ∀ p ∈ grindR hit f ds, f' p.1 = p.2) : grindR hit f' ds = grindR hit f ds := by
  refine grindR_eq_of_agree hit f fun d hd ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  exact (h p hp).trans (snd_of_mem_grindR hit f hp)

end Grind

section Law

variable [Fintype D] [DecidableEq D] [Fintype Y]

/-- Generic stopped programming law. `T f` is a transcript of true reads of `f` that is
determined by any table consistent with it, and `Φ` is any statistic with the same property.
Then the table may be replaced by the transcript programmed over an independent uniform table. -/
theorem avg_program_stopped (T : (D → Y) → List (D × Y)) (Φ : (D → Y) → α)
    (graph : ∀ f, ∀ p ∈ T f, f p.1 = p.2)
    (stopT : ∀ f f', (∀ p ∈ T f, f' p.1 = p.2) → T f' = T f)
    (stopΦ : ∀ f f', (∀ p ∈ T f, f' p.1 = p.2) → Φ f' = Φ f)
    (g : α → (D → Y) → ℝ≥0∞) :
    avg (fun f ↦ g (Φ f) f) = avg fun f ↦ avg fun u ↦ g (Φ f) (program (T f) u) := by
  rcases isEmpty_or_nonempty (D → Y) with hE | hN
  · simp only [avg, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
  have cons : ∀ f u, ∀ p ∈ T f, splice ((T f).map Prod.fst) f u p.1 = p.2 := fun f u p hp ↦ by
    rw [splice_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩), graph f p hp]
  have keepT : ∀ f u, T (splice ((T f).map Prod.fst) f u) = T f := fun f u ↦
    stopT f _ (cons f u)
  let σ : (D → Y) × (D → Y) → (D → Y) × (D → Y) := fun x ↦
    (splice ((T x.1).map Prod.fst) x.1 x.2, splice ((T x.1).map Prod.fst) x.2 x.1)
  have inv : Function.Involutive σ := fun x ↦ by
    obtain ⟨f, u⟩ := x
    simp only [σ, keepT, splice_splice]
  calc avg (fun f ↦ g (Φ f) f)
      = avg fun f ↦ avg fun (_ : D → Y) ↦ g (Φ f) f := by simp only [avg_const]
    _ = avg fun x : (D → Y) × (D → Y) ↦ g (Φ x.1) x.1 :=
      (avg_prod fun x : (D → Y) × (D → Y) ↦ g (Φ x.1) x.1).symm
    _ = avg fun x ↦ g (Φ (σ x).1) (σ x).1 :=
      (avg_equiv inv.toPerm fun x : (D → Y) × (D → Y) ↦ g (Φ x.1) x.1).symm
    _ = avg fun x : (D → Y) × (D → Y) ↦ g (Φ x.1) (program (T x.1) x.2) := by
      refine avg_congr fun x ↦ ?_
      simp only [σ, stopΦ x.1 _ (cons x.1 x.2), program_eq_splice x.2 (graph x.1)]
    _ = _ := avg_prod fun x : (D → Y) × (D → Y) ↦ g (Φ x.1) (program (T x.1) x.2)

/-- Stopped programming law for the trial transcript: every recorded cell, rejected or accepted,
is preserved, and the unvisited tail is an independent uniform table. -/
theorem avg_grindR_program (hit : Y → Bool) (ds : List D)
    (g : List (D × Y) → (D → Y) → ℝ≥0∞) :
    avg (fun f ↦ g (grindR hit f ds) f) =
      avg fun f ↦ avg fun u ↦ g (grindR hit f ds) (program (grindR hit f ds) u) :=
  avg_program_stopped (fun f ↦ grindR hit f ds) (fun f ↦ grindR hit f ds) (grindR_graph hit · ds)
    (fun _ _ h ↦ grindR_of_graph hit h) (fun _ _ h ↦ grindR_of_graph hit h) g

/-- Recorded values of a fixed list of exposed cells. -/
def expose (S : List D) (f : D → Y) : List (D × Y) := S.map fun d ↦ (d, f d)

theorem expose_graph (S : List D) (f : D → Y) : ∀ p ∈ expose S f, f p.1 = p.2 := by
  simp [expose]

theorem expose_congr {S : List D} {f f' : D → Y} (h : ∀ p ∈ expose S f, f' p.1 = p.2) :
    expose S f' = expose S f :=
  List.map_congr_left fun d hd ↦ by
    simp only [Prod.mk.injEq, true_and]
    exact h (d, f d) (List.mem_map.2 ⟨d, hd, rfl⟩)

/-- Side information: cells `S` exposed before the scan are kept together with the trial
transcript, and only the remaining tail is re-sampled. No disjointness is needed. -/
theorem avg_grindR_program_side (hit : Y → Bool) (S ds : List D)
    (g : List (D × Y) → List (D × Y) → (D → Y) → ℝ≥0∞) :
    avg (fun f ↦ g (expose S f) (grindR hit f ds) f) =
      avg fun f ↦ avg fun u ↦
        g (expose S f) (grindR hit f ds) (program (expose S f) (program (grindR hit f ds) u)) := by
  have stop : ∀ f f' : D → Y, (∀ p ∈ expose S f ++ grindR hit f ds, f' p.1 = p.2) →
      expose S f' = expose S f ∧ grindR hit f' ds = grindR hit f ds := fun f f' h ↦
    ⟨expose_congr fun p hp ↦ h p (List.mem_append_left _ hp),
      grindR_of_graph hit fun p hp ↦ h p (List.mem_append_right _ hp)⟩
  have := avg_program_stopped (fun f ↦ expose S f ++ grindR hit f ds)
    (fun f ↦ (expose S f, grindR hit f ds))
    (fun f p hp ↦ (List.mem_append.1 hp).elim (expose_graph S f p) (grindR_graph hit f ds p))
    (fun f f' h ↦ by rw [(stop f f' h).1, (stop f f' h).2])
    (fun f f' h ↦ by rw [(stop f f' h).1, (stop f f' h).2]) (fun x h ↦ g x.1 x.2 h)
  simpa only [program_append] using this

/-- Side information on cells disjoint from the scan range: the trial transcript is laid over
the prior exposure, which is laid over an independent uniform tail. -/
theorem avg_grindR_program_disjoint (hit : Y → Bool) {S ds : List D}
    (hS : ∀ d ∈ S, d ∉ ds) (g : List (D × Y) → List (D × Y) → (D → Y) → ℝ≥0∞) :
    avg (fun f ↦ g (expose S f) (grindR hit f ds) f) =
      avg fun f ↦ avg fun u ↦
        g (expose S f) (grindR hit f ds) (program (grindR hit f ds) (program (expose S f) u)) := by
  rw [avg_grindR_program_side hit S ds g]
  refine avg_congr fun f ↦ avg_congr fun u ↦ ?_
  rw [← program_comm (tr₁ := expose S f) (tr₂ := grindR hit f ds) (fun d hd hd' ↦ ?_) u]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd'
  refine hS p.1 ?_ (grindR_cells hit f ds p hp)
  simpa [expose] using hd

end Law

end leanSphincs.QuantumGame.Stopped
