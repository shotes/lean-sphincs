module

public import Proof.Quantum.Stopped.StructureLedger
public import Proof.Quantum.Stopped.Resample
public import Proof.Quantum.Stopped.Persistence
public import Proof.Quantum.Stopped.Kept

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.RankedTable

open scoped ENNReal

variable {P D Y V : Type} (T : RankedTable P D Y) [DecidableEq D]

/-- Stopped programming and structural hardwiring commute whenever no trial input
addresses the structural table. -/
theorem fill_program (v : P → Y) {ds : List D} (h : ∀ d ∈ ds, T.addr d = none)
    (hit : Y → Bool) (g u : D → Y) :
    T.toLazy.fill v v (program (grindR hit g ds) u) =
      program (grindR hit g ds) (T.toLazy.fill v v u) := by
  funext d
  by_cases hd : d ∈ (grindR hit g ds).map Prod.fst
  · have hn := h d ((keys_grindR_prefix _ _ _).subset hd)
    rw [T.fill_of_forall_ne (fun s ↦ T.cell_ne_of_addr_eq_none hn s v),
      program_grindR_of_mem hit g hd, program_grindR_of_mem hit g hd]
  · rw [program_of_not_mem hd]
    by_cases ht : ∃ s, T.cell s v = d
    · obtain ⟨s, rfl⟩ := ht
      exact (T.agrees_fill _ _ _).trans (T.agrees_fill _ _ _).symm
    · push Not at ht
      rw [T.fill_of_forall_ne ht, T.fill_of_forall_ne ht, program_of_not_mem hd]

theorem agrees_step (e : Engine D Y V) (s : State D Y V) {v : P → Y} (hs : T.Agrees v s.table)
    (m : Req) (b : Base) (g : D → Y) (h : ∀ d ∈ e.cells m b, T.addr d = none) :
    T.Agrees v (e.step s m b g).table := by
  cases hm : s.cache m with
  | some => rw [e.step_cached _ _ _ _ hm]; exact hs
  | none =>
    rw [e.step_new _ _ _ _ hm]
    intro i
    have hd : T.cell i v ∉ (grindR e.hit g (e.cells m b)).map Prod.fst := fun hd ↦ by
      have hn := h _ ((keys_grindR_prefix _ _ _).subset hd)
      rw [T.addr_cell] at hn; contradiction
    exact (program_of_not_mem hd _).trans (hs i)

/-- A joint law, not a conditioning argument on just the returned digest. Any classical
choice of the window from the ranked table is allowed. A continuation sees the full
trial log *and the entire remaining function*, including prior structural outputs.
Prior quantum access to the fresh window requires the separate off-record comparison. -/
theorem avg_tab_grindR [Zero Y] [Fintype P] [DecidableEq P] [Fintype D] [Fintype Y]
    (ds : (P → Y) → List D) (h : ∀ v d, d ∈ ds v → T.addr d = none)
    (hit : Y → Bool) (k : (P → Y) → List (D × Y) → (D → Y) → ℝ≥0∞) :
    avg (fun H ↦ k (T.tab H) (grindR hit H (ds (T.tab H))) H) =
      avg fun v ↦ avg fun g ↦ avg fun u ↦
        let tr := grindR hit g (ds v)
        k v tr (program tr (T.toLazy.fill v v u)) := by
  have htab : ∀ F : (P → Y) → (D → Y) → ℝ≥0∞,
      avg (fun H ↦ F (T.tab H) H) = avg fun v ↦ avg fun u ↦ F v (T.toLazy.fill v v u) := by
    intro F
    simpa only [avg, ← Finset.mul_sum] using T.avg_tab_joint F
  rw [htab (fun v H ↦ k v (grindR hit H (ds v)) H)]
  refine avg_congr fun v ↦ ?_
  have hg : ∀ u, grindR hit (T.toLazy.fill v v u) (ds v) = grindR hit u (ds v) :=
    fun _ ↦ grindR_congr _ fun d hd ↦ T.fill_of_forall_ne fun s ↦
      T.cell_ne_of_addr_eq_none (h v d hd) s v
  simp_rw [hg]
  refine (avg_grindR_program hit (ds v) (fun tr u ↦ k v tr (T.toLazy.fill v v u))).trans ?_
  refine avg_congr fun g ↦ avg_congr fun u ↦ ?_
  rw [T.fill_program v (h v)]

end leanSphincs.QuantumGame.Stopped.RankedTable
