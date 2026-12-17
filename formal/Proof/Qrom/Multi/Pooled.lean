module

public import Proof.Qrom.Multi.Tapes

@[expose] public section

/-!
# The pooled forecast

The pooled forecast forgets the owner of every disclosure: it pools all journal disclosures
`∑ u, d u`, appends `b` independent uniform kept views for the residual total signing budget `b`,
and gives the same completed multiset to every user. Forgetting the owner only enlarges each local
disclosure. A request at any user consumes one unit of `b`, which needs `0 < b`; no advance guess of
the recipient of a future view is made. All users' disclosures are retained.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open StaticWave.Cut

variable {n : ℕ} {V : Type} [Fintype V] [Nonempty V]

theorem sum_update_add (d : Fin n → Multiset V) (u : Fin n) (x : Multiset V) :
    ∑ w, Function.update d u (d u + x) w = (∑ w, d w) + x := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ u), ← Finset.add_sum_erase _ d (Finset.mem_univ u),
    Finset.sdiff_singleton_eq_erase, add_right_comm]

/-- The pooled forecast at residual total budget `b`. -/
@[reducible] def Tapes.pooled (n : ℕ) (V : Type) [Fintype V] [Nonempty V] : Tapes n V where
  Res := ℕ
  Tape b := Fin b → V
  fintype _ := inferInstance
  nonempty _ := inferInstance
  Eligible _ _ := True
  complete b t d := fun _ => (∑ w, d w) + (List.ofFn t : Multiset V)
  le_complete b t d u _ :=
    (Finset.single_le_sum (f := d) (fun _ _ => Multiset.zero_le _) (Finset.mem_univ u)).trans
      (Multiset.le_add_right _ _)
  complete_mono b t _ _ h _ := add_le_add_left (Finset.sum_le_sum fun w _ => h w) _
  Allows b _ := 0 < b
  step b _ := b - 1
  head b u hb d Φ _ := by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
    refine le_of_eq ?_
    change (avg fun v : V => avg fun t : Fin m → V =>
        Φ fun _ => (∑ w, Function.update d u (d u + {v}) w) + (List.ofFn t : Multiset V)) =
      forecast (fun x => Φ fun _ => x) (∑ w, d w) (m + 1)
    rw [forecast_succ]
    simp only [sum_update_add]
    rfl

/-- The pooled completion average is the scalar forecast of the pooled disclosures. -/
theorem pooled_expect (b : ℕ) (d : Fin n → Multiset V) (Φ : (Fin n → Multiset V) → ℝ≥0∞) :
    (Tapes.pooled n V).expect b d Φ = forecast (fun x => Φ fun _ => x) (∑ w, d w) b := rfl

theorem pooled_allows {b : ℕ} {u : Fin n} : (Tapes.pooled n V).Allows b u ↔ 0 < b := Iff.rfl

theorem pooled_step (b : ℕ) (u : Fin n) : (Tapes.pooled n V).step b u = b - 1 := rfl

end leanSphincs.QuantumGame.Multi
