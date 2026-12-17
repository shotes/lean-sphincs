module

public import Proof.Quantum.Games.Compare

@[expose] public section

/-!
# Lazy memoized sampling of a private table

A uniform table `R : K → V` read only through a log of requests `(m, y)`, each answered by
`f m (R m)`, is sampled lazily: each request reads the memo `t : K → Option V`, draws a fresh
uniform value on a miss and stores it, and repeated requests reuse it (`lazyMemo`). At the end the
untouched entries are sampled for a final event `φ`. The eager average of the same consistency
event equals the lazy value (`avg_memo_eq_lazy`, `avg_eager_eq_lazy`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Private

variable {K V Y : Type} [DecidableEq K]

/-- The table seen through a memo: memoized entries override the eager table. -/
def memoFill (t : K → Option V) (R : K → V) : K → V := fun k ↦ (t k).getD (R k)

theorem memoFill_update (t : K → Option V) {m : K} (ht : t m = none) (R : K → V) (w : V) :
    memoFill t (Function.update R m w) = memoFill (Function.update t m (some w)) R := by
  funext k
  by_cases hk : k = m
  · subst hk
    simp [memoFill, ht]
  · simp [memoFill, Function.update_of_ne hk]

theorem memoFill_update_self (t : K → Option V) (m : K) (R : K → V) (w : V) :
    memoFill (Function.update t m (some w)) R m = w := by
  simp [memoFill]

theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

variable [Fintype K] [Fintype V]

/-- Lazy memoized sampling along a log, from the memo `t`. A hit checks the stored value; a miss
averages over a fresh uniform value and memoizes it. The final event `φ` sees the memo, with every
untouched entry sampled uniformly. -/
noncomputable def lazyMemo (f : K → V → Y) (φ : (K → V) → ℝ≥0∞) :
    (K → Option V) → List (K × Y) → ℝ≥0∞
  | t, [] => avg fun R : K → V ↦ φ (memoFill t R)
  | t, (m, y) :: l => match t m with
    | some w => flag (f m w = y) * lazyMemo f φ t l
    | none => avg fun w : V ↦ flag (f m w = y) * lazyMemo f φ (Function.update t m (some w)) l

theorem lazyMemo_nil (f : K → V → Y) (φ : (K → V) → ℝ≥0∞) (t : K → Option V) :
    lazyMemo f φ t [] = avg fun R : K → V ↦ φ (memoFill t R) := by
  rw [lazyMemo]

theorem lazyMemo_hit (f : K → V → Y) (φ : (K → V) → ℝ≥0∞) {t : K → Option V} {m : K} {w : V}
    (ht : t m = some w) (y : Y) (l : List (K × Y)) :
    lazyMemo f φ t ((m, y) :: l) = flag (f m w = y) * lazyMemo f φ t l := by
  rw [lazyMemo, ht]

theorem lazyMemo_miss (f : K → V → Y) (φ : (K → V) → ℝ≥0∞) {t : K → Option V} {m : K}
    (ht : t m = none) (y : Y) (l : List (K × Y)) :
    lazyMemo f φ t ((m, y) :: l) =
      avg fun w : V ↦ flag (f m w = y) * lazyMemo f φ (Function.update t m (some w)) l := by
  rw [lazyMemo, ht]

/-- Resampling one coordinate of a uniform table leaves it uniform. -/
theorem avg_memo_update [Nonempty V] (m : K) (G : (K → V) → ℝ≥0∞) :
    avg G = avg fun R : K → V ↦ avg fun w : V ↦ G (Function.update R m w) := by
  let e : Equiv.Perm ((K → V) × V) :=
    Function.Involutive.toPerm (fun p ↦ (Function.update p.1 m p.2, p.1 m)) fun p ↦ by simp
  have hs : ∑ p : (K → V) × V, G (Function.update p.1 m p.2) =
      ∑ p : (K → V) × V, G p.1 :=
    Equiv.sum_comp e fun p ↦ G p.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hV : (Fintype.card V : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, ← Finset.mul_sum]
  rw [hs, ← Finset.mul_sum, ← mul_assoc (Fintype.card V : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hV (ENNReal.natCast_ne_top _), one_mul]

/-- **Eager versus lazy.** Averaging the consistency of a log with a uniform table, seen through
the memo `t`, together with a final event, is the lazy memoized value of the log. -/
theorem avg_memo_eq_lazy [Nonempty V] (f : K → V → Y) (φ : (K → V) → ℝ≥0∞) (l : List (K × Y)) :
    ∀ t : K → Option V,
      avg (fun R ↦ flag (∀ x ∈ l, f x.1 (memoFill t R x.1) = x.2) * φ (memoFill t R)) =
        lazyMemo f φ t l := by
  induction l with
  | nil =>
    intro t
    have h1 : ∀ R : K → V,
        flag (∀ x ∈ ([] : List (K × Y)), f x.1 (memoFill t R x.1) = x.2) = 1 :=
      fun _ ↦ flag_true (by simp)
    simp only [h1, one_mul, lazyMemo_nil]
  | cons p l ih =>
    obtain ⟨m, y⟩ := p
    intro t
    have hsplit : ∀ R : K → V,
        flag (∀ x ∈ (m, y) :: l, f x.1 (memoFill t R x.1) = x.2) =
          flag (f m (memoFill t R m) = y) *
            flag (∀ x ∈ l, f x.1 (memoFill t R x.1) = x.2) := fun R ↦ by
      rw [← flag_and, List.forall_mem_cons]
    simp only [hsplit, mul_assoc]
    cases ht : t m with
    | some w =>
      have hf : ∀ R : K → V, memoFill t R m = w := fun R ↦ by simp [memoFill, ht]
      simp only [hf]
      rw [avg_mul, ih, lazyMemo_hit f φ ht]
    | none =>
      rw [avg_memo_update m, lazyMemo_miss f φ ht]
      simp only [memoFill_update t ht, memoFill_update_self]
      rw [avg_comm]
      simp only [avg_mul, ih]

/-- From the empty memo the table is the eager one. -/
theorem avg_eager_eq_lazy [Nonempty V] (f : K → V → Y) (φ : (K → V) → ℝ≥0∞)
    (l : List (K × Y)) :
    avg (fun R ↦ flag (∀ x ∈ l, f x.1 (R x.1) = x.2) * φ R) = lazyMemo f φ (fun _ ↦ none) l :=
  avg_memo_eq_lazy f φ l fun _ ↦ none

theorem lazyMemo_const (f : K → V → Y) (c : ℝ≥0∞) (t : K → Option V) (l : List (K × Y)) :
    lazyMemo f (fun _ ↦ c) t l = c * lazyMemo f (fun _ ↦ 1) t l := by
  induction l generalizing t with
  | nil =>
    simp only [lazyMemo_nil]
    rw [← avg_mul]
    simp only [mul_one]
  | cons p l ih =>
    obtain ⟨m, y⟩ := p
    cases ht : t m with
    | some w => rw [lazyMemo_hit f _ ht, lazyMemo_hit f _ ht, ih, mul_left_comm]
    | none =>
      rw [lazyMemo_miss f _ ht, lazyMemo_miss f _ ht, ← avg_mul]
      simp only [ih, mul_left_comm]

end leanSphincs.QuantumGame.Private
