module

public import Proof.Quantum.Parallel.MeanGrowth
public import Proof.Quantum.Stopped.Diagonal
public import Proof.Quantum.Stopped.GradesRuntime
public import Proof.Quantum.Multi.Memo

@[expose] public section

/-!
# Keyed live fibers and the window charge of a first request

Every key `k` of an arbitrary key type owns a fiber of `2^160` physical cells `loc k b`, for the
bases `b`. For `n` users the key is `(u, m)`. The fibers of distinct keys are disjoint. A fiber
is **live** under a memo `t` while `t k = none`. The live grade of a pair of databases counts
their nonempty live cells, with multiplicity over the two stores, so it bounds the size of their
union even when a cell is present in both.

* `grade_fiber_le`: **retirement.** Requesting `k` removes its whole fiber from the live cells;
  the grade drops by at least the number of cells of the fiber, whatever the sampled word.
* `avg_window_live`: at the first request of `k`, the average mass of the basis states whose
  compressed or hardwired cells meet the fresh `L`-window of `k`, plus `L / 2^160` times the live
  grade after `k` is retired, is at most `L / 2^160` times the live grade before. Each occupied
  cell of the fiber lies in at most `L` windows.
-/

namespace leanSphincs.QuantumGame.Multi.Keyed

open Finset Private Stopped Stopped.Grades _root_.Quantum _root_.Quantum.Xmss.Hybrid
open Parallel.Amortized (mean)
open scoped ENNReal

section defs

variable {K Z : Type} [Fintype Z] (loc : K → Base → Z)

open Classical in
/-- The cells of the fiber of `k`. -/
@[irreducible] noncomputable def fiber (k : K) : Finset Z :=
  univ.filter fun z ↦ ∃ b, loc k b = z

open Classical in
/-- The cells of the fibers of the keys not yet requested. -/
@[irreducible] noncomputable def live (t : Memo K) : Finset Z :=
  univ.filter fun z ↦ ∃ k, t k = none ∧ ∃ b, loc k b = z

open Classical in
/-- The cells excluded from the live grade. -/
@[irreducible] noncomputable def excl (t : Memo K) : Finset Z :=
  univ.filter fun z ↦ z ∉ live loc t

/-- The live grade of a compressed and a hardwired table. -/
noncomputable def liveGrade [DecidableEq Z] {Y : Type} (t : Memo K) (D₁ D₂ : Database Z Y) : ℕ :=
  dbGrade (excl loc t) D₁ + dbGrade (excl loc t) D₂

end defs

/- Instances are unified from the arguments, never synthesized again, so that the lemmas apply
to every presentation of the cell type. -/
variable {K Z : Type} {inst : Fintype Z} {loc : K → Base → Z}

theorem mem_live {t : Memo K} {z : Z} : z ∈ live loc t ↔ ∃ k, t k = none ∧ ∃ b, loc k b = z := by
  simp [live]

theorem mem_fiber {k : K} {z : Z} : z ∈ fiber loc k ↔ ∃ b, loc k b = z := by
  simp [fiber]

theorem mem_excl {t : Memo K} {z : Z} :
    z ∈ excl loc t ↔ ∀ k, t k = none → ∀ b, loc k b ≠ z := by
  simp only [excl, Finset.mem_filter, Finset.mem_univ, true_and, mem_live, not_exists, not_and]

theorem excl_eq {dec : DecidableEq Z} (t : Memo K) : excl loc t = (live loc t)ᶜ := by
  ext z
  simp [excl]

/-- A cell outside every fiber is never live. -/
theorem mem_excl_of_ne {t : Memo K} {z : Z} (h : ∀ k b, loc k b ≠ z) : z ∈ excl loc t :=
  mem_excl.2 fun k _ b ↦ h k b

/-- Every cell of the fiber of a requested key is excluded. -/
theorem mem_excl_requested (hinj : ∀ k k' b b', loc k b = loc k' b' → k = k') {t : Memo K}
    {k : K} (hk : t k ≠ none) (b : Base) : loc k b ∈ excl loc t :=
  mem_excl.2 fun _ hk' _ he ↦ hk (hinj _ _ _ _ he ▸ hk')

variable [DecidableEq K]

/-- The live cells after a request depend on the key, not on the recorded word. -/
theorem live_update_word (t : Memo K) (k : K) (w w' : Word) :
    live loc (Function.update t k (some w)) = live loc (Function.update t k (some w')) := by
  ext z
  simp only [mem_live]
  refine exists_congr fun k' ↦ and_congr_left fun _ ↦ ?_
  by_cases h : k' = k
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem excl_update_word (t : Memo K) (k : K) (w w' : Word) :
    excl loc (Function.update t k (some w)) = excl loc (Function.update t k (some w')) := by
  unfold excl
  rw [live_update_word t k w w']

variable {dec : DecidableEq Z}

theorem fiber_disjoint (hinj : ∀ k k' b b', loc k b = loc k' b' → k = k') (t : Memo K) (k : K)
    (w : Word) : Disjoint (live loc (Function.update t k (some w))) (fiber loc k) := by
  refine disjoint_left.2 fun z hz hf ↦ ?_
  obtain ⟨k', hk', b', rfl⟩ := mem_live.1 hz
  obtain ⟨b, hb⟩ := mem_fiber.1 hf
  have he := hinj _ _ _ _ hb
  subst he
  rw [Function.update_self] at hk'
  exact Option.some_ne_none _ hk'

theorem live_update_subset {t : Memo K} {k : K} (hk : t k = none) (w : Word) :
    live loc (Function.update t k (some w)) ∪ fiber loc k ⊆ live loc t := by
  intro z hz
  refine mem_live.2 ?_
  rcases mem_union.1 hz with h | h
  · obtain ⟨k', hk', b, hb⟩ := mem_live.1 h
    by_cases he : k' = k
    · subst he
      rw [Function.update_self] at hk'
      exact absurd hk' (Option.some_ne_none _)
    · rw [Function.update_of_ne he] at hk'
      exact ⟨k', hk', b, hb⟩
  · obtain ⟨b, hb⟩ := mem_fiber.1 h
    exact ⟨k, hk, b, hb⟩

/-- **Retirement.** Requesting a fresh key `k` lowers the grade of every set of cells by at least
the number of its cells in the fiber of `k`. -/
theorem grade_fiber_le (hinj : ∀ k k' b b', loc k b = loc k' b' → k = k') {t : Memo K} {k : K}
    (hk : t k = none) (w : Word) (s : Finset Z) :
    grade (excl loc (Function.update t k (some w))) s + (s ∩ fiber loc k).card ≤
      grade (excl loc t) s := by
  unfold grade
  rw [excl_eq, excl_eq, sdiff_compl, sdiff_compl, ← card_union_of_disjoint
    ((fiber_disjoint hinj t k w).mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left]
  exact card_le_card (inter_subset_inter_left (live_update_subset hk w))

/-- **The window charge of a first request.** -/
theorem avg_window_live {α Y : Type} [Fintype α] (db₁ db₂ : α → Database Z Y)
    (hinj : ∀ k k' b b', loc k b = loc k' b' → k = k') (hb : ∀ k, Function.Injective (loc k))
    {t : Memo K} {k : K} (hk : t k = none) (w : Word) (L : ℕ) (σ : Matrix α α ℂ) :
    avg (fun b ↦ diagMass {a | ∃ z ∈ window (loc k) b L, (db₁ a z).isSome ∨ (db₂ a z).isSome} σ) +
        (L / 2 ^ 160 : ℝ≥0∞) * mean (fun a ↦ liveGrade loc (Function.update t k (some w))
          (db₁ a) (db₂ a)) σ ≤
      (L / 2 ^ 160 : ℝ≥0∞) * mean (fun a ↦ liveGrade loc t (db₁ a) (db₂ a)) σ := by
  let recs (a : α) := (supp (db₁ a) ∪ supp (db₂ a)) ∩ fiber loc k
  have hset (b : Base) : {a | ∃ z ∈ window (loc k) b L, (db₁ a z).isSome ∨ (db₂ a z).isSome} =
      {a | ∃ d ∈ recs a, d ∈ window (loc k) b L} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hs⟩
      obtain ⟨i, -, rfl⟩ := Diagonal.mem_window.1 hz
      refine ⟨_, mem_inter.2 ⟨?_, mem_fiber.2 ⟨_, rfl⟩⟩, hz⟩
      rcases hs with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · rintro ⟨d, hd, hw⟩
      refine ⟨d, hw, ?_⟩
      rcases mem_union.1 (mem_inter.1 hd).1 with h | h
      · exact Or.inl (mem_filter.1 h).2
      · exact Or.inr (mem_filter.1 h).2
  have hw := avg_diagMass_window_le_size (fun _ ↦ loc k) recs
    (fun _ d ↦ Diagonal.card_fiber_le_one (hb k) d) L σ
  simp only [← hset, Nat.cast_one, one_mul] at hw
  refine (add_le_add hw le_rfl).trans ?_
  unfold mean
  rw [← mul_add, ← sum_add_distrib]
  gcongr with a
  rw [← add_mul]
  gcongr
  have h₁ := grade_fiber_le (inst := inst) (dec := dec) hinj hk w (supp (db₁ a))
  have h₂ := grade_fiber_le (inst := inst) (dec := dec) hinj hk w (supp (db₂ a))
  have hr : (recs a).card ≤
      (supp (db₁ a) ∩ fiber loc k).card + (supp (db₂ a) ∩ fiber loc k).card := by
    change ((supp (db₁ a) ∪ supp (db₂ a)) ∩ fiber loc k).card ≤ _
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  unfold liveGrade dbGrade
  exact_mod_cast (show (recs a).card +
    (grade (excl loc (Function.update t k (some w))) (supp (db₁ a)) +
      grade (excl loc (Function.update t k (some w))) (supp (db₂ a))) ≤
      grade (excl loc t) (supp (db₁ a)) + grade (excl loc t) (supp (db₂ a)) by omega)

end leanSphincs.QuantumGame.Multi.Keyed
