module

public import Proof.Quantum.Sampling.Permutation

@[expose] public section

/-!
# Adaptive forward programs against a uniform permutation

A program `c : Prog α β` calls a permutation of `α` forward, adaptively. Against a function `g` it
returns `run g c` after querying the inputs `queried g c`.

Two estimates against a uniform permutation `σ`, from an injective exposure `(D, t)` (the part of `σ`
already seen), by induction over the program: every fresh query splits the exposure by its answer
(`prob_agrees_split`), a repeated query is answered by the exposure.

* `prob_fail_le` (**exposure invariant**): if, after any injective exposure `(D, t)` that a result `a`
  avoids, the failure of `a` costs at most `r |D|` times the probability of the exposure, then
  `Pr[agree ∧ the result fails and avoids everything the program saw] ≤ r m · Pr[agree]`, with `m`
  bounding the exposure plus the queries on every path. The result, hence what fails, may depend on
  every answer.
* `prob_hit_le`: some query of the program is answered in `Z` with probability at most
  `n z / (N − |D| − n)` times that of the exposure, for `n` fresh queries and `Z` meeting every
  finite set in at most `z` points.
-/

open OracleComp OracleSpec Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave.Wots

open leanSphincs.Quantum.Sampling

/-- Programs calling a permutation of `α` forward. -/
abbrev Prog (α β : Type) := OracleComp (α →ₒ α) β

section Programs

variable {α : Type} [DecidableEq α] {β γ : Type}

/-- The value of a program, its calls answered by `g`. -/
def run (g : α → α) (c : Prog α β) : β :=
  OracleComp.construct (C := fun _ ↦ β) (fun a ↦ a) (fun u _ ih ↦ ih (g u)) c

/-- The inputs a program queries, its calls answered by `g`. -/
def queried (g : α → α) (c : Prog α β) : Finset α :=
  OracleComp.construct (C := fun _ ↦ Finset α) (fun _ ↦ ∅) (fun u _ ih ↦ insert u (ih (g u))) c

@[simp] theorem run_pure (g : α → α) (a : β) : run g (pure a : Prog α β) = a := rfl

@[simp] theorem queried_pure (g : α → α) (a : β) : queried g (pure a : Prog α β) = ∅ := rfl

theorem run_query_bind (g : α → α) (u : α) (k : α → Prog α β) :
    run g (liftM ((α →ₒ α).query u) >>= k) = run g (k (g u)) := rfl

theorem queried_query_bind (g : α → α) (u : α) (k : α → Prog α β) :
    queried g (liftM ((α →ₒ α).query u) >>= k) = insert u (queried g (k (g u))) := rfl

theorem run_bind (g : α → α) (c : Prog α β) (k : β → Prog α γ) :
    run g (c >>= k) = run g (k (run g c)) := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind u m ih =>
    rw [bind_assoc]
    exact ih (g u)

theorem queried_bind (g : α → α) (c : Prog α β) (k : β → Prog α γ) :
    queried g (c >>= k) = queried g c ∪ queried g (k (run g c)) := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u m ih =>
    rw [bind_assoc]
    change insert u (queried g (m (g u) >>= k)) = insert u (queried g (m (g u))) ∪ _
    rw [ih (g u), insert_union]
    rfl

/-- `run` is the evaluation of the program at the answer function `g`. -/
theorem run_eq_simulateQ (g : α → α) (c : Prog α β) :
    run g c = evalWithAnswerFn (fun x ↦ (g x : Id α) : QueryImpl (α →ₒ α) Id) c := by
  induction c using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind u m ih =>
    rw [evalWithAnswerFn, simulateQ_bind, simulateQ_spec_query]
    exact ih (g u)

/-- A program queries at most `n` inputs, whatever the answers. -/
def QCount (c : Prog α β) (n : ℕ) : Prop := ∀ g, #(queried g c) ≤ n

theorem QCount.pure (a : β) (n : ℕ) : QCount (pure a : Prog α β) n := fun g ↦ by simp

theorem QCount.mono {c : Prog α β} {n m : ℕ} (h : QCount c n) (hnm : n ≤ m) : QCount c m :=
  fun g ↦ (h g).trans hnm

theorem QCount.bind {c : Prog α β} {k : β → Prog α γ} {a b n : ℕ} (hc : QCount c a)
    (hk : ∀ x, QCount (k x) b) (hn : a + b ≤ n) : QCount (c >>= k) n := fun g ↦ by
  rw [queried_bind]
  exact (card_union_le _ _).trans ((Nat.add_le_add (hc g) (hk _ g)).trans hn)

theorem QCount.query_bind {u : α} {k : α → Prog α β} {n : ℕ} (hk : ∀ v, QCount (k v) n) :
    QCount (liftM ((α →ₒ α).query u) >>= k) (n + 1) := fun g ↦ by
  rw [queried_query_bind]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (hk _ g) 1)

end Programs

/-! ### Against a uniform permutation -/

section Uniform

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType (Equiv.Perm α)]

/-- **Splitting an exposure at a fresh input** by the answer there. -/
theorem prob_agrees_split (D : Finset α) (t : α → α) {u : α} (hu : u ∉ D)
    (P : Equiv.Perm α → Prop) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ P σ] =
      ∑ v ∈ univ \ D.image t,
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (insert u D) (Function.update t u v) σ ∧ P σ] := by
  classical
  simp only [SampleableType.prEvent_uniformSample]
  rw [← ENNReal.sum_div, ← Nat.cast_sum, ← card_agrees_split D t hu univ P]
  simp only [mem_univ, true_and]

theorem prob_agrees_split_one (D : Finset α) (t : α → α) {u : α} (hu : u ∉ D) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] =
      ∑ v ∈ univ \ D.image t,
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (insert u D) (Function.update t u v) σ] := by
  have h := prob_agrees_split D t hu (fun _ ↦ True)
  simpa only [and_true] using h

/-- One more exposed point costs the factor `N − |D|`. -/
theorem prob_agrees_insert (D : Finset α) (t : α → α) (ht : Set.InjOn t D) {u : α} (hu : u ∉ D)
    {v : α} (hv : v ∉ D.image t) :
    ((Fintype.card α - #D : ℕ) : ℝ≥0∞) *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (insert u D) (Function.update t u v) σ] =
      Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  rw [prob_agrees_perm _ _ (injOn_update ht hu hv), prob_agrees_perm D t ht,
    card_insert_of_notMem hu]
  have hlt : #D < Fintype.card α := by
    have := card_le_univ (insert u D)
    rw [card_insert_of_notMem hu] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card α - #D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (Nat.sub_pos_of_lt hlt)).symm⟩
  rw [show Fintype.card α - (#D + 1) = k by omega, hk, Nat.factorial_succ, Nat.cast_mul,
    mul_div_assoc]

theorem prob_mono_perm {p q : Equiv.Perm α → Prop} (h : ∀ σ, p σ → q σ) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[p σ] ≤ Pr{let σ ← $ᵗ Equiv.Perm α}[q σ] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast card_le_card fun σ hσ ↦ mem_filter.2 ⟨mem_univ _, h σ (mem_filter.1 hσ).2⟩

theorem prob_congr_perm {p q : Equiv.Perm α → Prop} (h : ∀ σ, p σ ↔ q σ) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[p σ] = Pr{let σ ← $ᵗ Equiv.Perm α}[q σ] :=
  le_antisymm (prob_mono_perm fun σ ↦ (h σ).1) (prob_mono_perm fun σ ↦ (h σ).2)

theorem prob_or_le_perm (p q : Equiv.Perm α → Prop) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[p σ ∨ q σ] ≤
      Pr{let σ ← $ᵗ Equiv.Perm α}[p σ] + Pr{let σ ← $ᵗ Equiv.Perm α}[q σ] := by
  classical
  simp only [SampleableType.prEvent_uniformSample]
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [filter_or]
  exact_mod_cast card_union_le _ _

variable {β : Type}

/-- **The exposure invariant along an adaptive program.** -/
theorem prob_fail_le (Fail : β → Equiv.Perm α → Prop) (Avoid : β → Finset α → Prop)
    (r : ℕ → ℝ≥0∞) (hr : Monotone r)
    (hleaf : ∀ (a : β) (D : Finset α) (t : α → α), Set.InjOn t D → Avoid a D →
      Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ Fail a σ] ≤
        r #D * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ])
    (c : Prog α β) : ∀ (D : Finset α) (t : α → α), Set.InjOn t D → ∀ m : ℕ,
      (∀ g : α → α, (∀ s ∈ D, g s = t s) → #(D ∪ queried g c) ≤ m) →
      Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ Fail (run σ c) σ ∧
        Avoid (run σ c) (D ∪ queried σ c)] ≤ r m * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro D t ht m hm
    have hD : #D ≤ m := by simpa using hm t fun _ _ ↦ rfl
    by_cases ha : Avoid a D
    · refine (prob_mono_perm fun σ h ↦ ⟨h.1, h.2.1⟩).trans ((hleaf a D t ht ha).trans ?_)
      exact mul_le_mul_left (hr hD) _
    · refine (prob_mono_perm (q := fun _ ↦ False) fun σ h ↦ ha ?_).trans (by simp)
      simpa using h.2.2
  | query_bind u k ih =>
    intro D t ht m hm
    by_cases hu : u ∈ D
    · refine (prob_mono_perm fun σ h ↦ ?_).trans (ih (t u) D t ht m fun g hg ↦ ?_)
      · obtain ⟨hA, hF, hV⟩ := h
        have hσ : σ u = t u := hA u hu
        refine ⟨hA, ?_, ?_⟩
        · simpa [run_query_bind, hσ] using hF
        · rw [queried_query_bind, hσ, union_insert, insert_eq_of_mem (mem_union_left _ hu)] at hV
          simpa [run_query_bind, hσ] using hV
      · have := hm g hg
        rwa [queried_query_bind, hg u hu, union_insert,
          insert_eq_of_mem (mem_union_left _ hu)] at this
    · rw [prob_agrees_split D t hu, prob_agrees_split_one D t hu, Finset.mul_sum]
      refine sum_le_sum fun v hv ↦ ?_
      have hv' : v ∉ D.image t := (mem_sdiff.1 hv).2
      refine (prob_mono_perm fun σ h ↦ ?_).trans (ih v (insert u D) (Function.update t u v)
        (injOn_update ht hu hv') m fun g hg ↦ ?_)
      · obtain ⟨hA, hF, hV⟩ := h
        have hσ : σ u = v := by simpa using hA u (mem_insert_self u D)
        refine ⟨hA, ?_, ?_⟩
        · simpa [run_query_bind, hσ] using hF
        · rw [queried_query_bind, hσ, union_insert, ← insert_union] at hV
          simpa [run_query_bind, hσ] using hV
      · have hgu : g u = v := by simpa using hg u (mem_insert_self u D)
        have hgD : ∀ s ∈ D, g s = t s := fun s hs ↦ by
          have := hg s (mem_insert_of_mem hs)
          rwa [Function.update_of_ne (fun h : s = u ↦ hu (h ▸ hs))] at this
        have := hm g hgD
        rwa [queried_query_bind, hgu, union_insert, ← insert_union] at this

/-- **Some query answered in `Z`**, for `n` fresh queries, `Z` meeting every finite set in at most
`z` points: `Pr[agree ∧ hit] ≤ n z / (N − |D| − n) · Pr[agree]`, written without division. -/
theorem prob_hit_le (Z : α → Prop) [DecidablePred Z] (z : ℕ) (hz : ∀ T : Finset α, #(T.filter Z) ≤ z)
    (c : Prog α β) : ∀ (D : Finset α) (t : α → α), Set.InjOn t D →
    (∀ s ∈ D, ¬Z (t s)) → ∀ n : ℕ,
      (∀ g : α → α, (∀ s ∈ D, g s = t s) → #(D ∪ queried g c) ≤ #D + n) →
        ((Fintype.card α - (#D + n) : ℕ) : ℝ≥0∞) *
            Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∃ s ∈ queried σ c, Z (σ s)] ≤
          ((n * z : ℕ) : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro D t ht hZ n hm
    refine (mul_le_mul' le_rfl (prob_mono_perm (q := fun _ ↦ False) fun σ h ↦ ?_)).trans
      (by simp)
    simpa using h.2
  | query_bind u k ih =>
    intro D t ht hZ n hm
    by_cases hu : u ∈ D
    · refine (mul_le_mul' le_rfl (prob_mono_perm fun σ h ↦ ?_)).trans
        (ih (t u) D t ht hZ n fun g hg ↦ ?_)
      · obtain ⟨hA, s, hs, hsZ⟩ := h
        have hσ : σ u = t u := hA u hu
        rw [queried_query_bind, hσ, mem_insert] at hs
        rcases hs with rfl | hs
        · exact absurd (hσ ▸ hsZ) (hZ s hu)
        · exact ⟨hA, s, hs, hsZ⟩
      · have := hm g hg
        rwa [queried_query_bind, hg u hu, union_insert,
          insert_eq_of_mem (mem_union_left _ hu)] at this
    · have hn : 1 ≤ n := by
        have h1 := hm t fun _ _ ↦ rfl
        have h2 : insert u D ⊆ D ∪ queried t (liftM ((α →ₒ α).query u) >>= k) := by
          rw [queried_query_bind, union_insert]
          exact insert_subset_insert _ subset_union_left
        have h3 := card_le_card h2
        rw [card_insert_of_notMem hu] at h3
        omega
      set M : ℕ := Fintype.card α - (#D + n)
      have hstep : ∀ v ∈ univ \ D.image t,
          (M : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (insert u D) (Function.update t u v) σ ∧
            ∃ s ∈ queried σ (liftM ((α →ₒ α).query u) >>= k), Z (σ s)] ≤
          (if Z v then Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] else 0) +
            (((n - 1) * z : ℕ) : ℝ≥0∞) *
              Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (insert u D) (Function.update t u v) σ] := by
        intro v hv
        have hv' : v ∉ D.image t := (mem_sdiff.1 hv).2
        by_cases hvZ : Z v
        · simp only [hvZ, ↓reduceIte]
          refine le_add_right ((mul_le_mul' le_rfl
            (prob_mono_perm fun σ (h : _ ∧ _) ↦ h.1)).trans ?_)
          rw [← prob_agrees_insert D t ht hu hv']
          exact mul_le_mul' (by exact_mod_cast (by omega : M ≤ Fintype.card α - #D)) le_rfl
        · simp only [hvZ, ↓reduceIte, zero_add]
          have hZ' : ∀ s ∈ insert u D, ¬Z (Function.update t u v s) := by
            intro s hs
            rcases mem_insert.1 hs with rfl | hs
            · simpa using hvZ
            · rw [Function.update_of_ne (fun h : s = u ↦ hu (h ▸ hs))]
              exact hZ s hs
          have hih := ih v (insert u D) (Function.update t u v) (injOn_update ht hu hv') hZ'
            (n - 1) fun g hg ↦ ?_
          · rw [card_insert_of_notMem hu, show #D + 1 + (n - 1) = #D + n by omega] at hih
            refine (mul_le_mul' le_rfl (prob_mono_perm fun σ h ↦ ?_)).trans hih
            obtain ⟨hA, s, hs, hsZ⟩ := h
            have hσ : σ u = v := by simpa using hA u (mem_insert_self u D)
            rw [queried_query_bind, hσ, mem_insert] at hs
            rcases hs with rfl | hs
            · exact absurd (hσ ▸ hsZ) hvZ
            · exact ⟨hA, s, hs, hsZ⟩
          · have hgu : g u = v := by simpa using hg u (mem_insert_self u D)
            have hgD : ∀ s ∈ D, g s = t s := fun s hs ↦ by
              have := hg s (mem_insert_of_mem hs)
              rwa [Function.update_of_ne (fun h : s = u ↦ hu (h ▸ hs))] at this
            have := hm g hgD
            rw [queried_query_bind, hgu, union_insert, ← insert_union] at this
            rw [card_insert_of_notMem hu]
            omega
      rw [prob_agrees_split D t hu, Finset.mul_sum]
      refine (sum_le_sum hstep).trans ?_
      rw [sum_add_distrib, ← Finset.mul_sum, ← prob_agrees_split_one D t hu, sum_ite,
        sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have hcard := hz (univ \ D.image t)
      calc (#(filter Z (univ \ D.image t)) : ℝ≥0∞) *
            Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] +
          (((n - 1) * z : ℕ) : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ]
          ≤ (z : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] +
            (((n - 1) * z : ℕ) : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
            gcongr
        _ = ((n * z : ℕ) : ℝ≥0∞) * Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
            rw [← add_mul]
            congr 1
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            push_cast
            ring
end Uniform

end leanSphincs.QuantumGame.StaticWave.Wots

end
