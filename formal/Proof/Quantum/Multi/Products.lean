module

public import Proof.Quantum.Games.Average

@[expose] public section

/-!
# Uniform averages over finite products from laws of one slot

A map `g : α → β` *preserves the uniform average* when `avg (f ∘ g) = avg f` for every payoff
`f`. Such maps, applied independently in every slot of a finite (dependent) product, preserve
the uniform average of the product (`avg_pi`). The index type is an arbitrary finite type, so
the law applies to users `Fin n`, to pairs `Fin n × Coord` with values depending on the
coordinate, and to any other key type.
-/

namespace leanSphincs.QuantumGame.Multi

open scoped ENNReal

theorem avg_unique {T : Type} [Fintype T] [Unique T] (f : T → ℝ≥0∞) :
    avg f = f default := by
  rw [avg_congr fun t ↦ congrArg f (Unique.eq_default t), avg_const]

private theorem avg_pi_fin : ∀ (m : ℕ) {α β : Fin m → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] (g : ∀ i, α i → β i)
    (_ : ∀ i (f : β i → ℝ≥0∞), avg (fun a ↦ f (g i a)) = avg f) (F : (∀ i, β i) → ℝ≥0∞),
    avg (fun a : ∀ i, α i ↦ F fun i ↦ g i (a i)) = avg F
  | 0, α, β, _, _, g, _, F => by
    rw [avg_unique, avg_unique]
    exact congrArg F (Subsingleton.elim _ _)
  | m + 1, α, β, _, _, g, hg, F => by
    have tail := avg_pi_fin m (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
    have split : avg (fun a : ∀ i, α i ↦ F fun i ↦ g i (a i)) =
        avg fun p : α 0 × (∀ i : Fin m, α i.succ) ↦ F fun i ↦ g i (Fin.cons p.1 p.2 i) := by
      rw [← avg_equiv (Fin.consEquiv α)]
      simp only [Fin.consEquiv_apply]
    calc avg (fun a : ∀ i, α i ↦ F fun i ↦ g i (a i))
        = avg fun p : α 0 × (∀ i : Fin m, α i.succ) ↦ F fun i ↦ g i (Fin.cons p.1 p.2 i) :=
          split
      _ = avg fun x ↦ avg fun t : ∀ i : Fin m, α i.succ ↦
            F (Fin.cons (g 0 x) fun i ↦ g i.succ (t i)) := by
          rw [avg_prod]
          refine avg_congr fun x ↦ avg_congr fun t ↦ congrArg F (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
      _ = avg fun x ↦ avg fun t : ∀ i : Fin m, β i.succ ↦ F (Fin.cons (g 0 x) t) :=
          avg_congr fun x ↦ tail fun t ↦ F (Fin.cons (g 0 x) t)
      _ = avg fun t : ∀ i : Fin m, β i.succ ↦ avg fun y ↦ F (Fin.cons y t) := by
          rw [avg_comm]
          exact avg_congr fun t ↦ hg 0 fun y ↦ F (Fin.cons y t)
      _ = avg F := by
          rw [← avg_comm,
            ← avg_prod (fun p : β 0 × (∀ i : Fin m, β i.succ) ↦ F (Fin.cons p.1 p.2)),
            ← avg_equiv (Fin.consEquiv β) F]
          simp only [Fin.consEquiv_apply]

/-- **Product law.** Slotwise maps that preserve uniform averages preserve the uniform average
of the finite product, for every payoff on the whole product. -/
theorem avg_pi {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type} [∀ i, Fintype (α i)]
    [∀ i, Fintype (β i)] (g : ∀ i, α i → β i)
    (hg : ∀ i (f : β i → ℝ≥0∞), avg (fun a ↦ f (g i a)) = avg f) (F : (∀ i, β i) → ℝ≥0∞) :
    avg (fun a : ∀ i, α i ↦ F fun i ↦ g i (a i)) = avg F := by
  let e := (Fintype.equivFin ι).symm
  have nat (a : ∀ j, α (e j)) : (fun i ↦ g i (Equiv.piCongrLeft α e a i)) =
      Equiv.piCongrLeft β e fun j ↦ g (e j) (a j) := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [Equiv.piCongrLeft_apply_apply]
  rw [← avg_equiv (Equiv.piCongrLeft α e), ← avg_equiv (Equiv.piCongrLeft β e)]
  simp only [nat]
  exact avg_pi_fin _ (fun j ↦ g (e j)) (fun j ↦ hg (e j)) fun b ↦ F (Equiv.piCongrLeft β e b)

/-- The product law for one map used in every slot. -/
theorem avg_fun {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (g : α → β) (hg : ∀ f : β → ℝ≥0∞, avg (fun a ↦ f (g a)) = avg f) (F : (ι → β) → ℝ≥0∞) :
    avg (fun a : ι → α ↦ F fun i ↦ g (a i)) = avg F :=
  avg_pi (fun _ ↦ g) (fun _ ↦ hg) F

/-- A vector of pairs is a pair of independent vectors. -/
theorem avg_pi_prod {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (F : (∀ i, α i) → (∀ i, β i) → ℝ≥0∞) :
    avg (fun c : ∀ i, α i × β i ↦ F (fun i ↦ (c i).1) fun i ↦ (c i).2) =
      avg fun a ↦ avg fun b ↦ F a b := by
  rw [← avg_prod (fun p ↦ F p.1 p.2)]
  exact avg_equiv (Equiv.arrowProdEquivProdArrow ι α β) fun p ↦ F p.1 p.2

/-- A table on pairs, read through `Function.curry`, is a uniform vector of tables. -/
theorem avg_curry {ι κ V : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype V] (F : (ι → κ → V) → ℝ≥0∞) :
    avg (fun r : ι × κ → V ↦ F (Function.curry r)) = avg F :=
  avg_equiv (Equiv.curry ι κ V) F

end leanSphincs.QuantumGame.Multi
