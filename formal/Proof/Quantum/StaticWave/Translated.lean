module

public import Proof.Quantum.Stopped.Resample
public import Proof.Quantum.Games.Restriction

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open scoped ENNReal

variable {D A Y : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype Y] [Nonempty Y] (hit : Y → Bool) (ds : List D) (cell : D → A) (shift : D → Y ≃ Y)

/-- Logical trials are decoded outputs. The physical oracle is programmed at
every visited address with the inverse translation, including each rejection. -/
def physical (tr : List (D × Y)) : List (A × Y) :=
  tr.map fun p ↦ (cell p.1, (shift p.1).symm p.2)

private theorem restrict_trials (hc : Set.InjOn cell {d | d ∈ ds})
    (g : List (D × Y) → ℝ≥0∞) :
    avg (fun f : A → Y ↦ g (grindR hit (fun d ↦ shift d (f (cell d))) ds)) =
      avg fun u : D → Y ↦ g (grindR hit u ds) := by
  let S := {d : D // d ∈ ds}
  let i : S ↪ A := ⟨fun d ↦ cell d.val, fun a b e ↦ Subtype.ext (hc a.property b.property e)⟩
  let j : S ↪ D := ⟨Subtype.val, Subtype.val_injective⟩
  let ext (v : S → Y) (d : D) := if h : d ∈ ds then v ⟨d, h⟩ else Classical.choice ‹Nonempty Y›
  let pay := fun v : S → Y ↦ g (grindR hit (ext v) ds)
  let perm : (S → Y) ≃ (S → Y) := Equiv.piCongrRight fun d ↦ shift d.val
  have he (f : D → Y) : pay (f ∘ j) = g (grindR hit f ds) := by
    refine congrArg g (grindR_eq_of_agree hit f fun d hd ↦ ?_)
    have hm := (keys_grindR_prefix hit f ds).subset hd
    simp only [ext, dite_eq_left hm, Function.comp_apply, j, Function.Embedding.coeFn_mk]
  calc
    _ = avg (fun f : A → Y ↦ pay (perm (f ∘ i))) := by
      refine avg_congr fun f ↦ ?_
      exact (he (fun d ↦ shift d (f (cell d)))).symm
    _ = avg (fun v ↦ pay (perm v)) := avg_restrict i (fun v ↦ pay (perm v))
    _ = avg pay := avg_equiv perm pay
    _ = _ := (avg_restrict j pay).symm.trans (avg_congr he)

/-- Pointwise in the observable: the *joint* law of the stopped trace and
remaining physical table. Injectivity is local to this window. -/
theorem avg_translated_program (hc : Set.InjOn cell {d | d ∈ ds})
    (g : List (D × Y) → (A → Y) → ℝ≥0∞) :
    avg (fun f : A → Y ↦ g (grindR hit (fun d ↦ shift d (f (cell d))) ds) f) =
      avg fun u : D → Y ↦ avg fun v : A → Y ↦
        g (grindR hit u ds) (program (physical cell shift (grindR hit u ds)) v) := by
  let trace := fun f : A → Y ↦ grindR hit (fun d ↦ shift d (f (cell d))) ds
  let rows := fun f ↦ physical cell shift (trace f)
  have hg (f : A → Y) : ∀ p ∈ rows f, f p.1 = p.2 := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact (Equiv.eq_symm_apply _).mpr (grindR_graph hit _ ds z hz)
  have ht (f f' : A → Y) (h : ∀ p ∈ rows f, f' p.1 = p.2) : trace f' = trace f := by
    refine grindR_of_graph hit fun p hp ↦ ?_
    exact (Equiv.eq_symm_apply _).mp (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  refine (avg_program_stopped rows trace hg
    (fun f f' h ↦ congrArg (physical cell shift) (ht f f' h)) ht g).trans ?_
  exact restrict_trials hit ds cell shift hc (fun tr ↦ avg fun v ↦ g tr (program (physical cell shift tr) v))

end leanSphincs.QuantumGame.Stopped
