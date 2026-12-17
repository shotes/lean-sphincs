module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Games.Average
public import Mathlib.Logic.Equiv.Set

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame

open Spec QuantumBridge

variable {D E B : Type}

/-- Split off the restriction of a table to an arbitrary injection. Neither its size nor
its complement is evaluated. -/
theorem avg_restrict [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    [Fintype B] [Nonempty B] (r : D ↪ E) (f : (D → B) → ℝ≥0∞) :
    avg (fun F : E → B ↦ f (F ∘ r)) = avg f := by
  classical
  let C := {x : E // x ∉ Set.range r}
  let e : D ⊕ C ≃ E := (Equiv.sumCongr (Equiv.ofInjective r r.injective) (Equiv.refl C)).trans
    (Equiv.sumCompl (· ∈ Set.range r))
  let t := (e.symm.arrowCongr (Equiv.refl B)).trans (Equiv.sumArrowEquivProdArrow D C B)
  have hr (F : E → B) : (t F).1 = F ∘ r := rfl
  calc _ = avg (fun F : E → B ↦ f (t F).1) := avg_congr fun F ↦ congrArg f (hr F).symm
       _ = avg (fun x : (D → B) × (C → B) ↦ f x.1) := avg_equiv t (fun x ↦ f x.1)
       _ = avg f := by rw [avg_prod]; exact avg_congr fun x ↦ avg_const (T := C → B) (f x)

/-- Every finite register encoding that distinguishes the short strings can be embedded
into the internal register plus a disjoint private table. Unused codes go to the right. -/
theorem exists_route (enc : Bytes → D) (hinj : Set.InjOn enc {x | x.length ≤ 842}) :
    ∃ r : D ↪ Address ⊕ D, ∀ x : Bytes, x.length ≤ 842 → r (enc x) = .inl (address x) := by
  classical
  let valid (d : D) := ∃ m : Bytes, m.length ≤ 842 ∧ enc m = d
  let f (d : D) : Address ⊕ D := if h : valid d then .inl (address h.choose) else .inr d
  have hf : Function.Injective f := by
    intro d d' he
    unfold f at he
    split_ifs at he with h k k
    · have hm := address_inj h.choose_spec.1 k.choose_spec.1 (Sum.inl.inj he)
      exact h.choose_spec.2.symm.trans ((congrArg enc hm).trans k.choose_spec.2)
    · exact Sum.inr.inj he
  refine ⟨⟨f, hf⟩, fun m hm ↦ ?_⟩
  have h : valid (enc m) := ⟨m, hm, rfl⟩
  change f (enc m) = _
  rw [show f (enc m) = .inl (address h.choose) from dite_eq_left h,
    hinj h.choose_spec.1 hm h.choose_spec.2]

end leanSphincs.QuantumGame
