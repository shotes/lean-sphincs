module

public import Proof.Quantum.Games.HashBridge
public import Proof.Quantum.Games.Restriction
public import Proof.Quantum.Games.Range

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem avg_split {B : Type} [Fintype B] (f : (D ⊕ E → B) → ℝ≥0∞) :
    avg f = avg fun H ↦ avg fun G ↦ f (Sum.elim H G) := by
  rw [← avg_equiv (Equiv.sumArrowEquivProdArrow D E B).symm f, avg_prod]
  rfl

theorem avg_route {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [Nonempty B]
    (r : D ↪ A ⊕ E) (f : (D → B) → ℝ≥0∞) :
    avg f = avg fun G : E → B ↦ avg fun H : A → B ↦ f (Sum.elim H G ∘ r) := by
  rw [← avg_restrict r f, avg_split, avg_comm]

/-- `r` is a fixed isometry of *addresses*, not a postselection of the quantum program.
Sample the orthogonal tables once, outside keygen, the adversary and the final verifier. -/
theorem romAt_route (enc : Bytes → D) (r : D ↪ Address ⊕ E)
    (hr : ∀ m : Bytes, m.length ≤ 842 → r (enc m) = .inl (address m))
    (p : Profile) (a : Adversary (romReg D)) :
    romAt enc p a = avg fun h : E → DigestResponse ↦ avg fun x : E → ExpansionResponse ↦
      avg fun H : Address → DigestResponse ↦ avg fun X : Address → ExpansionResponse ↦
      avg fun s ↦ win (romAct (Sum.elim H h ∘ r) (Sum.elim X x ∘ r))
        (honest p s (romHashes address H X)) a := by
  simp only [romAt, hashScheme_eq]
  rw [avg_route r]
  apply avg_congr
  intro h
  conv_rhs => rw [avg_comm]
  apply avg_congr
  intro H
  rw [avg_route r]
  refine avg_congr fun x ↦ avg_congr fun X ↦ avg_congr fun s ↦ ?_
  refine congrArg (fun k ↦ win (romAct (Sum.elim H h ∘ r) (Sum.elim X x ∘ r)) k a) ?_
  exact honest_rom_eq p s enc address (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl)
    (fun m hm ↦ by rw [Function.comp_apply, hr m hm]; rfl)

end leanSphincs.QuantumGame
