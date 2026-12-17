module

public import Proof.Qrpm.Assembly.LiveRows
public import Proof.Qrpm.Assembly.LiveStep

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Live

open Finset QuantumBridge Load
open scoped Classical

/-- A pointwise multiplicity bound also controls adaptive sets of occupied addresses. -/
theorem preimage_count {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (g : A → B) (S : Finset B) (n : ℕ) (hg : ∀ b, #(univ.filter fun a ↦ g a = b) ≤ n) :
    #(univ.filter fun a ↦ g a ∈ S) ≤ #S * n := by
  let f := fun b ↦ univ.filter fun a ↦ g a = b
  have hs : (univ.filter fun a ↦ g a ∈ S) ⊆ S.biUnion f := fun a ha ↦
    mem_biUnion.mpr ⟨g a, (mem_filter.mp ha).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const, smul_eq_mul] using (sum_le_sum (s := S) fun b _ ↦ hg b)

theorem translate_count {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (c : A) (S : Finset A) : #(univ.filter fun z ↦ c + z ∈ S) ≤ #S := by
  refine card_le_card_of_injOn (fun z ↦ c + z) (fun _ h ↦ (mem_filter.mp h).2) ?_
  exact fun _ _ _ _ h ↦ add_left_cancel h

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Stopped
open scoped ENNReal

variable {X₀ Z₀ M S : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]

theorem rate_iff (x : X₀) (s : HwReg X₀ Z₀ M) : x ∈ rates s ↔ ¬ Fresh true x s := by
  simp only [rates, mem_union, mem_supp_iff, Option.isSome_iff_ne_none, Fresh, ite_true]
  tauto

theorem cap_iff (z : Z₀) (s : HwReg X₀ Z₀ M) : z ∈ caps s ↔ ¬ FreshH z s := by
  simp only [caps, mem_union, mem_supp_iff, Option.isSome_iff_ne_none, FreshH]
  tauto

private theorem subset_filter {A : Type} [Fintype A] {p q : A → Prop}
    [DecidablePred q] (h : ∀ a, p a → q a) :
    @Finset.filter A p (fun _ ↦ Classical.propDecidable _) univ ⊆ univ.filter q := fun a ha ↦
  mem_filter.mpr ⟨mem_univ a, h a (mem_filter.mp ha).2⟩

/-- Live K to K' collision mass. Only a bound on each column of this row is needed. -/
theorem k_next (m₀ : Finset S × M) (x : X₀) (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (g : Z₀ → X₀) (hg : ∀ y, #(univ.filter fun z ↦ g z = y) ≤ 4)
    {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh false x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(rates a.2) ≤ 2^77) :
    ∑ z, ∑ m, diagMass {a | ¬Fresh true (g z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK x u)))) E e).branch (some z,m)) ρ.matrix) ≤
        ((2^77*4 : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK x u) (fun z m ↦ (some z,m)) false x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬Fresh true (g z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← rate_iff, rates_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((preimage_count g (rates a.2) 4 hg).trans
      (Nat.mul_le_mul_right _ (hn a h)))
    exact subset_filter fun z ↦ (rate_iff (g z) a.2).mpr

/-- Live K' to H collision mass, valid for every translated capacity. -/
theorem k'_next (m₀ : Finset S × M) (x : X₀) (u : (Finset S × M) → Option Z₀ → Finset S × M)
    (c : Z₀) {B : QReg} (E : QReg) (e : B ≃ Unit × E) (ρ : SubState (B × State X₀ Z₀ S M))
    (hf : QuerySupportedOn Prod.snd {s | Fresh true x s} ρ.matrix)
    (hn : ∀ a, ρ.matrix a a ≠ 0 → #(caps a.2) ≤ 2^77) :
    ∑ z, ∑ m, diagMass {a | ¬FreshH (c + z) a.2}
      ((((runtimeR m₀).queryStep (.inl (.inl (.inr (.readK' x u)))) E e).branch (some z,m)) ρ.matrix) ≤
        ((2^77 : ℕ) : ℝ≥0∞) * (Fintype.card Z₀ : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.matrix.trace.re := by
  refine downstream m₀ (.readK' x u) (fun z m ↦ (some z,m)) true x u
    (fun _ _ ↦ rfl) (fun z ↦ {s | ¬FreshH (c + z) s}) ?_ E e ρ hf _ ?_
  · intro z m t s h
    simp only [Set.mem_ofPred_eq, ← cap_iff, caps_eq (x := x) (u := u) (r := (some z,m)) (t := t) (s := s) h]
  · intro a h
    refine le_trans (card_le_card ?_) ((translate_count c (caps a.2)).trans (hn a h))
    exact subset_filter fun z ↦ (cap_iff (c + z) a.2).mpr

end leanSphincs.QuantumGame.Qrpm.Live
