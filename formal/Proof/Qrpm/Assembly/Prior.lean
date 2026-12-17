module

public import Proof.Qrpm.Assembly.LoadKeccak
public import Proof.Quantum.Stopped.GradesPrior
public import Proof.Quantum.Sponge.Oracle.Runtime

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Finset Spec QuantumBridge Stopped Stopped.Grades _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

/-- All three databases matter, even though the last cell alone supplies the
output XOR mask. We count incidences, not pairs of records. -/
def size (D : DbReg X Z) : ℕ := D.1.size + D.2.1.size + D.2.2.size

variable {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}

def incident (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (D : DbReg X Z) (d : Lab) : Prop :=
  capCell k k' π (hmIn P root d) ∈ supp D.1 ∨
    (hmIn P root d).1 ∈ supp D.2.1 ∨ rateOut k π (hmIn P root d) ∈ supp D.2.2

def touched (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (D : DbReg X Z) : Finset Lab :=
  (supp D.1).biUnion (cellLabels P root k k' π) ∪
    ((univ.filter fun d ↦ (hmIn P root d).1 ∈ supp D.2.1) ∪
      (univ.filter fun d ↦ rateOut k π (hmIn P root d) ∈ supp D.2.2))

theorem mem_touched {D : DbReg X Z} {d : Lab} :
    d ∈ touched P root k k' π D ↔ incident P root k k' π D d := by
  simp [touched, mem_cellLabels, incident]

private theorem preimage_count {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A → B) (s : Finset B) (hi : Function.Injective f) :
    #(univ.filter fun d ↦ f d ∈ s) ≤ #s :=
  card_le_card_of_injOn f (fun _ h ↦ (mem_filter.mp h).2) hi.injOn

theorem touched_card (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (D : DbReg X Z) :
    #(touched P root k k' π D) ≤ 18 * size D := by
  let H := (supp D.1).biUnion (cellLabels P root k k' π)
  let K := univ.filter fun d ↦ (hmIn P root d).1 ∈ supp D.2.1
  let J := univ.filter fun d ↦ rateOut k π (hmIn P root d) ∈ supp D.2.2
  have hh : #H ≤ 18 * D.1.size := by
    refine card_biUnion_le.trans ((sum_le_sum fun z _ ↦ card_cellLabels_le hs.2 z).trans_eq ?_)
    rw [sum_const, card_supp, smul_eq_mul, mul_comm]
  have hk : #K ≤ D.2.1.size := preimage_count _ _ (hmIn_fst_injective hp hr)
  have hj : #J ≤ D.2.2.size := preimage_count _ _ hs.1
  refine (card_union_le H (K ∪ J)).trans ?_
  have := card_union_le K J
  unfold size
  omega

/-- The live database, previously programmed cells and any same-message
alias labels can be charged in the same signing projection. `σ` may include
arbitrary entangled workspace. Only the diagonal support needs to be bounded.
At incidence eighteen per `h` cell: `18 (6 q + K) + 64 ≤ 108 q + 2^53`. -/
theorem prior (p : Profile) {α : Type} [Fintype α] (m : α → Req) (D W : α → DbReg X Z)
    (self : α → Finset Lab) (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48)
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (hsize : ∀ a, 0 < (σ a a).re → size (D a) + size (W a) ≤ 6*q + K)
    (hself : ∀ a, 0 < (σ a a).re → #(self a) ≤ 64) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π (D a) ∪
        touched P root k k' π (W a) ∪ self a, d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re := by
  refine avg_diagMass_window_le_adaptive (fun a ↦ Prod.mk (m a))
    (fun _ _ _ h ↦ (Prod.mk.inj h).2) _ (limit p) hσ ?_
  intro a ha
  have hD := touched_card hp hr hs (D a)
  have hW := touched_card hp hr hs (W a)
  have h := hsize a ha
  have hw := hself a ha
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  norm_num at hk ⊢
  omega

theorem outside {D : DbReg X Z} {d : Lab} (hd : d ∉ touched P root k k' π D) :
    D.1 (capCell k k' π (hmIn P root d)) = none ∧
    D.2.1 (hmIn P root d).1 = none ∧ D.2.2 (rateOut k π (hmIn P root d)) = none := by
  simpa [mem_touched, incident, supp] using hd

end leanSphincs.QuantumGame.Qrpm.Load
