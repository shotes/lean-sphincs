module

public import Proof.Qrpm.Multi.GuardSites
public import Proof.Qrpm.Multi.Counts

@[expose] public section

/-!
# The global guards of the joint book

The guards exclude the actual frozen middle rates and capacities of all users (`frozenRates`,
`frozenCaps`, at most `n 2^64 ≤ 2^104`), the static trial sites of all users (`trialRates`,
`trialCaps`, at most `n 2^50 ≤ 2^90`) and the whole common saved history (`cutSaved`, at most
`2^87`), hence at most `2^105` sites per set (`guard_card`). Every reachable page fits `2^87`
calls, so its cells are excluded (`guard_saved`). With the selected user's scalar `2^76` allowance
and grade `≤ 2^156`, the guards miss at most `guardFee = 2^-352` per read (`misses`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Live Trial Book
open scoped ENNReal

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- Structural rows are shared across the lifetime of all pages. -/
noncomputable def frozenRates :=
  Finset.univ.biUnion fun i ↦ frozenK' π p (A i) (T i) (y i) f

noncomputable def frozenCaps :=
  Finset.univ.biUnion fun i ↦ frozenH π p (A i) (T i) (y i) f

noncomputable def trialRates : Finset X :=
  letI := p.params
  Finset.univ.biUnion fun i ↦ SkeletonMixed.trialXis (material p (A i) (T i)) (y i) π t.2.1

noncomputable def trialCaps : Finset Z :=
  letI := p.params
  Finset.univ.biUnion fun i ↦ SkeletonMixed.trialCaps (material p (A i) (T i)) (y i) π t.2.1 t.2.2

noncomputable def guardX (h : Hist) : Finset X :=
  frozenRates π p A T y f ∪ trialRates π p A T y t ∪ cutSaved h.1

noncomputable def guardZ (h : Hist) : Finset Z :=
  frozenCaps π p A T y f ∪ trialCaps π p A T y t ∪ cutSaved h.2

private theorem card_all {α : Type} [DecidableEq α] (s : Fin n → Finset α) {k : ℕ}
    (h : ∀ i, (s i).card ≤ k) : (Finset.univ.biUnion s).card ≤ n * k := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem frozen_card (hn : n ≤ 2^40) :
    (frozenRates π p A T y f).card ≤ 2^104 ∧ (frozenCaps π p A T y f).card ≤ 2^104 := by
  let _ := p.params
  have h : n * 2^64 ≤ 2^104 := (Nat.mul_le_mul_right _ hn).trans_eq (by norm_num)
  constructor
  · exact (card_all _ fun _ ↦ Finset.card_image_le.trans
      (Finset.card_univ.trans_le (card_round_le p))).trans h
  · exact (card_all _ fun _ ↦ Finset.card_image_le.trans
      (Finset.card_univ.trans_le (card_round_le p))).trans h

theorem trial_card (hn : n ≤ 2^40) :
    (trialRates π p A T y t).card ≤ 2^90 ∧ (trialCaps π p A T y t).card ≤ 2^90 := by
  let _ := p.params
  have h : n * 2^50 ≤ 2^90 := (Nat.mul_le_mul_right _ hn).trans_eq (by norm_num)
  exact ⟨(card_all _ fun i ↦ card_trialXis_le π p (A i) (T i) (y i) t).trans h,
    (card_all _ fun i ↦ card_trialCaps_le π p (A i) (T i) (y i) t).trans h⟩

private theorem card_sites {α : Type} [DecidableEq α] {s v : Finset α} (h : Finset α)
    (hs : s.card ≤ 2^104) (hv : v.card ≤ 2^90) :
    (s ∪ v ∪ cutSaved h).card ≤ 2^105 :=
  (Finset.card_union_le _ _).trans ((Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hs hv))
    (card_cutSaved_le h)).trans (by norm_num))

/-- **At most `2^105` sites per set**: `2^104 + 2^90 + 2^87 ≤ 2^105`. -/
theorem guard_card (hn : n ≤ 2^40) (h : Hist) :
    (guardX π p A T y f t h).card ≤ 2^105 ∧ (guardZ π p A T y f t h).card ≤ 2^105 := by
  have hf := frozen_card π p A T y f hn
  have ht := trial_card π p A T y t hn
  exact ⟨card_sites h.1 hf.1 ht.1, card_sites h.2 hf.2 ht.2⟩

/-- **No reachable page is erased**: the cut is the identity on every page of at most `2^87`
calls, far beyond the scalar cutoff `2^38`. -/
theorem guard_saved {L : List Trial.Call} (h : L.length ≤ 2^87) :
    (Trial.pageReg π L).2.2 ⊆ guardX π p A T y f t (initialHist π L) ∧
    (Trial.pageReg π L).1 ⊆ guardZ π p A T y f t (initialHist π L) := by
  unfold guardX guardZ
  rw [(cutSaved_initialHist π h).1, (cutSaved_initialHist π h).2]
  exact ⟨Finset.subset_union_right, Finset.subset_union_right⟩

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

noncomputable def first (h : Hist) := rateGuard (S := S) (M := M) π (guardX π p A T y f t h)
noncomputable def second (h : Hist) :=
  capGuard (S := S) (M := M) π (guardX π p A T y f t h) (guardZ π p A T y f t h)

/-- **The guards miss at most `2^-352` per read.** The grading witness may come from the selected
key (grade `≤ 2^156`, its scalar `2^76` allowance); the guards exclude the sites of all keys. -/
theorem misses (hn : n ≤ 2^40) (i : Fin n) (m₀ : Finset S × M) {D : QReg}
    (inp : Base → GraphSigner.Input) (ht : Thin π) {Tg : ℕ} (hTg : Tg ≤ 2^156) (bs : List Base) :
    Trial.Misses (A := D) m₀ π (first π p A T y f t) (second π p A T y f t)
      inp p (material p (A i) (T i)) (y i) f Tg bs Parallel.Qrpm.guardFee
        Parallel.Qrpm.guardFee :=
  misses_global π p (A i) (T i) (y i) f (guardX π p A T y f t) (guardZ π p A T y f t)
    (fun h ↦ (guard_card π p A T y f t hn h).1) (fun h ↦ (guard_card π p A T y f t hn h).2)
    m₀ inp ht hTg bs

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
