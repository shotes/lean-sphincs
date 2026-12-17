module

public import Proof.Qrpm.Parallel.Growth
public import Proof.Qrpm.Assembly.EligibleWindow
public import Proof.Quantum.StaticWave.Pass

@[expose] public section

/-!
# Physical label incidences at the frozen digest labels

The labels of `H_msg` are fixed by the frozen masks `(k, k')`, the permutation and the public pair
`(P, root)`: label `d` enters at the rate `(hmIn P root d).1` (a `k` cell), leaves the first call at
the middle rate `rateOut k π (hmIn P root d)` (a `k'` cell) and reads `h` at the capacity
`capCell k k' π (hmIn P root d)`. These are its three physical incidences. They are never recomputed
from live answers.

For a memo `t` the weight of a tagged cell counts the incident labels `(m, b)` whose message is not
yet requested (`t m = none`), with multiplicity (`weights`). The potential `pot` is the weighted
grade of `Growth` at these weights: every occupied live cell, and every occupied hardwired cell
off the structural sets.

* `weights_le`: under `HStatic18` every weight is at most `18` (at most one on `k` and `k'` cells).
* `pot_update`: a first request for `m` retires exactly the incidences of `m` (`msgWeights m`),
  even when another message shares the physical cell.
* `retire_count`: on a basis register, the labels of `m` incident to the live databases, to the
  actual hardwire or self-aliased are at most the retired incidences plus `38`: two bases for the
  structural rows (`hload`) and thirty-six aliases (`SelfLoad36`).
-/

open Finset

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Scan

open Spec Private QuantumBridge Stopped _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  leanSphincs.QuantumGame.Qrpm.Load
open StaticWave.Cut (Memo)
open Stopped.Grades (supp)

variable (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))

/-! ## Incidence weights -/

/-- Labels at an `h` cell whose message satisfies `o`. -/
def fiberH (o : Req → Prop) [DecidablePred o] (z : Z) : Finset Lab :=
  univ.filter fun d ↦ o d.1 ∧ capCell k k' π (hmIn P root d) = z

/-- Labels entering at a rate (`k` cell) whose message satisfies `o`. -/
def fiberK (o : Req → Prop) [DecidablePred o] (x : X) : Finset Lab :=
  univ.filter fun d ↦ o d.1 ∧ (hmIn P root d).1 = x

/-- Labels with a middle rate (`k'` cell) whose message satisfies `o`. -/
def fiberK' (o : Req → Prop) [DecidablePred o] (x : X) : Finset Lab :=
  univ.filter fun d ↦ o d.1 ∧ rateOut k π (hmIn P root d) = x

/-- The incidence counts of the labels whose message satisfies `o`. -/
def fiberWeights (o : Req → Prop) [DecidablePred o] : Weights X Z :=
  ⟨fun z ↦ #(fiberH P root k k' π o z), fun x ↦ #(fiberK P root o x),
    fun x ↦ #(fiberK' P root k π o x)⟩

/-- **The incidence weights at memo `t`**: labels of messages not yet requested. -/
def weights (t : Memo) : Weights X Z := fiberWeights P root k k' π fun m ↦ t m = none

/-- The incidences of the single message `m`. -/
def msgWeights (m : Req) : Weights X Z := fiberWeights P root k k' π fun m' ↦ m' = m

section mem

variable {P root k k' π} {o : Req → Prop} [DecidablePred o] {d : Lab}

theorem mem_fiberH {z : Z} : d ∈ fiberH P root k k' π o z ↔ o d.1 ∧ capCell k k' π (hmIn P root d) = z := by
  simp [fiberH]

theorem mem_fiberK {x : X} : d ∈ fiberK P root o x ↔ o d.1 ∧ (hmIn P root d).1 = x := by
  simp [fiberK]

theorem mem_fiberK' {x : X} : d ∈ fiberK' P root k π o x ↔ o d.1 ∧ rateOut k π (hmIn P root d) = x := by
  simp [fiberK']

end mem

variable (Hh : Finset Z) (Hk Hk' : Finset X)

/-- **The potential** at memo `t`: the weighted grade at the incidence weights. -/
def pot {N : Type} (t : Memo) (s : HwReg X Z N) : ℕ :=
  weightGrade (weights P root k k' π t) Hh Hk Hk' s

variable {P root k k' π}

theorem card_filter_le_one {A B : Type} [Fintype A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f) (o : A → Prop) [DecidablePred o] (b : B) :
    #(univ.filter fun a ↦ o a ∧ f a = b) ≤ 1 :=
  card_le_one.mpr fun _ ha _ ha' ↦ hf (((mem_filter.mp ha).2.2).trans (mem_filter.mp ha').2.2.symm)

/-- **Every weight is at most eighteen** under `HStatic18`, for every message predicate. -/
theorem fiberWeights_le (hp : P.length = N) (hr : root.length = N) (hs : HStatic18 P root k k' π)
    (o : Req → Prop) [DecidablePred o] : (fiberWeights P root k k' π o).Le 18 := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only [fiberWeights]
  · refine (card_le_card ?_).trans (card_cellLabels_le hs.2 z)
    intro d
    rw [mem_fiberH, mem_cellLabels]
    exact And.right
  · have h := card_filter_le_one (hmIn_fst_injective hp hr) (fun d : Lab ↦ o d.1) x
    exact h.trans (Nat.le_of_ble_eq_true rfl)
  · have h := card_filter_le_one (f := fun d : Lab ↦ rateOut k π (hmIn P root d)) hs.1
      (fun d : Lab ↦ o d.1) x
    exact h.trans (Nat.le_of_ble_eq_true rfl)

theorem weights_le (hp : P.length = N) (hr : root.length = N) (hs : HStatic18 P root k k' π)
    (t : Memo) : (weights P root k k' π t).Le 18 :=
  fiberWeights_le hp hr hs (fun m ↦ t m = none)

/-! ## Retirement of one message -/

section retire

variable {t : Memo} {m : Req}

instance : DecidablePred (Hit P root k k' π Hh Hk Hk') := fun _ ↦ by
  unfold Hit
  infer_instance

theorem filter_split (ht : t m = none) (w : Word) (Q : Lab → Prop) [DecidablePred Q] :
    #(univ.filter fun d : Lab ↦ t d.1 = none ∧ Q d) =
      #(univ.filter fun d : Lab ↦ Function.update t m (some w) d.1 = none ∧ Q d) +
        #(univ.filter fun d : Lab ↦ d.1 = m ∧ Q d) := by
  have e : (univ.filter fun d : Lab ↦ t d.1 = none ∧ Q d) =
      (univ.filter fun d : Lab ↦ Function.update t m (some w) d.1 = none ∧ Q d) ∪
        (univ.filter fun d : Lab ↦ d.1 = m ∧ Q d) := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hd : d.1 = m
    · simp [hd, ht]
    · simp [hd]
  have hdis : Disjoint (univ.filter fun d : Lab ↦ Function.update t m (some w) d.1 = none ∧ Q d)
      (univ.filter fun d : Lab ↦ d.1 = m ∧ Q d) := by
    refine disjoint_filter.mpr fun d _ h h' ↦ ?_
    rw [h'.1, Function.update_self] at h
    exact Option.some_ne_none w h.1
  rw [e, card_union_of_disjoint hdis]

theorem wGrade_split {A Y : Type} [Fintype A] [DecidableEq A] {w w' w'' : A → ℕ}
    (h : ∀ a, w a = w' a + w'' a) (E : Finset A) (D : Database A Y) :
    wGrade w E D = wGrade w' E D + wGrade w'' E D := by
  unfold wGrade
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ h a

/-- The weighted grade is additive in the weights. -/
theorem weightGrade_split {ω ω' ω'' : Weights X Z} (hh : ∀ z, ω.h z = ω'.h z + ω''.h z)
    (hk : ∀ x, ω.k x = ω'.k x + ω''.k x) (hk' : ∀ x, ω.k' x = ω'.k' x + ω''.k' x)
    {N : Type} (s : HwReg X Z N) :
    weightGrade ω Hh Hk Hk' s = weightGrade ω' Hh Hk Hk' s + weightGrade ω'' Hh Hk Hk' s := by
  unfold weightGrade regW hwW
  rw [wGrade_split hh, wGrade_split hh, wGrade_split hk, wGrade_split hk, wGrade_split hk',
    wGrade_split hk']
  ring

/-- **A first request retires exactly the incidences of its message.** -/
theorem pot_update (ht : t m = none) (w : Word) {N : Type} (s : HwReg X Z N) :
    pot P root k k' π Hh Hk Hk' t s =
      pot P root k k' π Hh Hk Hk' (Function.update t m (some w)) s +
        weightGrade (msgWeights P root k k' π m) Hh Hk Hk' s := by
  unfold pot
  refine weightGrade_split Hh Hk Hk' (fun z ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) s <;>
    dsimp only [weights, msgWeights, fiberWeights, fiberH, fiberK, fiberK']
  · exact filter_split ht w fun d ↦ capCell k k' π (hmIn P root d) = z
  · exact filter_split ht w fun d ↦ (hmIn P root d).1 = x
  · exact filter_split ht w fun d ↦ rateOut k π (hmIn P root d) = x

/-- The labels of `m` incident to the live databases `D` are at most its weighted cells. -/
theorem card_touched_le (D : DbReg X Z) :
    #((touched P root k k' π D).filter fun d ↦ d.1 = m) ≤
      regW (msgWeights P root k k' π m) D := by
  have hsub : (touched P root k k' π D).filter (fun d ↦ d.1 = m) ⊆
      ((supp D.1).biUnion (fiberH P root k k' π (· = m)) ∪
        (supp D.2.1).biUnion (fiberK P root (· = m))) ∪
        (supp D.2.2).biUnion (fiberK' P root k π (· = m)) := by
    intro d
    rw [mem_filter, mem_touched, mem_union, mem_union, mem_biUnion, mem_biUnion, mem_biUnion]
    unfold incident
    simp only [mem_supp_iff, mem_fiberH, mem_fiberK, mem_fiberK']
    rintro ⟨h | h | h, hm⟩
    · exact Or.inl (Or.inl ⟨_, h, hm, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, h, hm, rfl⟩)
    · exact Or.inr ⟨_, h, hm, rfl⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_))
  dsimp only [regW, wGrade, msgWeights, fiberWeights]
  simp only [sdiff_empty]
  exact Nat.add_le_add (Nat.add_le_add card_biUnion_le card_biUnion_le) card_biUnion_le

/-- The labels of `m` incident to the hardwire `W` are at most its weighted cells off the
excluded sets, plus the labels of `m` incident to the excluded sets. -/
theorem card_touched_hw_le (W : Hw X Z) :
    #((touched P root k k' π W).filter fun d ↦ d.1 = m) ≤
      hwW (msgWeights P root k k' π m) Hh Hk Hk' W +
        #(univ.filter fun d : Lab ↦ d.1 = m ∧ Hit P root k k' π Hh Hk Hk' d) := by
  have hsub : (touched P root k k' π W).filter (fun d ↦ d.1 = m) ⊆
      (((supp W.1 \ Hh).biUnion (fiberH P root k k' π (· = m)) ∪
        (supp W.2.1 \ Hk).biUnion (fiberK P root (· = m))) ∪
        (supp W.2.2 \ Hk').biUnion (fiberK' P root k π (· = m))) ∪
        univ.filter fun d : Lab ↦ d.1 = m ∧ Hit P root k k' π Hh Hk Hk' d := by
    intro d
    rw [mem_filter, mem_touched, mem_union, mem_union, mem_union, mem_biUnion, mem_biUnion,
      mem_biUnion, mem_filter]
    unfold incident Hit
    simp only [mem_sdiff, mem_supp_iff, mem_fiberH, mem_fiberK, mem_fiberK', mem_univ, true_and]
    rintro ⟨hd, hm⟩
    by_cases hH : capCell k k' π (hmIn P root d) ∈ Hh ∨ (hmIn P root d).1 ∈ Hk ∨
        rateOut k π (hmIn P root d) ∈ Hk'
    · exact Or.inr ⟨hm, hH⟩
    simp only [not_or] at hH
    rcases hd with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨h, hH.1⟩, hm, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨h, hH.2.1⟩, hm, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, ⟨h, hH.2.2⟩, hm, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    |>.trans ?_
  dsimp only [hwW, wGrade, msgWeights, fiberWeights]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add card_biUnion_le card_biUnion_le) card_biUnion_le) _

/-- **The retirement count on a basis register.** The labels of `m` incident to the live
databases, to the actual hardwire or self-aliased are at most the incidences retired by the first
request for `m` plus `38`. -/
theorem retire_count (ht : t m = none) (w : Word)
    (hload : ∃ S : Finset Base, #S ≤ 2 ∧ ∀ b, Hit P root k k' π Hh Hk Hk' (m, b) → b ∈ S)
    (ha : SelfLoad36 P root k k' π) {N : Type} (s : HwReg X Z N) :
    #((touched P root k k' π s.1 ∪ touched P root k k' π s.2.1 ∪
        aliasLabels P root k k' π m).filter fun d ↦ d.1 = m) +
      pot P root k k' π Hh Hk Hk' (Function.update t m (some w)) s ≤
      pot P root k k' π Hh Hk Hk' t s + 38 := by
  obtain ⟨S, hS, hSm⟩ := hload
  have hhit : #(univ.filter fun d : Lab ↦ d.1 = m ∧ Hit P root k k' π Hh Hk Hk' d) ≤ 2 := by
    refine (card_le_card (t := S.image (Prod.mk m)) ?_).trans (card_image_le.trans hS)
    rintro ⟨m', b⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rintro ⟨rfl, hd⟩
    exact ⟨b, hSm b hd, rfl⟩
  have hal : #(aliasLabels P root k k' π m) ≤ 36 := card_image_le.trans (ha m)
  have hD := card_touched_le (P := P) (root := root) (k := k) (k' := k') (π := π) (m := m) s.1
  have hW := card_touched_hw_le Hh Hk Hk' (P := P) (root := root) (k := k) (k' := k') (π := π)
    (m := m) s.2.1
  have hu := pot_update (P := P) (root := root) (k := k) (k' := k') (π := π) Hh Hk Hk' ht w s
  rw [filter_union, filter_union]
  have h₁ := card_union_le ((touched P root k k' π s.1).filter fun d ↦ d.1 = m)
    ((touched P root k k' π s.2.1).filter fun d ↦ d.1 = m)
  have h₂ := card_union_le (((touched P root k k' π s.1).filter fun d ↦ d.1 = m) ∪
    ((touched P root k k' π s.2.1).filter fun d ↦ d.1 = m))
    ((aliasLabels P root k k' π m).filter fun d ↦ d.1 = m)
  have h₃ := card_filter_le (aliasLabels P root k k' π m) fun d ↦ d.1 = m
  unfold weightGrade at hu
  omega

end retire

end leanSphincs.QuantumGame.Parallel.Qrpm.Scan
