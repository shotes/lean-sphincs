module

public import Proof.Qrpm.Multi.DigestLoad
public import Proof.Qrpm.Parallel.Retire
public import Proof.Quantum.Multi.Memo

@[expose] public section

/-!
# Physical incidences of the digest labels of all users

The reference coordinates of a global label `z = (i, (m, b))` are those of its owner's `H_msg`
input `gIn P root z`: the input rate (a `k` cell), the middle rate `rateOut k π` (a `k'` cell) and
the `h` cell `capCell k k' π`. The memo is keyed by `(i, m)` (`Keyed.Key n`).

* `gWeights t`: the incidence counts of **all** labels whose key is not yet requested;
  `gFiberWeights_le`: on the global occupancy `DigestLoad1024` they are at most `1` on `k` and `k'`
  cells and `G = 1024` on `h` cells (`gWeights_le1024`), for every memo and every key predicate.
  This global load is distinct from the local loads `18`/`36` of one user.
* `gPot`: the weighted grade at these weights, with arbitrary exclusion sets (the global
  structural rows).
* `gPot_update`: a first request for `(i, m)` retires exactly the incidences of that key, even
  for cells shared with other keys or users; `keyWeights_eq`: these are the scalar incidences
  `Scan.msgWeights` of user `i`.
* `retire_count`: the labels of `(i, m)` incident to the live databases, to the actual hardwire or
  self-aliased are at most the retired incidences plus `38 = 2 + 36`, given two incident bases per
  request for the exclusion sets (`hload`) and the local `SelfLoad36` of user `i`, not `G`. The
  other summands cancel exactly.
* `hload_of_three`: no three distinct incident bases of one request give the two-base set.
* `gPot_eq_sum`: the global potential is the sum of the users' scalar potentials `Scan.pot` with
  the same exclusion sets, each at its slice of the keyed memo.
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open leanSphincs.QuantumGame.Parallel.Qrpm.Scan (Weights weightGrade regW hwW wGrade)
open Spec Private QuantumBridge Stopped _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open Stopped.Grades (supp)

variable {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))

/-- The signing key of a global label. -/
def gkey (z : GLab n) : Keyed.Key n := (z.1, z.2.1)

/-! ## Incidence weights -/

/-- Labels at an `h` cell whose key satisfies `o`. -/
def gFiberH (o : Keyed.Key n → Prop) [DecidablePred o] (z : Z) : Finset (GLab n) :=
  univ.filter fun d ↦ o (gkey d) ∧ capCell k k' π (gIn P root d) = z

/-- Labels entering at a rate (`k` cell) whose key satisfies `o`. -/
def gFiberK (o : Keyed.Key n → Prop) [DecidablePred o] (x : X) : Finset (GLab n) :=
  univ.filter fun d ↦ o (gkey d) ∧ (gIn P root d).1 = x

/-- Labels with a middle rate (`k'` cell) whose key satisfies `o`. -/
def gFiberK' (o : Keyed.Key n → Prop) [DecidablePred o] (x : X) : Finset (GLab n) :=
  univ.filter fun d ↦ o (gkey d) ∧ rateOut k π (gIn P root d) = x

/-- The incidence counts of the labels whose key satisfies `o`. -/
def gFiberWeights (o : Keyed.Key n → Prop) [DecidablePred o] : Weights X Z :=
  ⟨fun z ↦ #(gFiberH P root k k' π o z), fun x ↦ #(gFiberK P root o x),
    fun x ↦ #(gFiberK' P root k π o x)⟩

/-- **The global incidence weights at the keyed memo `t`**: labels of keys not yet requested. -/
def gWeights (t : Keyed.Memo (Keyed.Key n)) : Weights X Z :=
  gFiberWeights P root k k' π fun κ ↦ t κ = none

/-- The incidences of the single key `κ`. -/
def keyWeights (κ : Keyed.Key n) : Weights X Z := gFiberWeights P root k k' π fun κ' ↦ κ' = κ

variable (Hh : Finset Z) (Hk Hk' : Finset X)

/-- **The global potential** at the keyed memo `t`: the weighted grade at the global incidence
weights, off the exclusion sets. -/
def gPot {N : Type} (t : Keyed.Memo (Keyed.Key n)) (s : HwReg X Z N) : ℕ :=
  weightGrade (gWeights P root k k' π t) Hh Hk Hk' s

variable {P root k k' π}

/-! ## Global load 1024 -/

/-- **Every global weight is at most `1` on rates and `1024` on capacities** on `DigestLoad1024`,
for every key predicate. -/
theorem gFiberWeights_le (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (hinj : Function.Injective P) (hs : DigestLoad1024 P root k k' π)
    (o : Keyed.Key n → Prop) [DecidablePred o] :
    (∀ z, (gFiberWeights P root k k' π o).h z ≤ 1024) ∧
      (∀ x, (gFiberWeights P root k k' π o).k x ≤ 1) ∧
        ∀ x, (gFiberWeights P root k k' π o).k' x ≤ 1 := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only [gFiberWeights]
  · refine (card_le_card fun d ↦ ?_).trans (hs.2 z)
    simp only [gFiberH, mem_filter, mem_univ, true_and]
    exact And.right
  · exact Parallel.Qrpm.Scan.card_filter_le_one (gIn_fst_injective hP hr hinj)
      (fun d ↦ o (gkey d)) x
  · exact Parallel.Qrpm.Scan.card_filter_le_one (f := fun d ↦ rateOut k π (gIn P root d)) hs.1
      (fun d ↦ o (gkey d)) x

theorem gWeights_le1024 (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N)
    (hinj : Function.Injective P) (hs : DigestLoad1024 P root k k' π)
    (t : Keyed.Memo (Keyed.Key n)) : (gWeights P root k k' π t).Le 1024 := by
  obtain ⟨h1, h2, h3⟩ := gFiberWeights_le hP hr hinj hs fun κ ↦ t κ = none
  exact ⟨h1, fun x ↦ (h2 x).trans (by norm_num), fun x ↦ (h3 x).trans (by norm_num)⟩

/-! ## Retirement of one key -/

section retire

variable {t : Keyed.Memo (Keyed.Key n)} {κ : Keyed.Key n}

theorem gfilter_split (ht : t κ = none) (w : Word) (Q : GLab n → Prop) [DecidablePred Q] :
    #(univ.filter fun d : GLab n ↦ t (gkey d) = none ∧ Q d) =
      #(univ.filter fun d : GLab n ↦ Function.update t κ (some w) (gkey d) = none ∧ Q d) +
        #(univ.filter fun d : GLab n ↦ gkey d = κ ∧ Q d) := by
  have e : (univ.filter fun d : GLab n ↦ t (gkey d) = none ∧ Q d) =
      (univ.filter fun d : GLab n ↦ Function.update t κ (some w) (gkey d) = none ∧ Q d) ∪
        (univ.filter fun d : GLab n ↦ gkey d = κ ∧ Q d) := by
    ext d
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hd : gkey d = κ
    · simp [hd, ht]
    · simp [hd]
  have hdis : Disjoint
      (univ.filter fun d : GLab n ↦ Function.update t κ (some w) (gkey d) = none ∧ Q d)
      (univ.filter fun d : GLab n ↦ gkey d = κ ∧ Q d) := by
    refine disjoint_filter.mpr fun d _ h h' ↦ ?_
    rw [h'.1, Function.update_self] at h
    exact Option.some_ne_none w h.1
  rw [e, card_union_of_disjoint hdis]

/-- **A first request retires exactly the incidences of its key.** -/
theorem gPot_update (ht : t κ = none) (w : Word) {N : Type} (s : HwReg X Z N) :
    gPot P root k k' π Hh Hk Hk' t s =
      gPot P root k k' π Hh Hk Hk' (Function.update t κ (some w)) s +
        weightGrade (keyWeights P root k k' π κ) Hh Hk Hk' s := by
  unfold gPot
  refine Parallel.Qrpm.Scan.weightGrade_split Hh Hk Hk' (fun z ↦ ?_) (fun x ↦ ?_)
    (fun x ↦ ?_) s <;> dsimp only [gWeights, keyWeights, gFiberWeights, gFiberH, gFiberK, gFiberK']
  · exact gfilter_split ht w fun d ↦ capCell k k' π (gIn P root d) = z
  · exact gfilter_split ht w fun d ↦ (gIn P root d).1 = x
  · exact gfilter_split ht w fun d ↦ rateOut k π (gIn P root d) = x

/-- The global labels of key `(i, m)` are user `i`'s labels of `m`. -/
theorem card_key_filter (i : Fin n) (m : Req) (Q : GLab n → Prop) [DecidablePred Q] :
    #(univ.filter fun d : GLab n ↦ gkey d = (i, m) ∧ Q d) =
      #(univ.filter fun d : Lab ↦ d.1 = m ∧ Q (i, d)) := by
  have e : (univ.filter fun d : GLab n ↦ gkey d = (i, m) ∧ Q d) =
      (univ.filter fun d : Lab ↦ d.1 = m ∧ Q (i, d)).map
        ⟨Prod.mk i, Prod.mk_right_injective i⟩ := by
    ext ⟨j, d⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, gkey,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hm⟩, hQ⟩
      exact ⟨d, ⟨hm, hQ⟩, rfl, rfl⟩
    · rintro ⟨d', ⟨hm, hQ⟩, rfl, rfl⟩
      exact ⟨⟨rfl, hm⟩, hQ⟩
  rw [e, card_map]

/-- **The incidences of key `(i, m)` are user `i`'s scalar incidences of `m`.** -/
theorem keyWeights_eq (i : Fin n) (m : Req) :
    keyWeights P root k k' π (i, m) = Parallel.Qrpm.Scan.msgWeights (P i) (root i) k k' π m := by
  simp only [keyWeights, gFiberWeights, Parallel.Qrpm.Scan.msgWeights,
    Parallel.Qrpm.Scan.fiberWeights, Weights.mk.injEq, gFiberH, gFiberK, gFiberK',
    Parallel.Qrpm.Scan.fiberH, Parallel.Qrpm.Scan.fiberK, Parallel.Qrpm.Scan.fiberK']
  refine ⟨funext fun c ↦ ?_, funext fun c ↦ ?_, funext fun c ↦ ?_⟩
  · exact card_key_filter i m fun d ↦ capCell k k' π (gIn P root d) = c
  · exact card_key_filter i m fun d ↦ (gIn P root d).1 = c
  · exact card_key_filter i m fun d ↦ rateOut k π (gIn P root d) = c

/-- **The retirement count on a basis register**, for the global potential. The labels of
`(i, m)` incident to the live databases, to the actual hardwire or self-aliased are at most the
incidences retired by the first request for `(i, m)` plus `38`: two structural bases and thirty-six
self-aliases. -/
theorem retire_count {i : Fin n} {m : Req} (ht : t (i, m) = none) (w : Word)
    (hload : ∃ S : Finset Base, #S ≤ 2 ∧
      ∀ b, Hit (P i) (root i) k k' π Hh Hk Hk' (m, b) → b ∈ S)
    (ha : SelfLoad36 (P i) (root i) k k' π) {N : Type} (s : HwReg X Z N) :
    #((touched (P i) (root i) k k' π s.1 ∪ touched (P i) (root i) k k' π s.2.1 ∪
        aliasLabels (P i) (root i) k k' π m).filter fun d ↦ d.1 = m) +
      gPot P root k k' π Hh Hk Hk' (Function.update t (i, m) (some w)) s ≤
      gPot P root k k' π Hh Hk Hk' t s + 38 := by
  obtain ⟨S, hS, hSm⟩ := hload
  have hhit : #(univ.filter fun d : Lab ↦ d.1 = m ∧
      Hit (P i) (root i) k k' π Hh Hk Hk' d) ≤ 2 := by
    refine (card_le_card (t := S.image (Prod.mk m)) ?_).trans (card_image_le.trans hS)
    rintro ⟨m', b⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rintro ⟨rfl, hd⟩
    exact ⟨b, hSm b hd, rfl⟩
  have hal : #(aliasLabels (P i) (root i) k k' π m) ≤ 36 := card_image_le.trans (ha m)
  have hD := Parallel.Qrpm.Scan.card_touched_le (P := P i) (root := root i) (k := k) (k' := k')
    (π := π) (m := m) s.1
  have hW := Parallel.Qrpm.Scan.card_touched_hw_le Hh Hk Hk' (P := P i) (root := root i) (k := k)
    (k' := k') (π := π) (m := m) s.2.1
  have hu := gPot_update (P := P) (root := root) (k := k) (k' := k') (π := π) Hh Hk Hk' ht w s
  rw [keyWeights_eq] at hu
  rw [filter_union, filter_union]
  have h₁ := card_union_le ((touched (P i) (root i) k k' π s.1).filter fun d ↦ d.1 = m)
    ((touched (P i) (root i) k k' π s.2.1).filter fun d ↦ d.1 = m)
  have h₂ := card_union_le (((touched (P i) (root i) k k' π s.1).filter fun d ↦ d.1 = m) ∪
    ((touched (P i) (root i) k k' π s.2.1).filter fun d ↦ d.1 = m))
    ((aliasLabels (P i) (root i) k k' π m).filter fun d ↦ d.1 = m)
  have h₃ := card_filter_le (aliasLabels (P i) (root i) k k' π m) fun d ↦ d.1 = m
  unfold weightGrade at hu
  omega

end retire

/-- **No three distinct incident bases of a request leave at most two incident bases.** -/
theorem hload_of_three {H : Base → Prop}
    (h : ∀ b₁ b₂ b₃, b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ → H b₁ → H b₂ → H b₃ → False) :
    ∃ S : Finset Base, #S ≤ 2 ∧ ∀ b, H b → b ∈ S := by
  classical
  by_cases h1 : ∃ b, H b
  · obtain ⟨b₁, hb₁⟩ := h1
    by_cases h2 : ∃ b, b ≠ b₁ ∧ H b
    · obtain ⟨b₂, hne, hb₂⟩ := h2
      refine ⟨{b₁, b₂}, (card_insert_le _ _).trans (by rw [card_singleton]), fun b hb ↦ ?_⟩
      by_contra hn
      rw [mem_insert, mem_singleton, not_or] at hn
      exact h b₁ b₂ b (Ne.symm hne) (Ne.symm hn.1) (Ne.symm hn.2) hb₁ hb₂ hb
    · refine ⟨{b₁}, by rw [card_singleton]; omega, fun b hb ↦ ?_⟩
      by_contra hn
      exact h2 ⟨b, by simpa using hn, hb⟩
  · exact ⟨∅, by rw [card_empty]; omega, fun b hb ↦ (h1 ⟨b, hb⟩).elim⟩

/-! ## The summed form -/

section sum

theorem wGrade_sum {A Y ι : Type} [Fintype A] [DecidableEq A] (s : Finset ι) (w : ι → A → ℕ)
    (E : Finset A) (D : Database A Y) :
    wGrade (fun a ↦ ∑ i ∈ s, w i a) E D = ∑ i ∈ s, wGrade (w i) E D := by
  unfold wGrade
  exact Finset.sum_comm

/-- **The global potential is the sum of the users' scalar potentials** with the same exclusion
sets, each at its slice of the keyed memo. -/
theorem gPot_eq_sum (t : Keyed.Memo (Keyed.Key n)) {N : Type} (s : HwReg X Z N) :
    gPot P root k k' π Hh Hk Hk' t s = ∑ i : Fin n,
      Parallel.Qrpm.Scan.pot (P i) (root i) k k' π Hh Hk Hk' (fun m ↦ t (i, m)) s := by
  have hh : (gWeights P root k k' π t).h = fun z ↦ ∑ i : Fin n,
      (Parallel.Qrpm.Scan.weights (P i) (root i) k k' π fun m ↦ t (i, m)).h z :=
    funext fun z ↦ by
      simp only [gWeights, gFiberWeights, gFiberH, Parallel.Qrpm.Scan.weights,
        Parallel.Qrpm.Scan.fiberWeights, Parallel.Qrpm.Scan.fiberH]
      rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter, Fintype.sum_prod_type, gkey, gIn]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by congr
  have hk : (gWeights P root k k' π t).k = fun x ↦ ∑ i : Fin n,
      (Parallel.Qrpm.Scan.weights (P i) (root i) k k' π fun m ↦ t (i, m)).k x :=
    funext fun x ↦ by
      simp only [gWeights, gFiberWeights, gFiberK, Parallel.Qrpm.Scan.weights,
        Parallel.Qrpm.Scan.fiberWeights, Parallel.Qrpm.Scan.fiberK]
      rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter, Fintype.sum_prod_type, gkey, gIn]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by congr
  have hk' : (gWeights P root k k' π t).k' = fun x ↦ ∑ i : Fin n,
      (Parallel.Qrpm.Scan.weights (P i) (root i) k k' π fun m ↦ t (i, m)).k' x :=
    funext fun x ↦ by
      simp only [gWeights, gFiberWeights, gFiberK', Parallel.Qrpm.Scan.weights,
        Parallel.Qrpm.Scan.fiberWeights, Parallel.Qrpm.Scan.fiberK']
      rw [card_filter, Fintype.sum_prod_type]
      simp only [card_filter, Fintype.sum_prod_type, gkey, gIn]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by congr
  unfold gPot Parallel.Qrpm.Scan.pot weightGrade regW hwW
  rw [hh, hk, hk', wGrade_sum, wGrade_sum, wGrade_sum, wGrade_sum, wGrade_sum, wGrade_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]

end sum

end leanSphincs.QuantumGame.Multi.Qrpm

end
