module

public import Proof.Qrpm.Parallel.SparseDef
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Greedy matchings among line hits

`exists_subset_pairwise` extracts `k` pairwise non-conflicting members from a finite set in which
every member conflicts with at most `c` members, as soon as `c k` is below its size.

For the hits `lineHits π x x'`, two hits conflict when they share a domain point (`lineConf`). Under
`PermGood π G` every domain point lies on at most `2 G` hits (`card_filter_lineConf_le`), so a hit
conflicts with at most `4 G`. `exists_lineSep` then gives `k` hits whose `2 k` domain points are
distinct (`LineSep`) once there are more than `4 G k` hits.
-/

namespace Quantum.Sponge.Short

open Finset

/-- **Greedy extraction**: if each member of `E` conflicts with at most `c` members of `E` (itself
included) and `c k < |E|`, then `E` has `k` pairwise non-conflicting members. -/
theorem exists_subset_pairwise {β : Type} [DecidableEq β] (conf : β → β → Prop)
    [DecidableRel conf] (hrefl : ∀ e, conf e e) (hsymm : ∀ e e', conf e e' → conf e' e)
    (c : ℕ) : ∀ (k : ℕ) (E : Finset β), (∀ e ∈ E, #(E.filter (conf e)) ≤ c) → c * k < #E →
      ∃ M ⊆ E, #M = k ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ¬conf e e'
  | 0, _, _, _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | k + 1, E, hc, hk => by
    rw [Nat.mul_succ] at hk
    obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 (by omega)
    have hsplit := card_filter_add_card_filter_not (s := E) (conf e)
    have hce := hc e he
    obtain ⟨M, hME, hMc, hM⟩ := exists_subset_pairwise conf hrefl hsymm c k
      (E.filter fun e' ↦ ¬conf e e')
      (fun e₁ h₁ ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hc e₁ (mem_filter.1 h₁).1))
      (by omega)
    have heM : e ∉ M := fun h ↦ (mem_filter.1 (hME h)).2 (hrefl e)
    refine ⟨insert e M, insert_subset he (hME.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem heM, hMc]
    · intro a ha b hb hab
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (mem_filter.1 (hME hb)).2
      · exact fun h ↦ (mem_filter.1 (hME ha)).2 (hsymm _ _ h)
      · exact hM a ha b hb hab

variable {X Z : Type}

/-- Two hits of the lines `x, x'` conflict when a domain point of `e'` is a domain point of `e`. -/
def lineConf (x x' : X) (e e' : Z × Z) : Prop :=
  (x, e'.1) = (x, e.1) ∨ (x', e'.2) = (x, e.1) ∨ (x, e'.1) = (x', e.2) ∨ (x', e'.2) = (x', e.2)

theorem lineConf_refl (x x' : X) (e : Z × Z) : lineConf x x' e e :=
  Or.inl rfl

theorem lineConf_symm {x x' : X} {e e' : Z × Z} (h : lineConf x x' e e') : lineConf x x' e' e := by
  rcases h with h | h | h | h
  exacts [Or.inl h.symm, Or.inr (Or.inr (Or.inl h.symm)), Or.inr (Or.inl h.symm),
    Or.inr (Or.inr (Or.inr h.symm))]

/-- `2 k` distinct domain points: the `k` pairs `(x, a)`, `(x', b)` for `(a, b) ∈ M` never share a
point, within a pair or across pairs. -/
def LineSep (x x' : X) (M : Finset (Z × Z)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, (x, e.1) ≠ (x', e'.2) ∧ (e ≠ e' → e.1 ≠ e'.1 ∧ e.2 ≠ e'.2)

theorem LineSep.mono {x x' : X} {M M' : Finset (Z × Z)} (h : LineSep x x' M) (hM : M' ⊆ M) :
    LineSep x x' M' :=
  fun e he e' he' ↦ h e (hM he) e' (hM he')

variable [Fintype Z] [DecidableEq X] [DecidableEq Z]

instance (x x' : X) : DecidableRel (lineConf (Z := Z) x x') := fun _ _ ↦ by
  unfold lineConf
  infer_instance

variable [AddCommGroup Z] (π : Equiv.Perm (X × Z))

/-- The hits through a fixed point `u` as first point are at most `G`, under `PermGood π G`. -/
theorem card_filter_fst_eq_le {G : ℕ} (hπ : PermGood π G) (x x' : X) (u : X × Z) :
    #((lineHits π x x').filter fun e ↦ (x, e.1) = u) ≤ G := by
  refine (card_le_card_of_injOn Prod.snd (t := univ.filter fun b : Z ↦ (π (x', b)).1 = (π u).1)
    ?_ ?_).trans (hπ.rate x' (π u).1)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_lineHits, mem_univ, true_and] at he ⊢
    rw [← he.2, he.1.2]
  · intro e he e' he' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_lineHits] at he he'
    exact Prod.ext (Prod.mk.inj (he.2.trans he'.2.symm)).2 h

/-- The hits through a fixed point `u` as second point are at most `G`, under `PermGood π G`. -/
theorem card_filter_snd_eq_le {G : ℕ} (hπ : PermGood π G) (x x' : X) (u : X × Z) :
    #((lineHits π x x').filter fun e ↦ (x', e.2) = u) ≤ G := by
  refine (card_le_card_of_injOn Prod.fst (t := univ.filter fun a : Z ↦ (π (x, a)).1 = (π u).1)
    ?_ ?_).trans (hπ.rate x (π u).1)
  · intro e he
    simp only [coe_filter, Set.mem_ofPred_eq, mem_lineHits, mem_univ, true_and] at he ⊢
    rw [← he.2, he.1.2]
  · intro e he e' he' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_lineHits] at he he'
    exact Prod.ext h (Prod.mk.inj (he.2.trans he'.2.symm)).2

/-- Under `PermGood π G` a hit conflicts with at most `4 G` hits. -/
theorem card_filter_lineConf_le {G : ℕ} (hπ : PermGood π G) (x x' : X) (e : Z × Z) :
    #((lineHits π x x').filter (lineConf x x' e)) ≤ 4 * G := by
  have h1 := card_filter_fst_eq_le π hπ x x' (x, e.1)
  have h2 := card_filter_snd_eq_le π hπ x x' (x, e.1)
  have h3 := card_filter_fst_eq_le π hπ x x' (x', e.2)
  have h4 := card_filter_snd_eq_le π hπ x x' (x', e.2)
  set E := lineHits π x x'
  have hsub : E.filter (lineConf x x' e) ⊆
      ((E.filter fun e' ↦ (x, e'.1) = (x, e.1)) ∪ E.filter fun e' ↦ (x', e'.2) = (x, e.1)) ∪
        ((E.filter fun e' ↦ (x, e'.1) = (x', e.2)) ∪ E.filter fun e' ↦ (x', e'.2) = (x', e.2)) := by
    intro e' he'
    simp only [mem_filter, mem_union, lineConf] at he' ⊢
    tauto
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le (E.filter fun e' ↦ (x, e'.1) = (x, e.1))
    (E.filter fun e' ↦ (x', e'.2) = (x, e.1))
  have := card_union_le (E.filter fun e' ↦ (x, e'.1) = (x', e.2))
    (E.filter fun e' ↦ (x', e'.2) = (x', e.2))
  omega

/-- **Separated hits**: under `PermGood π G`, more than `4 G k` hits of the lines `x, x'` contain
`k` hits with `2 k` distinct domain points. -/
theorem exists_lineSep {G k : ℕ} (hπ : PermGood π G) (x x' : X)
    (hk : 4 * G * k < #(lineHits π x x')) :
    ∃ M ⊆ lineHits π x x', #M = k ∧ LineSep x x' M := by
  obtain ⟨M, hME, hMc, hM⟩ := exists_subset_pairwise (lineConf x x') (lineConf_refl x x')
    (fun _ _ ↦ lineConf_symm) (4 * G) k (lineHits π x x')
    (fun e _ ↦ card_filter_lineConf_le π hπ x x' e) hk
  refine ⟨M, hME, hMc, fun e he e' he' ↦ ⟨?_, fun hne ↦ ?_⟩⟩
  · by_cases hee : e = e'
    · subst hee
      exact (mem_lineHits.1 (hME he)).1
    · exact fun h ↦ hM e he e' he' hee (Or.inr (Or.inl h.symm))
  · refine ⟨fun h ↦ hM e he e' he' hne (Or.inl (by rw [h])), fun h ↦ ?_⟩
    exact hM e he e' he' hne (Or.inr (Or.inr (Or.inr (by rw [h]))))

end Quantum.Sponge.Short

end
