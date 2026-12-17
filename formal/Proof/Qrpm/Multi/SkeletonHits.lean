module

public import Proof.Qrpm.Multi.Skeleton
public import Proof.Qrpm.Multi.Freeze
public import Proof.Qrpm.Assembly.FixedTrialDigest

@[expose] public section

/-!
# Consequences of the joint skeleton event (multi-user QRPM)

On `GoodF M y π f T T'` (injective static entering rates and `Separated` on all rows of all users,
parents ranging over all rows):

* the frozen overlaps are excluded **globally**: no trial rate of any user is a structural `k` row
  of any user (`not_kHitJ_of_goodF`), no trial `ξ` is a structural `k'` row (`not_k'HitJ_of_goodF`),
  no trial cap is a structural cap (`not_hHitJ_of_goodF`);
* per user the scalar trial conditions hold on the shared background `(T, T')`: `KHit`, `K'Hit`,
  `HHit` fail and `XiInj`, `CapInj` hold (`trial_conditions_of_goodF`);
* per user the scalar skeleton is separated (`separated_user`), so the scalar skeleton lemmas
  apply on each projection.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView leanSphincs.Quantum.Selection Paths FixedTrial SkeletonMixed Finset
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.Concrete (OtsKey)

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat) (y : Fin n → Round → X) (π : Equiv.Perm (X × Z))
  (f : JointKey) (T T' : X → Z)

/-- The round state after `π` is `π` at the entering rate and the `k` table's capacity. -/
theorem midAt_eq (M₀ : Mat) (y₀ : Round → X) (r : Round) :
    midAt M₀ π y₀ f r = π (xp M₀ y₀ r, (ktable M₀ π (keys f).2 y₀).tab (keys f).1 r) := by
  simp only [midAt, mid]
  rw [entr_fst, entr_snd M₀ π (keys f).2 y₀ (keys f).1 r.1.1 r.1.2.val r.2]
  rfl

/-- The middle state of a row at its actual parent. -/
theorem cross_prevF (u : Fin n × Idx) :
    Skeleton.cross (xF M y) prevF π (aF M y π f T) (capF M y π f T T') (u, prevF u) =
      π (xF M y u, aF M y π f T u) :=
  Skeleton.cross_edge _ _ _ _ _ u

theorem cross_struct (j : Fin n) (r : Round) :
    Skeleton.cross (xF M y) prevF π (aF M y π f T) (capF M y π f T T') ((j, .inl r), prevF (j, .inl r)) =
      midJ M π y f (j, r) := by
  rw [cross_prevF, midJ, midAt_eq]
  rfl

theorem cross_trial (i : Fin n) (q : ↥(trials : Finset (OtsKey × ℕ))) :
    (Skeleton.cross (xF M y) prevF π (aF M y π f T) (capF M y π f T T')
      ((i, .inr q), prevF (i, .inr q))).1 = trialXi (M i).P (dataJ M y i) π T q.val.1 q.val.2 := by
  rw [cross_prevF, trialXi_eq]
  rfl

theorem capF_struct (j : Fin n) (r : Round) : capF M y π f T T' (j, .inl r) = capJ M π y f (j, r) :=
  rfl

theorem capF_trial (i : Fin n) (q : ↥(trials : Finset (OtsKey × ℕ))) :
    capF M y π f T T' (i, .inr q) = trialCap (M i).P (dataJ M y i) π T T' q.val.1 q.val.2 := rfl

/-- A trial `ξ` of some user is a structural `k'` row of some user. -/
def K'HitJ : Prop :=
  ∃ i, ∃ q ∈ trials, ∃ u : Fin n × Round,
    trialXi (M i).P (dataJ M y i) π T q.1 q.2 = (midJ M π y f u).1

/-- A trial cap of some user is a structural cap of some user. -/
def HHitJ : Prop :=
  ∃ i, ∃ q ∈ trials, ∃ u : Fin n × Round,
    trialCap (M i).P (dataJ M y i) π T T' q.1 q.2 = capJ M π y f u

variable {M y π f T T'}

theorem not_kHitJ_of_goodF (hg : GoodF M y π f T T') : ¬KHitJ M y := by
  rintro ⟨⟨i, q⟩, hq, ⟨j, r⟩, h⟩
  have e := hg.1 (show xF M y (j, .inl r) = xF M y (i, .inr ⟨q, (mem_product.1 hq).2⟩) from h)
  simp at e

theorem not_k'HitJ_of_goodF (hg : GoodF M y π f T T') : ¬K'HitJ M y π f T := by
  rintro ⟨i, q, hq, ⟨j, r⟩, h⟩
  have e := hg.2.middle (((cross_trial M y π f T T' i ⟨q, hq⟩).trans h).trans
    (congrArg Prod.fst (cross_struct M y π f T T' j r)).symm)
  simp at e

theorem not_hHitJ_of_goodF (hg : GoodF M y π f T T') : ¬HHitJ M y π f T T' := by
  rintro ⟨i, q, hq, ⟨j, r⟩, h⟩
  have e := hg.2.capacity (show Skeleton.capOf (capF M y π f T T') (some (i, .inr ⟨q, hq⟩)) =
    Skeleton.capOf (capF M y π f T T') (some (j, .inl r)) from h)
  simp at e

/-- **The scalar trial conditions of every user** on the shared background `(T, T')`. -/
theorem trial_conditions_of_goodF (hg : GoodF M y π f T T') (i : Fin n) :
    ¬KHit (M i) (y i) (M i).P (dataJ M y i) ∧
    ¬K'Hit (M i) π (y i) f (M i).P (dataJ M y i) T ∧
    ¬HHit (M i) π (y i) f (M i).P (dataJ M y i) T T' ∧
    XiInj (M i).P (dataJ M y i) π T ∧ CapInj (M i).P (dataJ M y i) π T T' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q, hq, r, h⟩
    exact not_kHitJ_of_goodF hg ⟨(i, q), mem_product.2 ⟨mem_univ _, hq⟩, (i, r), h⟩
  · rintro ⟨q, hq, r, h⟩
    exact not_k'HitJ_of_goodF hg ⟨i, q, hq, (i, r), h⟩
  · rintro ⟨q, hq, r, h⟩
    exact not_hHitJ_of_goodF hg ⟨i, q, hq, (i, r), h⟩
  · intro q hq q' hq' h
    have e := hg.2.middle (((cross_trial M y π f T T' i ⟨q, hq⟩).trans h).trans
      (cross_trial M y π f T T' i ⟨q', hq'⟩).symm)
    simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at e
    exact e.1.2
  · intro key hk key' hk' c hc c' hc' h
    have e := hg.2.capacity (show Skeleton.capOf (capF M y π f T T')
      (some (i, .inr ⟨(key, c), mem_trials.2 ⟨hk, hc⟩⟩)) =
      Skeleton.capOf (capF M y π f T T') (some (i, .inr ⟨(key', c'), mem_trials.2 ⟨hk', hc'⟩⟩))
      from h)
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq, true_and] at e
    exact e

/-- **Each user's projection of the joint skeleton is separated.** -/
theorem separated_user (hs : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T'))
    (i : Fin n) :
    Skeleton.Separated (xIn (M i) (y i)) prevIn π (aIn (M i) (y i) π f T)
      (capIn (M i) (y i) π f T T') := by
  have hc (o : Option Idx) : Skeleton.capOf (capIn (M i) (y i) π f T T') o =
      Skeleton.capOf (capF M y π f T T') (o.map (Prod.mk i)) := by
    cases o <;> rfl
  refine ⟨fun o o' h ↦ ?_, fun e e' h ↦ ?_⟩
  · rw [hc, hc] at h
    exact Option.map_injective (fun _ _ h ↦ (Prod.mk.inj h).2) (hs.capacity h)
  · have he (e : Idx × Option Idx) : Skeleton.cross (xIn (M i) (y i)) prevIn π
        (aIn (M i) (y i) π f T) (capIn (M i) (y i) π f T T') e =
        Skeleton.cross (xF M y) prevF π (aF M y π f T) (capF M y π f T T')
          ((i, e.1), e.2.map (Prod.mk i)) := by
      simp only [Skeleton.cross, hc]
      rfl
    have := hs.middle (show _ = _ from (congrArg Prod.fst (he e)).symm.trans
      (h.trans (congrArg Prod.fst (he e'))))
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1.2 (Option.map_injective (fun _ _ h ↦ (Prod.mk.inj h).2) this.2)

end scheme

end leanSphincs.QuantumGame.Multi.Qrpm
