module

public import Proof.Qrpm.Multi.Registry
public import Proof.Qrpm.Multi.Skeleton
public import Proof.Qrpm.Multi.FloorLink
public import Proof.Qrpm.Assembly.ShadowAggregate
public import Proof.Qrpm.Parallel.SparseLines

@[expose] public section

/-!
# The joint prepared world of all users (multi-user QRPM)

The world of `n` users: public words `A : Fin n → Word` and tables `Tb : Fin n → Table`, one
permutation `π`, structural round outputs `y : Fin n → Round → X`, one joint key `f` and **one**
background triple `t = (h, k, k')`. `UsableAll π p A Tb y f t` asks:

* every user's scalar `Prepared` and `ApartBoundary` on its own projection `(A i, Tb i, π, y i, f, t)`;
* the joint skeleton `GoodF`: injective static entering rates and separation of the forest of all
  users' rounds and trials, including wrong parents across users;
* the global digest load `DigestLoad1024` of all users' labels at the frozen keys;
* no trial middle rate of any user is the frozen `k'` row of any user's digest label (`DigK'J`);
* sparse lines, whenever `π` is `PermGood π 18` (implied by any user's preparation).

**Failure** (`avg_not_prepared_le`): with injective public words kept as an indicator inside the
average, the joint condition fails for at most `preparedCost n`, the ledger summands at the
count majorants `R = roundBound n`, `N = trialBound n`, `D₀ = labelBound n`:
`n (2^-62 + 2^-140) + (R² + R N) 2^-1088 + E_sep (R + N) + D₀² 2^-1087 + E_occ(D₀)
+ N D₀ 2^-1087 + 2^-1856`, for every number of users. Dropping the other users' indicators gives
exactly the scalar marginals
(`jointAvg_coord`); the joint terms are paid once, never per user. All are unconditional
intersections.

**Consequences.** The trial caps and middle rates of all users are injective (`gCap_injOn`,
`gXi_injOn`), so the sector weight of the global registry is exactly
`|X|⁻¹^N · |Z|⁻¹^N · |Z|⁻¹^N` (`UsableAll.regWeight_eq`); a user index gives `SparseLines`
(`UsableAll.sparseLines`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView leanSphincs.Quantum.Selection Paths FixedTrial SkeletonMixed
  GraphRuntime.Staged.Pruning Spec Private
open leanSphincs.Concrete (OtsKey)
open _root_.Quantum _root_.Quantum.Sponge

/-! ## Trial cells of the separated forest -/

section cells

variable [Params] {n : ℕ} {M : Fin n → Mat} {y : Fin n → Round → X} {π : Equiv.Perm (X × Z)}
  {f : JointKey} {k k' : X → Z}

/-- **The trial caps of all users are distinct** on a separated forest. -/
theorem gCap_injOn
    (hs : Skeleton.Separated (xF M y) prevF π (aF M y π f k) (capF M y π f k k')) :
    Set.InjOn (gCap M y π k k') ↑(gTrials (n := n)) := by
  rintro ⟨i, q⟩ hq ⟨j, q'⟩ hq' e
  have hq1 : q ∈ trials := mem_gTrials.1 hq
  have hq2 : q' ∈ trials := mem_gTrials.1 hq'
  have h := hs.capacity (a₁ := some (i, .inr ⟨q, hq1⟩)) (a₂ := some (j, .inr ⟨q', hq2⟩)) e
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
  rw [h.1, h.2]

/-- The middle rate of a trial is the middle rate of its own forest edge. -/
theorem gXi_eq_cross (iq : Fin n × (OtsKey × ℕ)) (hq : iq.2 ∈ trials) :
    gXi M y π k iq = (Skeleton.cross (xF M y) prevF π (aF M y π f k) (capF M y π f k k')
      ((iq.1, .inr ⟨iq.2, hq⟩), prevF (iq.1, .inr ⟨iq.2, hq⟩))).1 := by
  rw [Skeleton.cross_edge]
  simp only [gXi, trialXi_eq]
  rfl

/-- **The trial middle rates of all users are distinct** on a separated forest. -/
theorem gXi_injOn
    (hs : Skeleton.Separated (xF M y) prevF π (aF M y π f k) (capF M y π f k k')) :
    Set.InjOn (gXi M y π k) ↑(gTrials (n := n)) := by
  rintro ⟨i, q⟩ hq ⟨j, q'⟩ hq' e
  have hq1 : q ∈ trials := mem_gTrials.1 hq
  have hq2 : q' ∈ trials := mem_gTrials.1 hq'
  rw [gXi_eq_cross (f := f) (k' := k') (i, q) hq1, gXi_eq_cross (f := f) (k' := k') (j, q') hq2] at e
  have h := congrArg Prod.fst (hs.middle e)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at h
  rw [h.1, h.2]

end cells

/-! ## The joint prepared world -/

section prepared

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (Tb : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The joint prepared world** of all users at one triple `t = (h, k, k')`. -/
structure UsableAll : Prop where
  user : ∀ i, Prepared π p (A i) (Tb i) (y i) f t
  apart : ∀ i, ApartBoundary p (A i) (Tb i) (y i)
  forest : letI := p.params; GoodF (mats p A Tb) y π f t.2.1 t.2.2
  digest : DigestLoad1024 (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i))
    (keys f).1 (keys f).2 π
  digK' : letI := p.params; ¬DigK'J (fun i ↦ (mats p A Tb i).P) (dataJ (mats p A Tb) y) π t.2.1
    (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1
  sparse : PermGood π 18 → Short.SparseLines π

variable {π p A Tb y f t}

/-- Any user's preparation gives sparse lines. -/
theorem UsableAll.sparseLines (h : UsableAll π p A Tb y f t) (i : Fin n) : Short.SparseLines π :=
  h.sparse (h.user i).perm

/-- **The sector weight of the global registry of a prepared world** is
`|X|⁻¹^N · |Z|⁻¹^N · |Z|⁻¹^N`. -/
theorem UsableAll.regWeight_eq (h : UsableAll π p A Tb y f t) :
    letI := p.params
    regWeight (gReg (mats p A Tb) y π t) =
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n)) *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n)) *
          (Fintype.card Z : ℝ≥0∞)⁻¹ ^ #(gTrials (n := n))) := by
  let _ := p.params
  exact regWeight_gReg_of_inj π t (gRate_injOn h.forest.1) (gXi_injOn h.forest.2)
    (gCap_injOn h.forest.2)

variable (π p A Tb y f)

/-- **Pointwise**: a failed joint preparation is a failed user preparation, a user's surrogate
hit, or one of the four joint events. -/
theorem flag_not_prepared_le (hA : Function.Injective A) (k k' : X → Z) (h : Z → X) :
    flag (¬UsableAll π p A Tb y f (h, k, k')) ≤
      (∑ i, flag (¬Prepared π p (A i) (Tb i) (y i) f (h, k, k')) +
        ∑ i, flag (¬ApartBoundary p (A i) (Tb i) (y i))) +
      (flag (letI := p.params; ¬GoodF (mats p A Tb) y π f k k') +
      (flag (¬DigestLoad1024 (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i))
          (keys f).1 (keys f).2 π) +
      (flag (letI := p.params; DigK'J (fun i ↦ (mats p A Tb i).P) (dataJ (mats p A Tb) y) π k
          (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1) +
      flag (PermGood π 18 ∧ ¬Short.SparseLines π)))) := by
  let _ := p.params
  have _hA := hA
  by_cases h1 : ∀ i, Prepared π p (A i) (Tb i) (y i) f (h, k, k')
  · by_cases h2 : ∀ i, ApartBoundary p (A i) (Tb i) (y i)
    · refine le_add_left ?_
      by_cases h3 : GoodF (mats p A Tb) y π f k k'
      · refine le_add_left ?_
        by_cases h4 : DigestLoad1024 (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i))
            (keys f).1 (keys f).2 π
        · refine le_add_left ?_
          by_cases h5 : DigK'J (fun i ↦ (mats p A Tb i).P) (dataJ (mats p A Tb) y) π k
              (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1
          · rw [flag_true h5]
            exact (Load.flag_le_one _).trans le_self_add
          · refine le_add_left ((flag_mono fun hn ↦ ?_))
            by_contra hs
            exact hn ⟨h1, h2, h3, h4, h5, fun hg ↦ not_not.1 fun hl ↦ hs ⟨hg, hl⟩⟩
        · rw [flag_true h4]
          exact (Load.flag_le_one _).trans le_self_add
      · rw [flag_true h3]
        exact (Load.flag_le_one _).trans le_self_add
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      refine le_add_right (le_add_left ?_)
      refine (Load.flag_le_one _).trans ((flag_true hi).symm.le.trans ?_)
      exact Finset.single_le_sum (f := fun i ↦ flag (¬ApartBoundary p (A i) (Tb i) (y i)))
        (fun _ _ ↦ zero_le) (mem_univ i)
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    refine le_add_right (le_add_right ?_)
    refine (Load.flag_le_one _).trans ((flag_true hi).symm.le.trans ?_)
    exact Finset.single_le_sum
      (f := fun i ↦ flag (¬Prepared π p (A i) (Tb i) (y i) f (h, k, k')))
      (fun _ _ ↦ zero_le) (mem_univ i)

end prepared

/-! ## Averages over the joint world -/

section world

variable (p : Profile) (n : ℕ)

/-- **The uniform average over the joint world** `(A, Tb, π, y, f, k, k', h)`. -/
noncomputable def jointAvg
    (F : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) → (Fin n → @Round p.params → X) →
      JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞) : ℝ≥0∞ :=
  avg fun A : Fin n → Word ↦ avg fun Tb : Fin n → Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
    avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
      avg fun k' : X → Z ↦ avg fun h : Z → X ↦ F A Tb π y f k k' h

variable {p n}

theorem jointAvg_mono {F G : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) →
      (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞}
    (h : ∀ A Tb π y f k k' g, F A Tb π y f k k' g ≤ G A Tb π y f k k' g) :
    jointAvg p n F ≤ jointAvg p n G :=
  avg_mono fun A ↦ avg_mono fun Tb ↦ avg_mono fun π ↦ avg_mono fun y ↦ avg_mono fun f ↦
    avg_mono fun k ↦ avg_mono fun k' ↦ avg_mono fun g ↦ h A Tb π y f k k' g

theorem jointAvg_add (F G : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) →
      (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞) :
    jointAvg p n (fun A Tb π y f k k' g ↦ F A Tb π y f k k' g + G A Tb π y f k k' g) =
      jointAvg p n F + jointAvg p n G := by
  simp only [jointAvg, avg_add]

theorem jointAvg_sum {ι : Type} (s : Finset ι) (F : ι → (Fin n → Word) → (Fin n → Table) →
      Equiv.Perm (X × Z) → (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) →
        (Z → X) → ℝ≥0∞) :
    jointAvg p n (fun A Tb π y f k k' g ↦ ∑ i ∈ s, F i A Tb π y f k k' g) =
      ∑ i ∈ s, jointAvg p n (F i) := by
  simp only [jointAvg, avg_finset_sum]

theorem jointAvg_add_le {F G : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) →
      (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞} :
    jointAvg p n (fun A Tb π y f k k' g ↦ F A Tb π y f k k' g + G A Tb π y f k k' g) ≤
      jointAvg p n F + jointAvg p n G :=
  (jointAvg_add F G).le

theorem jointAvg_sum_le {ι : Type} {s : Finset ι} {F : ι → (Fin n → Word) → (Fin n → Table) →
      Equiv.Perm (X × Z) → (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) →
        (Z → X) → ℝ≥0∞} :
    jointAvg p n (fun A Tb π y f k k' g ↦ ∑ i ∈ s, F i A Tb π y f k k' g) =
      ∑ i ∈ s, jointAvg p n (F i) :=
  jointAvg_sum s F

/-- A bound on every fixed material bounds the joint average. -/
theorem jointAvg_le {F : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) →
      (Fin n → @Round p.params → X) → JointKey → (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ A Tb, (avg fun π : Equiv.Perm (X × Z) ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
        avg fun k' : X → Z ↦ avg fun g : Z → X ↦ F A Tb π y f k k' g) ≤ c) :
    jointAvg p n F ≤ c :=
  avg_le fun A ↦ avg_le fun Tb ↦ h A Tb

theorem avg_coord2 {J S T : Type} [Fintype J] [DecidableEq J] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (i : J) (F : S → T → ℝ≥0∞) :
    avg (fun A : J → S ↦ avg fun B : J → T ↦ F (A i) (B i)) = avg fun w : S × T ↦ F w.1 w.2 := by
  rw [avg_prod]
  refine (avg_congr fun A : J → S ↦ avg_coord i fun t ↦ F (A i) t).trans ?_
  exact avg_coord i fun s ↦ avg fun t ↦ F s t

/-- **One user's projection**: averaging a function of user `i`'s coordinates over the joint
world is the scalar average. -/
theorem jointAvg_coord (i : Fin n)
    (G : Word → Table → Equiv.Perm (X × Z) → (@Round p.params → X) → JointKey → (X → Z) →
      (X → Z) → (Z → X) → ℝ≥0∞) :
    jointAvg p n (fun A Tb π y f k k' g ↦ G (A i) (Tb i) π (y i) f k k' g) =
      avg fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun y : @Round p.params → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
          avg fun k' : X → Z ↦ avg fun g : Z → X ↦ G w.1 w.2 π y f k k' g := by
  let K : Word → Table → ℝ≥0∞ := fun P T ↦ avg fun π : Equiv.Perm (X × Z) ↦
    avg fun y : @Round p.params → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
      avg fun k' : X → Z ↦ avg fun g : Z → X ↦ G P T π y f k k' g
  have hy (P : Word) (T : Table) : (avg fun π : Equiv.Perm (X × Z) ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦ avg fun k : X → Z ↦
        avg fun k' : X → Z ↦ avg fun g : Z → X ↦ G P T π (y i) f k k' g) = K P T :=
    avg_congr fun π ↦ avg_coord i fun y₀ : @Round p.params → X ↦ avg fun f : JointKey ↦
      avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun g : Z → X ↦ G P T π y₀ f k k' g
  calc _ = avg (fun A : Fin n → Word ↦ avg fun Tb : Fin n → Table ↦ K (A i) (Tb i)) :=
        avg_congr fun A ↦ avg_congr fun Tb ↦ hy (A i) (Tb i)
    _ = avg (fun w : Word × Table ↦ K w.1 w.2) := avg_coord2 i K

end world

/-! ## The failure of the joint preparation -/

section failure

variable (p : Profile) {n : ℕ}

/-- **The cost of the joint preparation** at the ledger's count majorants: the users' marginals,
the joint skeleton, the global digest load, the digest `k'` rows and sparse lines. -/
noncomputable def preparedCost (n : ℕ) : ℝ≥0∞ :=
  n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) +
    ((((roundBound n : ℕ) : ℝ≥0∞) ^ 2 + (roundBound n : ℕ) * (trialBound n : ℕ)) *
      ((2 : ℝ≥0∞) ^ 1088)⁻¹ + sepCeiling (roundBound n + trialBound n)) +
    (((labelBound n : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + occCost (labelBound n)) +
    ((trialBound n : ℕ) : ℝ≥0∞) * (labelBound n : ℕ) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
    ((2 : ℝ≥0∞) ^ 1856)⁻¹

/-- **The joint preparation fails** for at most `preparedCost n` of the joint world, with the
injectivity of the public words as an indicator inside the average. -/
theorem avg_not_prepared_le :
    jointAvg p n (fun A Tb π y f k k' h ↦
      flag (Function.Injective A ∧ ¬UsableAll π p A Tb y f (h, k, k'))) ≤ preparedCost n := by
  let _ := p.params
  -- the pointwise split, with the indicator of injective words
  have hpt (A : Fin n → Word) (Tb : Fin n → Table) (π : Equiv.Perm (X × Z))
      (y : Fin n → Round → X) (f : JointKey) (k k' : X → Z) (h : Z → X) :
      flag (Function.Injective A ∧ ¬UsableAll π p A Tb y f (h, k, k')) ≤
        (∑ i, flag (¬Prepared π p (A i) (Tb i) (y i) f (h, k, k')) +
          ∑ i, flag (¬ApartBoundary p (A i) (Tb i) (y i))) +
        (flag (Function.Injective A ∧ ¬GoodF (mats p A Tb) y π f k k') +
        (flag (Function.Injective A ∧ ¬DigestLoad1024 (fun i ↦ (A i).toList)
            (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1 (keys f).2 π) +
        (flag (DigK'J (fun i ↦ (mats p A Tb i).P) (dataJ (mats p A Tb) y) π k
            (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1) +
        flag (PermGood π 18 ∧ ¬Short.SparseLines π)))) := by
    by_cases hA : Function.Injective A
    · refine (flag_mono fun hn ↦ hn.2).trans ((flag_not_prepared_le π p A Tb y f hA k k' h).trans ?_)
      simp only [hA, true_and, le_refl]
    · rw [flag_false fun hn ↦ hA hn.1]
      exact zero_le
  refine (jointAvg_mono hpt).trans ?_
  -- the users' marginals
  have hU (i : Fin n) : jointAvg p n (fun A Tb π y f k k' h ↦
      flag (¬Prepared π p (A i) (Tb i) (y i) f (h, k, k'))) ≤ ((2 : ℝ≥0∞) ^ 62)⁻¹ := by
    rw [jointAvg_coord i fun P T π y f k k' h ↦ flag (¬Prepared π p P T y f (h, k, k'))]
    exact prepared_bad p
  have hB (i : Fin n) : jointAvg p n (fun A Tb π y f k k' h ↦
      flag (¬ApartBoundary p (A i) (Tb i) (y i))) ≤ ((2 : ℝ≥0∞) ^ 140)⁻¹ := by
    rw [jointAvg_coord i fun P T π y f k k' h ↦ flag (¬ApartBoundary p P T y)]
    simp only [avg_const]
    exact avg_le fun w ↦ apartBoundary_failure p w.1 w.2
  -- the joint skeleton
  have hG : jointAvg p n (fun A Tb π y f k k' h ↦
      flag (Function.Injective A ∧ ¬GoodF (mats p A Tb) y π f k k')) ≤
      (((roundBound n : ℕ) : ℝ≥0∞) ^ 2 + (roundBound n : ℕ) * (trialBound n : ℕ)) *
        ((2 : ℝ≥0∞) ^ 1088)⁻¹ + sepCeiling (roundBound n + trialBound n) := by
    refine jointAvg_le fun A Tb ↦ ?_
    simp only [avg_const]
    by_cases hA : Function.Injective A
    · simp only [hA, true_and]
      rw [avg_comm]
      exact (avg_not_goodF_le (mats p A Tb) (mats_P_inj p Tb hA)).trans (goodF_cost_le p n)
    · simp only [flag_false fun hn : Function.Injective A ∧ _ ↦ hA hn.1, avg_const]
      exact zero_le
  -- the global digest load
  have hD : jointAvg p n (fun A Tb π y f k k' h ↦
      flag (Function.Injective A ∧ ¬DigestLoad1024 (fun i ↦ (A i).toList)
        (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1 (keys f).2 π)) ≤
      ((labelBound n : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + occCost (labelBound n) := by
    refine jointAvg_le fun A Tb ↦ ?_
    simp only [avg_const]
    by_cases hA : Function.Injective A
    · simp only [hA, true_and]
      rw [avg_comm]
      refine avg_le fun y ↦ ?_
      exact (avg_not_digestLoad1024_users_le p hA y).trans (digestCost_le_ceiling n)
    · simp only [flag_false fun hn : Function.Injective A ∧ _ ↦ hA hn.1, avg_const]
      exact zero_le
  -- the digest `k'` rows against all trials
  have hK : jointAvg p n (fun A Tb π y f k k' h ↦
      flag (DigK'J (fun i ↦ (mats p A Tb i).P) (dataJ (mats p A Tb) y) π k
        (fun i ↦ (A i).toList) (fun i ↦ GraphLabels.rootBytes p (y i)) (keys f).1)) ≤
      ((trialBound n : ℕ) : ℝ≥0∞) * (labelBound n : ℕ) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
    rw [← digK'_eq]
    refine jointAvg_le fun A Tb ↦ ?_
    simp only [avg_const]
    rw [avg_comm]
    refine avg_le fun y ↦ ?_
    rw [avg_comm]
    refine avg_le fun f ↦ ?_
    rw [avg_comm]
    refine avg_le fun k ↦ ?_
    exact avg_digK'J_profile_le p _ _ k (fun _ ↦ Vector.length_toList)
      (fun i ↦ (bytesLE_length _ _).trans hashBytes_eq) (keys f).1
  -- sparse lines
  have hS : jointAvg p n (fun A Tb π y f k k' h ↦ flag (PermGood π 18 ∧ ¬Short.SparseLines π)) ≤
      ((2 : ℝ≥0∞) ^ 1856)⁻¹ := by
    refine jointAvg_le fun A Tb ↦ ?_
    simp only [avg_const]
    exact Short.avg_permGood_not_sparseLines
  have hsum : (∑ i : Fin n, jointAvg p n (fun A Tb π y f k k' h ↦
        flag (¬Prepared π p (A i) (Tb i) (y i) f (h, k, k')))) +
      ∑ i : Fin n, jointAvg p n (fun A Tb π y f k k' h ↦
        flag (¬ApartBoundary p (A i) (Tb i) (y i))) ≤
      n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) := by
    refine (add_le_add (Finset.sum_le_sum fun i _ ↦ hU i) (Finset.sum_le_sum fun i _ ↦ hB i)).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine (jointAvg_add_le.trans (add_le_add (jointAvg_add_le.trans (add_le_add
    jointAvg_sum_le.le jointAvg_sum_le.le)) (jointAvg_add_le.trans (add_le_add le_rfl
    (jointAvg_add_le.trans (add_le_add le_rfl jointAvg_add_le))))) ).trans ?_
  refine (add_le_add hsum (add_le_add hG (add_le_add hD (add_le_add hK hS)))).trans (le_of_eq ?_)
  unfold preparedCost
  ring

end failure

end leanSphincs.QuantumGame.Multi.Qrpm
