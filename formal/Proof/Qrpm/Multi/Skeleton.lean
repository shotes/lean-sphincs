module

public import Proof.Qrpm.Multi.Forest

@[expose] public section

/-!
# Separation of the joint static skeleton (multi-user QRPM)

The static rows of all users form **one** skeleton over `Fin n × Idx` (`Idx = Round ⊕ trials`):
user `i`'s rounds and trials, entering `π` at `xF M y`, with the within-user parents `prevF`
(`none` for first blocks and trials), the honest input capacities `aF` and output capacities
`capF`. The parents range over **all** rows, also other users' (wrong parents).

* `capF_eq`: the output capacities are `Skeleton.outputCap` with the tagged second mask
  `Sum.elim k₀' T'`: the tag distinguishes structural from trial rows, not users.
* `avg_not_separatedJ_le_cost`: for fixed `y` with injective structural rates and `¬KHitJ`, the
  skeleton fails `Separated` for at most
  `I² ρ + (I + 1)² / |Z| + (I (I + 1))² ρ` of `(π, f, T, T')`, `ρ = |Z| / (|X × Z| - 1)`:
  the joint `k` table `ktableJ` makes the structural capacities uniform, independent of `π`.
* `avg_not_goodF_le`: over uniform `y` as well, `GoodF` (injective static rates and `Separated`)
  fails for at most `(R² + R N) / |X|` plus that; `avg_not_goodF_profile`: `≤ 2^-300` for
  `n ≤ 2^40` injective public words.
* `tailF`, `goodF`: on `Separated` every static tail of a database of skeleton rows (`Rows`) is the
  honest path `pathF` of its actual parent chain (an honest structural prefix of one user, or a
  trial singleton), and the database is `Good`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView Paths FixedTrial SkeletonMixed Finset
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat)

/-- The parent of a static row: the previous round of the same user, `none` for first blocks
and trials. -/
def prevF (u : Fin n × Idx) : Option (Fin n × Idx) := (prevIn u.2).map (Prod.mk u.1)

/-- The tag of the second mask: structural rows read `k₀'`, trials `T'`, for every user. -/
def tagF (u : Fin n × Idx) : X → X ⊕ X := tagIn u.2

theorem tagF_eq {u v : Fin n × Idx} {a b : X} (h : tagF u a = tagF v b) : a = b := tagIn_eq h

variable (y : Fin n → Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z)

/-- The honest input capacities: each user's scalar `aIn`. -/
noncomputable def aF (u : Fin n × Idx) : Z := aIn (M u.1) (y u.1) π f T u.2

/-- The output capacities: each user's scalar `capIn`. -/
def capF (u : Fin n × Idx) : Z := capIn (M u.1) (y u.1) π f T T' u.2

theorem capF_eq :
    capF M y π f T T' = Skeleton.outputCap (xF M y) (aF M y π f T) π tagF (Sum.elim (keys f).2 T') :=
  funext fun u ↦ congrFun (capIn_eq (M u.1) (y u.1) π f T T') u.2

/-- The structural capacities from a joint table `c`, the trial ones from `T`. -/
def aOf (c : Fin n × Round → Z) (T : X → Z) (u : Fin n × Idx) : Z :=
  Sum.elim (fun r ↦ c (u.1, r)) (fun q ↦ T (xF M y (u.1, .inr q))) u.2

theorem aF_eq : aF M y π f T = aOf M y ((ktableJ M π (keys f).2 y).tab (keys f).1) T := by
  funext u
  obtain ⟨i, r | q⟩ := u
  · simp only [aF, aIn, aOf, Sum.elim_inl, ktableJ_tab]
  · rfl

/-! ## The honest paths -/

/-- The honest blocks of a static row and its ancestors. -/
def pathF : Option (Fin n × Idx) → List X
  | none => []
  | some (i, .inl r) => (List.range (r.1.2.val + 1)).map (xpAt (M i) (y i) r.1.1)
  | some (i, .inr q) => [xF M y (i, .inr q)]

theorem pathF_some (u : Fin n × Idx) :
    pathF M y (some u) = pathF M y (prevF u) ++ [xF M y u] := by
  obtain ⟨i, r | q⟩ := u
  · by_cases h : r.1.2.val = 0
    · have hp : prevF (i, (.inl r : Idx)) = none := by simp [prevF, prevIn, h]
      rw [hp]
      simp only [pathF, h, zero_add, List.range_one, List.map_cons, List.map_nil, List.nil_append]
      simp only [xF, xIn, Sum.elim_inl, xp, h]
    · have hp : prevF (i, (.inl r : Idx)) = some (i, .inl (prevR r h)) := by
        simp [prevF, prevIn, h]
      rw [hp]
      have e : r.1.2.val - 1 + 1 = r.1.2.val := by omega
      simp only [pathF, prevR, e, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rfl
  · rfl

variable {M y π}

/-- **Every static tail is an honest path**: the actual parent chain of one row. -/
theorem tailF {a c : Fin n × Idx → Z} {D : Dbs X Z} (hg : Skeleton.Separated (xF M y) prevF π a c)
    (hr : Skeleton.Rows (xF M y) prevF π a c D) {t : List X} {z : Z} (ht : IsTail π D t z) :
    ∃ o, z = Skeleton.capOf c o ∧ t = pathF M y o :=
  Skeleton.tail rfl (pathF_some M y) hg hr ht

/-- **The static rows of all users form a good database.** -/
theorem goodF {a c : Fin n × Idx → Z} {D : Dbs X Z} (hg : Skeleton.Separated (xF M y) prevF π a c)
    (hr : Skeleton.Rows (xF M y) prevF π a c D) : _root_.Quantum.Sponge.Good π D :=
  Skeleton.good rfl (pathF_some M y) hg hr

variable (M y π)

/-- **The joint skeleton event**: injective static entering rates and separation. -/
def GoodF : Prop :=
  Function.Injective (xF M y) ∧
    Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T')

end scheme

/-! ## The averaged bounds -/

section bounds

variable [Params] {n : ℕ} (M : Fin n → Mat)

/-- The cost of the separation for `I` static rows. -/
noncomputable def sepCost (I : Type) [Fintype I] : ℝ≥0∞ :=
  (Fintype.card I : ℝ≥0∞)^2 * Skeleton.rateCost X Z +
    ((Fintype.card (Option I) : ℝ≥0∞)^2 * (Fintype.card Z : ℝ≥0∞)⁻¹ +
    (Fintype.card (I × Option I) : ℝ≥0∞)^2 * Skeleton.rateCost X Z)

/-- **The joint skeleton bound** before the numbers, at fixed coordinates. -/
theorem avg_not_separatedJ_le_cost (hP : Function.Injective fun i ↦ (M i).P)
    (y : Fin n → Round → X) (hA : Function.Injective (xpJ M y)) (hK : ¬KHitJ M y) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ avg fun T : X → Z ↦
      avg fun T' : X → Z ↦
        flag (¬Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T'))) ≤
      sepCost (Fin n × Idx) := by
  classical
  let A := aOf M y
  let Fa : Equiv.Perm (X × Z) → (Fin n × Idx → Z) → (X ⊕ X → Z) → ℝ≥0∞ := fun π a g ↦
    flag (¬Skeleton.Separated (xF M y) prevF π a (Skeleton.outputCap (xF M y) a π tagF g))
  let G : Equiv.Perm (X × Z) → (X → Z) → (Fin n × Round → Z) → ℝ≥0∞ := fun π k' c ↦
    avg fun T : X → Z ↦ avg fun T' : X → Z ↦ Fa π (A c T) (Sum.elim k' T')
  have hmask (π : Equiv.Perm (X × Z)) (k' : X → Z) :
      avg (fun k : X → Z ↦ G π k' ((ktableJ M π k' y).tab k)) = avg (G π k') := by
    have e := (ktableJ M π k' y).avg_mask fun c _ ↦ G π k' c
    simp only [flag_true (ktableJ_inj M π k' y hA _), one_mul, avg_const] at e
    exact e.symm
  have hkeys (h : (X ⊕ X → Z) → ℝ≥0∞) :
      avg (fun k' : X → Z ↦ avg fun T' : X → Z ↦ h (Sum.elim k' T')) = avg h := by
    refine (avg_keys fun k' T' ↦ h (Sum.elim k' T')).symm.trans (avg_congr fun g ↦ ?_)
    exact congrArg h (Sum.elim_comp_inl_inr g)
  calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
          G π (keys f).2 ((ktableJ M π (keys f).2 y).tab (keys f).1)) :=
        avg_congr fun π ↦ avg_congr fun f ↦ avg_congr fun T ↦ avg_congr fun T' ↦ by
          rw [capF_eq, aF_eq]
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg (G π k')) :=
        avg_congr fun π ↦ ((avg_keys fun k k' ↦ G π k' ((ktableJ M π k' y).tab k)).trans
          (avg_comm _)).trans (avg_congr fun k' ↦ hmask π k')
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun g : X ⊕ X → Z ↦
          avg fun p : (Fin n × Round → Z) × (X → Z) ↦ Fa π (A p.1 p.2) g) := by
        refine avg_congr fun π ↦ ?_
        refine Eq.trans ?_ (hkeys fun g ↦ avg fun p : (Fin n × Round → Z) × (X → Z) ↦
          Fa π (A p.1 p.2) g)
        refine avg_congr fun k' ↦ ?_
        calc avg (G π k') = avg (fun c : Fin n × Round → Z ↦ avg fun T' : X → Z ↦
              avg fun T : X → Z ↦ Fa π (A c T) (Sum.elim k' T')) := avg_congr fun c ↦ avg_comm _
          _ = avg (fun T' : X → Z ↦ avg fun c : Fin n × Round → Z ↦ avg fun T : X → Z ↦
              Fa π (A c T) (Sum.elim k' T')) := avg_comm _
          _ = _ := avg_congr fun T' ↦
              (avg_prod fun p : (Fin n × Round → Z) × (X → Z) ↦
                Fa π (A p.1 p.2) (Sum.elim k' T')).symm
    _ = avg (fun p : (Fin n × Round → Z) × (X → Z) ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun g : X ⊕ X → Z ↦ Fa π (A p.1 p.2) g) :=
        (avg_congr fun π ↦ avg_comm _).trans (avg_comm _)
    _ ≤ _ := avg_le fun p ↦ Skeleton.avg_sep_mask (xF M y) prevF (A p.1 p.2)
        (xF_inj M hP hA hK) Load.two_le_card_state tagF fun _ _ _ _ ↦ tagF_eq

/-- **The joint skeleton event fails** for at most `(R² + R N) / |X|` plus the separation cost,
over uniform `(y, π, f, T, T')`. -/
theorem avg_not_goodF_le (hP : Function.Injective fun i ↦ (M i).P) :
    avg (fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
      avg fun T : X → Z ↦ avg fun T' : X → Z ↦ flag (¬GoodF M y π f T T')) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
      (n * #trials : ℕ) * (Fintype.card (Fin n × Round) * (Fintype.card X : ℝ≥0∞)⁻¹) +
      sepCost (Fin n × Idx) := by
  have hy : ∀ y : Fin n → Round → X, (avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
      avg fun T : X → Z ↦ avg fun T' : X → Z ↦ flag (¬GoodF M y π f T T')) ≤
      flag (¬Function.Injective (xpJ M y)) + flag (KHitJ M y) + sepCost (Fin n × Idx) := by
    intro y
    by_cases hA : Function.Injective (xpJ M y)
    · by_cases hK : KHitJ M y
      · rw [flag_true hK]
        exact (avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦
          Load.flag_le_one _).trans (le_add_self.trans le_self_add)
      · refine le_trans ?_ ((avg_not_separatedJ_le_cost M hP y hA hK).trans le_add_self)
        exact avg_mono fun π ↦ avg_mono fun f ↦ avg_mono fun T ↦ avg_mono fun T' ↦
          flag_mono fun h hs ↦ h ⟨xF_inj M hP hA hK, hs⟩
    · rw [flag_true hA]
      exact (avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦
        Load.flag_le_one _).trans (le_self_add.trans le_self_add)
  refine (avg_mono hy).trans ?_
  rw [avg_add, avg_add, avg_const]
  exact add_le_add (add_le_add (avg_xpJ_not_injective M hP) (avg_kHitJ_le M)) le_rfl

end bounds

/-! ## Per profile -/

open Spec Private in
/-- **The joint mixed skeleton per profile**: for `n ≤ 2^40` users with injective public words,
`GoodF` fails for at most `2^-300` of `(y, π, f, T, T')`: `I + 1 ≤ 2^105` static rows. -/
theorem avg_not_goodF_profile (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) {A : Fin n → Word}
    (Tb : Fin n → Table) (hA : Function.Injective A) :
    letI := p.params
    avg (fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
      avg fun T : X → Z ↦ avg fun T' : X → Z ↦ flag (¬GoodF (mats p A Tb) y π f T T')) ≤
      ((2 : ℝ≥0∞) ^ 300)⁻¹ := by
  let _ := p.params
  refine (avg_not_goodF_le (mats p A Tb) (mats_P_inj p Tb hA)).trans ?_
  have hR := card_rows_le_pow p hn
  have hN : n * #trials ≤ 2 ^ 90 :=
    (Nat.mul_le_mul hn (card_trials_le p)).trans_eq (by norm_num)
  have hI := card_forest_le_pow p hn
  have hO : Fintype.card (Option (Fin n × Idx)) ≤ 2 ^ 105 := by
    rw [Fintype.card_option]
    have := (card_forest_le p n).trans (Nat.mul_le_mul_right (2 ^ 64 + 2 ^ 50) hn)
    have e : 2 ^ 40 * (2 ^ 64 + 2 ^ 50) + 1 ≤ 2 ^ 105 := by norm_num
    omega
  have hPr : Fintype.card ((Fin n × Idx) × Option (Fin n × Idx)) ≤ 2 ^ 210 := by
    rw [Fintype.card_prod, show 210 = 105 + 105 from rfl, pow_add]
    exact Nat.mul_le_mul hI hO
  have sq {a m : ℕ} (h : a ≤ 2 ^ m) : a ^ 2 ≤ 2 ^ (m * 2) :=
    (Nat.pow_le_pow_left h 2).trans_eq (pow_mul 2 m 2).symm
  have term {a m N k : ℕ} {ε : ℝ≥0∞} (ha : a ≤ 2 ^ m) (hm : m + k ≤ N)
      (hε : ε ≤ ((2 : ℝ≥0∞) ^ N)⁻¹) : (a : ℝ≥0∞) * ε ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ :=
    (mul_le_mul' le_rfl hε).trans (natCast_mul_inv_le ha hm)
  have hX : (Fintype.card X : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 1088)⁻¹ := by
    rw [Load.card_rate, Nat.cast_pow, Nat.cast_ofNat]
  have hZ : (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have t1 : (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 303)⁻¹ := by
    rw [← Nat.cast_pow]; exact term (sq hR) (by norm_num) hX
  have t2 : ((n * #trials : ℕ) : ℝ≥0∞) * (Fintype.card (Fin n × Round) *
      (Fintype.card X : ℝ≥0∞)⁻¹) ≤ ((2 : ℝ≥0∞) ^ 303)⁻¹ := by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact term (m := 194) ((Nat.mul_le_mul hN hR).trans_eq (by norm_num)) (by norm_num) hX
  have t3 : (Fintype.card (Fin n × Idx) : ℝ≥0∞) ^ 2 * Skeleton.rateCost X Z ≤
      ((2 : ℝ≥0∞) ^ 303)⁻¹ := by
    rw [← Nat.cast_pow]; exact term (sq hI) (by norm_num) rateCost_le
  have t4 : (Fintype.card (Option (Fin n × Idx)) : ℝ≥0∞) ^ 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
    rw [← Nat.cast_pow]; exact term (sq hO) (by norm_num) hZ
  have t5 : (Fintype.card ((Fin n × Idx) × Option (Fin n × Idx)) : ℝ≥0∞) ^ 2 *
      Skeleton.rateCost X Z ≤ ((2 : ℝ≥0∞) ^ 303)⁻¹ := by
    rw [← Nat.cast_pow]; exact term (sq hPr) (by norm_num) rateCost_le
  unfold sepCost
  refine (add_le_add (add_le_add t1 t2) (add_le_add t3 (add_le_add t4 t5))).trans ?_
  have e1 : ((2 : ℝ≥0∞) ^ 302)⁻¹ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ 303)⁻¹ := (Load.two_pow_mul_inv 1 302).symm
  calc _ = 6 * ((2 : ℝ≥0∞) ^ 303)⁻¹ := by rw [e1]; ring
    _ ≤ 2 ^ 3 * ((2 : ℝ≥0∞) ^ 303)⁻¹ := by gcongr; norm_num
    _ = ((2 : ℝ≥0∞) ^ 300)⁻¹ := Load.two_pow_mul_inv 3 300

end leanSphincs.QuantumGame.Multi.Qrpm
