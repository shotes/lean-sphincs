module

public import Proof.Qrpm.Assembly.SkeletonRate
public import Proof.Qrpm.Assembly.FixedTrialFrozen
public import Proof.Qrpm.Assembly.EligibleStruct

@[expose] public section

/-!
# Separation of the mixed static skeleton (QRPM)

The static rows of a fixed world `(M, y)` are the structural rounds `Round` (entering `π` at
`(xp M y r, ktable … r)`, chained by `prevR`) and the honest WOTS+C trials `FixedTrial.trials`
(one block each, entering at `(trialRate …, T (trialRate …))` from the sponge root). Over the
index `Idx := Round ⊕ trials` they form one `Skeleton` with inputs `xIn`, parents `prevIn`,
honest capacities `aIn` and output capacities `capIn`.

* `capIn_eq`: the output capacities are `Skeleton.outputCap` with the tagged second mask
  `Sum.elim k' T'` (`X ⊕ X`): structural middle rates read `k'`, trial middle rates read `T'`.
* `avg_not_separated_le`: for injective `xp M y` and `¬KHit`, the skeleton fails `Separated`
  for at most `2^-300` of `(π, f, T, T')`. Reparametrizing `k` at the entering rates
  (`ktable.avg_mask`) makes the structural `a` uniform and independent of `(π, k')`; then
  `Skeleton.avg_sep_mask` applies for each fixed `a`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.SkeletonMixed

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Paths FixedTrial leanSphincs.Quantum.Selection
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

section scheme

variable [Params]

/-- The static rows: structural rounds and honest trials. -/
abbrev Idx : Type := Round ⊕ ↥(trials : Finset (OtsKey × ℕ))

/-- The parent row: the previous round of a later round, the root otherwise. -/
def prevIn : Idx → Option Idx
  | .inl r => if h : r.1.2.val = 0 then none else some (.inl (prevR r h))
  | .inr _ => none

/-- The tag of the second mask: structural middle rates read `k'`, trial middle rates `T'`. -/
def tagIn : Idx → X → X ⊕ X := Sum.elim (fun _ ↦ Sum.inl) (fun _ ↦ Sum.inr)

theorem tagIn_eq {i j : Idx} {u v : X} (h : tagIn i u = tagIn j v) : u = v := by
  cases i <;> cases j <;> simp_all [tagIn]

variable (M : Mat) (y : Round → X)

/-- The entering rates: `xp` at the rounds, the trial rate at the trials. -/
def xIn : Idx → X :=
  Sum.elim (xp M y) (fun q ↦ trialRate M.P (GraphView.publicData (lab M y)) q.val.1 q.val.2)

/-- The honest entering capacities: `ktable` at the rounds, `T` at the trial rates. -/
noncomputable def aIn (π : Equiv.Perm (X × Z)) (f : JointKey) (T : X → Z) : Idx → Z :=
  Sum.elim ((ktable M π (keys f).2 y).tab (keys f).1) (fun q ↦ T (xIn M y (.inr q)))

/-- The output capacities: `capAt` at the rounds, `trialCap` at the trials. -/
def capIn (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z) : Idx → Z :=
  Sum.elim (capAt M π y f)
    (fun q ↦ trialCap M.P (GraphView.publicData (lab M y)) π T T' q.val.1 q.val.2)

theorem capIn_eq (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z) :
    capIn M y π f T T' =
      Skeleton.outputCap (xIn M y) (aIn M y π f T) π tagIn (Sum.elim (keys f).2 T') := by
  funext i
  cases i with
  | inl r =>
    simp only [capIn, Skeleton.outputCap, xIn, aIn, tagIn, Sum.elim_inl, capAt, midAt,
      Load.mid_entr]
    rfl
  | inr q =>
    simp only [capIn, Skeleton.outputCap, xIn, aIn, tagIn, Sum.elim_inr, trialCap_eq, trialXi_eq]

theorem xIn_inj (hA : Function.Injective (xp M y))
    (hK : ¬KHit M y M.P (GraphView.publicData (lab M y))) : Function.Injective (xIn M y) := by
  rintro (r | q) (r' | q') h
  · exact congrArg _ (hA h)
  · exact (hK ⟨q'.val, q'.2, r, h⟩).elim
  · exact (hK ⟨q.val, q.2, r', h.symm⟩).elim
  · obtain ⟨h1, h2⟩ := trialRate_inj _ _ (mem_trials.1 q.2).2 (mem_trials.1 q'.2).2 h
    exact congrArg _ (Subtype.ext (Prod.ext h1 h2))

/-- **The skeleton bound** before the numbers. -/
theorem avg_not_separated_le_cost (hA : Function.Injective (xp M y))
    (hK : ¬KHit M y M.P (GraphView.publicData (lab M y))) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ avg fun T : X → Z ↦
      avg fun T' : X → Z ↦
        flag (¬Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))) ≤
      (Fintype.card Idx : ℝ≥0∞)^2 * Skeleton.rateCost X Z +
      ((Fintype.card (Option Idx) : ℝ≥0∞)^2 * (Fintype.card Z : ℝ≥0∞)⁻¹ +
      (Fintype.card (Idx × Option Idx) : ℝ≥0∞)^2 * Skeleton.rateCost X Z) := by
  classical
  let A : (Round → Z) → (X → Z) → Idx → Z := fun c T ↦ Sum.elim c (fun q ↦ T (xIn M y (.inr q)))
  let Fa : Equiv.Perm (X × Z) → (Idx → Z) → (X ⊕ X → Z) → ℝ≥0∞ := fun π a g ↦
    flag (¬Skeleton.Separated (xIn M y) prevIn π a (Skeleton.outputCap (xIn M y) a π tagIn g))
  let G : Equiv.Perm (X × Z) → (X → Z) → (Round → Z) → ℝ≥0∞ := fun π k' c ↦
    avg fun T : X → Z ↦ avg fun T' : X → Z ↦ Fa π (A c T) (Sum.elim k' T')
  have hmask (π : Equiv.Perm (X × Z)) (k' : X → Z) :
      avg (fun k : X → Z ↦ G π k' ((ktable M π k' y).tab k)) = avg (G π k') := by
    have hI : ∀ c, (ktable M π k' y).Inj c := fun _ ↦ hA
    have e := (ktable M π k' y).avg_mask fun c _ ↦ G π k' c
    simp only [flag_true (hI _), one_mul, avg_const] at e
    exact e.symm
  have hkeys (h : (X ⊕ X → Z) → ℝ≥0∞) :
      avg (fun k' : X → Z ↦ avg fun T' : X → Z ↦ h (Sum.elim k' T')) = avg h := by
    refine (avg_keys fun k' T' ↦ h (Sum.elim k' T')).symm.trans (avg_congr fun g ↦ ?_)
    exact congrArg h (Sum.elim_comp_inl_inr g)
  calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
          G π (keys f).2 ((ktable M π (keys f).2 y).tab (keys f).1)) :=
        avg_congr fun π ↦ avg_congr fun f ↦ avg_congr fun T ↦ avg_congr fun T' ↦ by
          rw [capIn_eq]; rfl
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ avg (G π k')) :=
        avg_congr fun π ↦ ((avg_keys fun k k' ↦ G π k' ((ktable M π k' y).tab k)).trans
          (avg_comm _)).trans (avg_congr fun k' ↦ hmask π k')
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun g : X ⊕ X → Z ↦
          avg fun p : (Round → Z) × (X → Z) ↦ Fa π (A p.1 p.2) g) := by
        refine avg_congr fun π ↦ ?_
        refine Eq.trans ?_ (hkeys fun g ↦ avg fun p : (Round → Z) × (X → Z) ↦ Fa π (A p.1 p.2) g)
        refine avg_congr fun k' ↦ ?_
        calc avg (G π k') = avg (fun c : Round → Z ↦ avg fun T' : X → Z ↦ avg fun T : X → Z ↦
              Fa π (A c T) (Sum.elim k' T')) := avg_congr fun c ↦ avg_comm _
          _ = avg (fun T' : X → Z ↦ avg fun c : Round → Z ↦ avg fun T : X → Z ↦
              Fa π (A c T) (Sum.elim k' T')) := avg_comm _
          _ = _ := avg_congr fun T' ↦
              (avg_prod fun p : (Round → Z) × (X → Z) ↦ Fa π (A p.1 p.2) (Sum.elim k' T')).symm
    _ = avg (fun p : (Round → Z) × (X → Z) ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun g : X ⊕ X → Z ↦ Fa π (A p.1 p.2) g) :=
        (avg_congr fun π ↦ avg_comm _).trans (avg_comm _)
    _ ≤ _ := avg_le fun p ↦ Skeleton.avg_sep_mask (xIn M y) prevIn (A p.1 p.2) (xIn_inj M y hA hK)
        Load.two_le_card_state tagIn fun _ _ _ _ ↦ tagIn_eq

theorem rateCost_le : Skeleton.rateCost X Z ≤ ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
  have hc : (2 : ℝ≥0∞) ^ 1599 ≤ ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_prod, Load.card_rate, Load.card_capacity]
    have hs (n : ℕ) : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
      rw [pow_succ]
      have : 0 < 2 ^ n := Nat.two_pow_pos _
      omega
    rw [← pow_add, show 1088 + 512 = 1599 + 1 from rfl]
    exact_mod_cast hs 1599
  unfold Skeleton.rateCost
  rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hc)).trans_eq (Load.two_pow_mul_inv 512 1087)

/-- **The mixed static skeleton is separated** except for at most `2^-300` of `(π, f, T, T')`. -/
theorem avg_not_separated_le (hkeys : keyBound ≤ 2 ^ 31) (hR : Fintype.card Round ≤ 2 ^ 76)
    (hA : Function.Injective (xp M y)) (hK : ¬KHit M y M.P (GraphView.publicData (lab M y))) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ avg fun T : X → Z ↦
      avg fun T' : X → Z ↦
        flag (¬Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))) ≤
      ((2 : ℝ≥0∞) ^ 300)⁻¹ := by
  have hI : Fintype.card Idx ≤ 2 ^ 77 := by
    rw [Fintype.card_sum, Fintype.card_coe]
    have := card_trials_le hkeys
    omega
  have hO : Fintype.card (Option Idx) ≤ 2 ^ 78 := by
    rw [Fintype.card_option]
    omega
  have hP : Fintype.card (Idx × Option Idx) ≤ 2 ^ 155 := by
    rw [Fintype.card_prod, show 155 = 77 + 78 from rfl, pow_add]
    exact Nat.mul_le_mul hI hO
  have hZ : (Fintype.card Z : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have term {n m N : ℕ} {ε : ℝ≥0∞} (hn : n ^ 2 ≤ 2 ^ m) (hm : m + 302 ≤ N)
      (hε : ε ≤ ((2 : ℝ≥0∞) ^ N)⁻¹) : (n : ℝ≥0∞) ^ 2 * ε ≤ ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
    refine (mul_le_mul' le_rfl hε).trans ?_
    have := natCast_mul_inv_le (n := 302) hn hm
    push_cast at this
    exact this
  refine (avg_not_separated_le_cost M y hA hK).trans ?_
  have sq {n m : ℕ} (h : n ≤ 2 ^ m) : n ^ 2 ≤ 2 ^ (m * 2) :=
    (Nat.pow_le_pow_left h 2).trans_eq (pow_mul 2 m 2).symm
  refine (add_le_add (term (sq hI) (by norm_num) rateCost_le)
    (add_le_add (term (sq hO) (by norm_num) hZ.le)
    (term (sq hP) (by norm_num) rateCost_le))).trans ?_
  calc ((2 : ℝ≥0∞) ^ 302)⁻¹ + (((2 : ℝ≥0∞) ^ 302)⁻¹ + ((2 : ℝ≥0∞) ^ 302)⁻¹)
      ≤ ((2 : ℝ≥0∞) ^ 302)⁻¹ + (((2 : ℝ≥0∞) ^ 302)⁻¹ + ((2 : ℝ≥0∞) ^ 302)⁻¹) +
        ((2 : ℝ≥0∞) ^ 302)⁻¹ := le_add_right le_rfl
    _ = 2 ^ 2 * ((2 : ℝ≥0∞) ^ (2 + 300))⁻¹ := by ring
    _ = _ := Load.two_pow_mul_inv 2 300

end scheme

/-- **Per profile**: `R ≤ 2^76` rounds and at most `2^50` trials. -/
theorem avg_not_separated_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (M : Mat) (y : Round → X), Function.Injective (xp M y) →
      ¬KHit M y M.P (GraphView.publicData (lab M y)) →
      avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ avg fun T : X → Z ↦
        avg fun T' : X → Z ↦
          flag (¬Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))) ≤
        ((2 : ℝ≥0∞) ^ 300)⁻¹ :=
  letI := p.params
  fun M y hA hK ↦ avg_not_separated_le M y (keyBound_profile_le p) (Load.round_count p) hA hK

end leanSphincs.QuantumGame.Qrpm.SkeletonMixed

end
