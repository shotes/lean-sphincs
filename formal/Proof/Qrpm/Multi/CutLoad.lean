module

public import Proof.Qrpm.Multi.StructuralPair
public import Proof.Qrpm.Multi.DigestLoad
public import Proof.Qrpm.Assembly.CutLoad

@[expose] public section

/-!
# The joint load certificate of the physical cut

The cut is supported on one joint good event `CutGood` of the common world `(A, T, y, π, f)`:

* `loc`: every user's scalar static loads `Pruning.Good` on its own projection `(A i, T i, y i)`
  with the shared `(π, f)` (`HStatic18`, `SelfLoad36`, local `HwLoad2`), at the actual root
  `rootBytes p (y i)`;
* `digest`: global rate injection and capacity load `1024` of the digest labels of all users
  (`DigestLoad1024`), on the reference coordinates;
* `hw`: the eligible load of the structural rows of **all** users at the vector of their actual
  roots (`HwLoad2J`).

The global exclusion sets are `cutH`, `cutK`, `cutK'`: the structural `h` cells, entering rates
and middle rates of all users. On `CutGood`, every request of every user has at most two bases
incident to them at its actual root (`CutGood.hload`), every user's bases self-alias at most
thirty-six times per request (`CutGood.selfLoad`), and the global weights are at most `1024`
(`DigestLoad1024`): `CutGood.ready`. The local `18`/`36` and the global `1024` are different loads.

`avg_not_cutGood_le`: with injective public words the event fails for at most

`E_cut = n 2^-92 + E_hw + D² 2^-1087 + E_occ`,  `R = n · #Round`,  `D = n 2^480`,

by the marginals `Pruning.bad_le` (the roots fixed by `y` before averaging `π, f`), the global
structural load at the actual roots `avg_not_hwLoad2J_users_le` (`E_hw = hwCost n R`) and the
global digest load `avg_not_digestLoad1024_users_le` (`digestCost n`). Each is an unconditional
average in the common coordinates. `cutCost_le`: at most `n 2^-66` for `n ≤ 2^40`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak Paths GraphLabels
open GraphRuntime.Staged.Pruning (Good bad_le)

variable (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (π : Equiv.Perm (X × Z)) (f : JointKey)

/-- The structural `h` cells of all users. -/
noncomputable def cutH : Finset Z :=
  letI := p.params; gHwH (mats p A T) π (keys f).1 (keys f).2 y

/-- The structural entering rates of all users. -/
noncomputable def cutK : Finset X := letI := p.params; gHwK (mats p A T) y

/-- The structural middle rates of all users. -/
noncomputable def cutK' : Finset X :=
  letI := p.params; gHwK' (mats p A T) π (keys f).1 (keys f).2 y

/-- The users' public words as bytes. -/
def cutP : Fin n → Bytes := fun i ↦ (A i).toList

/-- The users' roots, fixed by their round outputs. -/
noncomputable def cutRoot : Fin n → Bytes := fun i ↦ rootBytes p (y i)

/-- **The joint good event of the physical cut.** -/
structure CutGood : Prop where
  /-- Every user's scalar static loads on its own projection. -/
  loc : ∀ i, Good π p (A i) (T i) (y i) f
  /-- Global rate injection and capacity load `1024` of all digest labels. -/
  digest : DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π
  /-- The eligible load of the structural rows of all users, at their actual roots. -/
  hw : letI := p.params; HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y

theorem cutP_length (i : Fin n) : (cutP A i).length = N := Vector.length_toList

theorem cutRoot_length (i : Fin n) : (cutRoot p y i).length = N :=
  GraphRuntime.Staged.Pruning.root_length p (y i)

theorem gWord_mats (i : Fin n) : (letI := p.params; gWord (mats p A T) i) = cutP A i :=
  StaticWave.GraphSigner.par_bytes p (A i) (T i)

variable {p A T y π f}

/-- User `i`'s bases self-alias at most thirty-six times per request. -/
theorem CutGood.selfLoad (h : CutGood p A T y π f) (i : Fin n) :
    SelfLoad36 (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π :=
  (h.loc i).2.1

/-- **Two incident bases per request** of every user at its actual root, for the global
structural sets. -/
theorem CutGood.hload (h : CutGood p A T y π f) (i : Fin n) (m : Req) :
    ∃ S : Finset Stopped.Base, #S ≤ 2 ∧ ∀ b, Hit (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π
      (cutH p A T y π f) (cutK p A T y) (cutK' p A T y π f) (m, b) → b ∈ S := by
  let _ := p.params
  have e := gWord_mats p A T i
  have := hload_of_hwLoad2J (mats p A T) h.hw i m
  rw [e] at this
  exact this

/-- **The hypotheses of the keyed retirement and the growth**: the global digest load, two
incident bases per request and thirty-six self-aliases per request of every user. -/
theorem CutGood.ready (h : CutGood p A T y π f) :
    DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π ∧
      (∀ i m, ∃ S : Finset Stopped.Base, #S ≤ 2 ∧
        ∀ b, Hit (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π
          (cutH p A T y π f) (cutK p A T y) (cutK' p A T y π f) (m, b) → b ∈ S) ∧
      ∀ i, SelfLoad36 (cutP A i) (cutRoot p y i) (keys f).1 (keys f).2 π :=
  ⟨h.digest, h.hload, h.selfLoad⟩

/-- **The cost of the joint cut**: `E_cut = n 2^-92 + E_hw + D² 2^-1087 + E_occ`. -/
noncomputable def cutCost (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 92)⁻¹ + hwCost n (Fintype.card (Fin n × @Round p.params)) + digestCost n

variable (p T) in
/-- **The joint load certificate fails** for at most `E_cut` of the common world, with injective
public words. -/
theorem avg_not_cutGood_le :
    avg (fun A : Fin n → Word ↦ avg fun y : Fin n → @Round p.params → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧ ¬CutGood p A T y π f)) ≤ cutCost p n := by
  let _ := p.params
  have hpt (A : Fin n → Word) (y : Fin n → Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey) :
      flag (Function.Injective A ∧ ¬CutGood p A T y π f) ≤
        ∑ i : Fin n, flag (¬Good π p (A i) (T i) (y i) f) +
          flag (Function.Injective A ∧
            ¬HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y) +
          flag (Function.Injective A ∧
            ¬DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π) := by
    refine (flag_mono fun h ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add
      ((flag_or_le _ _).trans (add_le_add (flag_exists_le_sum _) le_rfl)) le_rfl))
    obtain ⟨hA, hc⟩ := h
    by_cases hl : ∀ i, Good π p (A i) (T i) (y i) f
    · by_cases hw : HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y
      · exact Or.inr ⟨hA, fun hd ↦ hc ⟨hl, hd, hw⟩⟩
      · exact Or.inl (Or.inr ⟨hA, hw⟩)
    · exact Or.inl (Or.inl (not_forall.mp hl))
  -- the marginals
  have hloc (A : Fin n → Word) (i : Fin n) : avg (fun y : Fin n → Round → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (¬Good π p (A i) (T i) (y i) f)) ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹ := by
    rw [avg_comm]
    refine le_of_eq_of_le (avg_congr fun π ↦ avg_coord i fun y₀ : Round → X ↦
      avg fun f : JointKey ↦ flag (¬Good π p (A i) (T i) y₀ f)) (bad_le p (A i) (T i))
  -- the global structural union
  have hhw : avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧
          ¬HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y)) ≤
      hwCost n (Fintype.card (Fin n × Round)) := by
    refine le_of_eq_of_le (avg_congr fun A ↦ avg_congr fun y ↦ avg_congr fun π ↦ ?_)
      (avg_not_hwLoad2J_users_le p T)
    rw [avg_keys fun k k' ↦
      flag (Function.Injective A ∧ ¬HwLoad2J (mats p A T) (cutRoot p y) π k k' y)]
    exact avg_comm _
  -- the global digest load
  have hdg (A : Fin n → Word) (y : Fin n → Round → X) : avg (fun π : Equiv.Perm (X × Z) ↦
      avg fun f : JointKey ↦ flag (Function.Injective A ∧
        ¬DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) ≤ digestCost n := by
    by_cases hA : Function.Injective A
    · exact (avg_mono fun π ↦ avg_mono fun f ↦ flag_mono fun h ↦ h.2).trans
        (avg_not_digestLoad1024_users_le p hA y)
    · exact (avg_le fun π ↦ avg_le fun f ↦ by rw [flag_false fun h ↦ hA h.1]).trans zero_le
  calc _ ≤ avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
        avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
          ∑ i : Fin n, flag (¬Good π p (A i) (T i) (y i) f) +
            flag (Function.Injective A ∧
              ¬HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y) +
            flag (Function.Injective A ∧
              ¬DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) :=
        avg_mono fun A ↦ avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun f ↦ hpt A y π f
    _ = avg (fun A : Fin n → Word ↦ ∑ i : Fin n, avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
            flag (¬Good π p (A i) (T i) (y i) f)) +
        avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
            flag (Function.Injective A ∧
              ¬HwLoad2J (mats p A T) (cutRoot p y) π (keys f).1 (keys f).2 y)) +
        avg (fun A : Fin n → Word ↦ avg fun y : Fin n → Round → X ↦
          avg fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦ flag (Function.Injective A ∧
            ¬DigestLoad1024 (cutP A) (cutRoot p y) (keys f).1 (keys f).2 π)) := by
        simp only [avg_add, avg_finset_sum]
    _ ≤ avg (fun _ : Fin n → Word ↦ ∑ _i : Fin n, ((2 : ℝ≥0∞) ^ 92)⁻¹) +
        hwCost n (Fintype.card (Fin n × Round)) +
        avg (fun _ : Fin n → Word ↦ avg fun _ : Fin n → Round → X ↦ digestCost n) := by
        exact add_le_add (add_le_add (avg_mono fun A ↦ sum_le_sum fun i _ ↦ hloc A i) hhw)
          (avg_mono fun A ↦ avg_mono fun y ↦ hdg A y)
    _ = _ := by
        rw [avg_const, avg_const, avg_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          cutCost]

private theorem half_add (c : ℕ) :
    ((2 : ℝ≥0∞) ^ (c + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (c + 1))⁻¹ = ((2 : ℝ≥0∞) ^ c)⁻¹ := by
  rw [← two_mul, two_mul_inv_pow]

private theorem inv_two_pow_le {a b : ℕ} (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- **At most `2^40` users**: `E_cut ≤ n 2^-66`, from `E_hw ≤ n 2^-67`, `D² 2^-1087 ≤ n 2^-87` and
`E_occ ≤ n 2^-105`. -/
theorem cutCost_le {n : ℕ} (hn : n ≤ 2 ^ 40) : cutCost p n ≤ n * ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
  unfold cutCost
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 92)⁻¹ + n * ((2 : ℝ≥0∞) ^ 67)⁻¹ +
        n * (((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 105)⁻¹) := by
        gcongr
        · exact hwCost_le hn (card_rows_le p n)
        · exact digestCost_le hn
    _ = n * ((((2 : ℝ≥0∞) ^ 92)⁻¹ + (((2 : ℝ≥0∞) ^ 87)⁻¹ + ((2 : ℝ≥0∞) ^ 105)⁻¹)) +
        ((2 : ℝ≥0∞) ^ 67)⁻¹) := by ring
    _ ≤ n * ((((2 : ℝ≥0∞) ^ 68)⁻¹ + (((2 : ℝ≥0∞) ^ 69)⁻¹ + ((2 : ℝ≥0∞) ^ 69)⁻¹)) +
        ((2 : ℝ≥0∞) ^ 67)⁻¹) := by
        gcongr (n : ℝ≥0∞) * (?_ + (?_ + ?_) + _)
        · exact inv_two_pow_le (a := 92) (b := 68) (by norm_num)
        · exact inv_two_pow_le (a := 87) (b := 69) (by norm_num)
        · exact inv_two_pow_le (a := 105) (b := 69) (by norm_num)
    _ = n * ((2 : ℝ≥0∞) ^ 66)⁻¹ := by rw [half_add, half_add, half_add]

end leanSphincs.QuantumGame.Multi.Qrpm

end
