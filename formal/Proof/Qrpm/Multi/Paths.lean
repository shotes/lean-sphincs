module

public import Proof.Qrpm.Multi.Forest

@[expose] public section

/-!
# The global structural table and its mask (multi-user QRPM)

One change of variables for all users. Fix `(π, k, k')`. The structural rounds of **all** users
are one masked table of `h : Z → X` (`tableJ`), indexed by `Fin n × Round` and ranked by block
index (dependencies stay inside each user): row `(i, r)` reads the `h` cell after the round of
user `i`'s path and outputs the `k'`-cell rate plus `h` there. Per user it is the scalar
`Paths.table` (`tableJ_tab`).

* **Global fill** (`tab_fillJ`, `labels_fillJ`): on the mask (all `h` cells of all users distinct)
  `fillV` writes every user's coordinates at once; each user's honest labels are `lab (M i) (y i)`.
* **The averaged statement** (`avg_perm_leJ`): a test `F ≤ 1` of the uniform permutation is at most
  its average over `(π, k, k')`, uniform coordinates `y : Fin n → Round → X` of all users on the
  joint mask and the rest of `h`, plus the joint mask's bad mass `maskBadJ`.
* **The bad mass** (`maskBadJ_le`): `R² / |X| + R² |X| / (|X × Z| - 1)` for `R = n · #Round`
  rows at injective public parameters: the structural entering rates are injective except for
  `R² / |X|` (`avg_xpJ_not_injective`); then `k` at them is the joint table `ktableJ`, and `π` is
  evaluated at fixed distinct points. Per profile, for `n ≤ 2^40` (`R² ≤ 2^208`): `≤ 2^-302`
  (`maskBadJ_profile`), paid once for all users.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.Graph Paths
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

/-- Averaging over curried coordinates is averaging over the uncurried ones. -/
theorem avg_uncurry {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] (g : (I × J → W) → ℝ≥0∞) :
    avg (fun y : I → J → W ↦ g (Function.uncurry y)) = avg g :=
  avg_equiv (Equiv.curry I J W).symm g

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat) (π : Equiv.Perm (X × Z)) (k k' : X → Z)

/-- **The structural rounds of all users as one masked table of `h`.** -/
noncomputable def tableJ : MaskTable (Fin n × Round) Z X where
  cell u Y := cap π k k' (entr (M u.1) π k k' (fun r ↦ Y (u.1, r)) u.2.1.1 u.2.1.2.val)
  off u Y := (mid π k (entr (M u.1) π k k' (fun r ↦ Y (u.1, r)) u.2.1.1 u.2.1.2.val)).1
  pre u v := rk u.2 < rk v.2
  wf := (measure fun u : Fin n × Round ↦ rk u.2).wf
  dep u Y Y' h := by
    have e := entr_congr (M u.1) π k k' u.2.1.1 u.2.1.2.val fun r hr ↦ h (u.1, r) hr
    exact ⟨by rw [e], by rw [e]⟩

/-- Per user, the joint table is the scalar one. -/
theorem tableJ_tab (h : Z → X) (u : Fin n × Round) :
    (tableJ M π k k').tab h u = (table (M u.1) π k k').tab h u.2 := by
  have e : (tableJ M π k k').tab h = fun u ↦ (table (M u.1) π k k').tab h u.2 :=
    MaskTable.tab_unique fun u ↦ ((table (M u.1) π k k').tab_eq h u.2).symm
  rw [e]

theorem tableJ_cell (y : Fin n → Round → X) (u : Fin n × Round) :
    (tableJ M π k k').cell u (Function.uncurry y) = (table (M u.1) π k k').cell u.2 (y u.1) := rfl

theorem tableJ_off (y : Fin n → Round → X) (u : Fin n × Round) :
    (tableJ M π k k').off u (Function.uncurry y) = (table (M u.1) π k k').off u.2 (y u.1) := rfl

variable {M π k k'}

/-- **Global fill**: on the joint mask every user's structural rounds output its coordinates. -/
theorem tab_fillJ {y : Fin n → Round → X} (hy : (tableJ M π k k').Inj (Function.uncurry y))
    (h : Z → X) (i : Fin n) :
    (table (M i) π k k').tab ((tableJ M π k k').fillV (Function.uncurry y) h) = y i := by
  funext r
  rw [← tableJ_tab M π k k' _ (i, r), MaskTable.tab_fillV hy]
  rfl

/-- **On the joint mask every user's honest labels are its coordinates' labels.** -/
theorem labels_fillJ {y : Fin n → Round → X} (hy : (tableJ M π k k').Inj (Function.uncurry y))
    (h : Z → X) (i : Fin n) (s : Position) (hs : (M i).ovr s = none) :
    spongeKeccak (spongePerm ((tableJ M π k k').fillV (Function.uncurry y) h, k, k') π)
        (canonicalGraphInput (M i).P (M i).ots (M i).fts s (lab (M i) (y i))) =
      lab (M i) (y i) s := by
  have e := agrees_lab (M i) π k k' ((tableJ M π k k').fillV (Function.uncurry y) h) s hs
  rwa [tab_fillJ hy] at e

variable (M)

/-- The joint mask's bad mass: some two rounds of any users share an `h` cell, for uniform
coordinates of all users. -/
noncomputable def maskBadJ : ℝ≥0∞ :=
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
    avg fun y : Fin n → Round → X ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y))

/-- **The reparametrized permutation average, once for all users.** -/
theorem avg_perm_leJ (F : Equiv.Perm Model.KeccakState → ℝ≥0∞) (hF : ∀ σ, F σ ≤ 1) :
    avg F ≤ (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
        avg fun y : Fin n → Round → X ↦ flag ((tableJ M π k k').Inj (Function.uncurry y)) *
          avg fun h : Z → X ↦
            F (sigmaOf (spongePerm ((tableJ M π k k').fillV (Function.uncurry y) h, k, k') π))) +
      maskBadJ M := by
  rw [avg_perm, maskBadJ, ← avg_add]
  refine avg_mono fun π ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k' ↦ ?_
  set T := tableJ M π k k'
  rw [← avg_add, avg_uncurry (fun Y ↦ (flag (T.Inj Y) *
      avg fun h : Z → X ↦ F (sigmaOf (spongePerm (T.fillV Y h, k, k') π))) + flag (¬T.Inj Y))]
  have split : ∀ h : Z → X, F (sigmaOf (spongePerm (h, k, k') π)) ≤
      flag (T.Inj (T.tab h)) * F (sigmaOf (spongePerm (h, k, k') π)) +
        flag (¬T.Inj (T.tab h)) := fun h ↦ by
    by_cases hi : T.Inj (T.tab h)
    · simp [hi]
    · simp only [hi, not_false_eq_true, flag_true, flag_false, zero_mul, zero_add]
      exact hF _
  calc avg (fun h : Z → X ↦ F (sigmaOf (spongePerm (h, k, k') π)))
      ≤ avg (fun h : Z → X ↦ flag (T.Inj (T.tab h)) * F (sigmaOf (spongePerm (h, k, k') π))) +
          avg (fun h : Z → X ↦ flag (¬T.Inj (T.tab h))) := by
        rw [← avg_add]
        exact avg_mono split
    _ = _ := by
        rw [T.avg_mask_fn (fun h ↦ F (sigmaOf (spongePerm (h, k, k') π))), T.avg_flag_not_tab,
          ← avg_add]

/-! ## The bad mass -/

variable (y : Fin n → Round → X)

/-- The joint mask after reparametrizing `k`: `π` at the fixed points `(xpJ u, c u)`. -/
def InjCJ (π : Equiv.Perm (X × Z)) (k' : X → Z) (c : Fin n × Round → Z) : Prop :=
  Function.Injective fun u ↦ gcap k' (π (xpJ M y u, c u))

theorem avg_k_badJ (π : Equiv.Perm (X × Z)) (k' : X → Z) (hA : Function.Injective (xpJ M y)) :
    avg (fun k : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y))) =
      avg (fun c : Fin n × Round → Z ↦ flag (¬InjCJ M y π k' c)) := by
  have hk : ∀ k : X → Z, (tableJ M π k k').Inj (Function.uncurry y) ↔
      InjCJ M y π k' ((ktableJ M π k' y).tab k) := fun k ↦ by
    have e : (fun u ↦ (tableJ M π k k').cell u (Function.uncurry y)) =
        fun u ↦ gcap k' (π (xpJ M y u, (ktableJ M π k' y).tab k u)) := by
      funext u
      rw [tableJ_cell, ktableJ_tab]
      exact cap_entr (M u.1) π k' (y u.1) k u.2
    exact iff_of_eq (congrArg Function.Injective e)
  have e := (ktableJ M π k' y).avg_mask fun c _ ↦ flag (¬InjCJ M y π k' c)
  simp only [flag_true (ktableJ_inj M π k' y hA _), one_mul, avg_const] at e
  rw [e]
  exact avg_congr fun k ↦ by rw [hk]

theorem avg_perm_InjCJ (k' : X → Z) (hA : Function.Injective (xpJ M y)) (c : Fin n × Round → Z)
    (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬InjCJ M y π k' c)) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 *
        ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  refine avg_not_injective_le (T := Equiv.Perm (X × Z))
    (fun π u ↦ gcap k' (π (xpJ M y u, c u))) fun a b h ↦ ?_
  have hab : (xpJ M y a, c a) ≠ (xpJ M y b, c b) := fun e ↦ h (hA (congrArg Prod.fst e))
  exact avg_perm_gcap_le k' hab h2

/-- **The bad mass of the joint structural mask.** -/
theorem maskBadJ_le (hP : Function.Injective fun i ↦ (M i).P) (h2 : 2 ≤ Fintype.card (X × Z)) :
    maskBadJ M ≤ (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 *
        ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  set B := (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 *
    ((Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
  have reorder : maskBadJ M = avg fun y : Fin n → Round → X ↦ avg fun k' : X → Z ↦
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦
        flag (¬(tableJ M π k k').Inj (Function.uncurry y)) := by
    rw [maskBadJ]
    calc _ = avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun y : Fin n → Round → X ↦
            avg fun k' : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y)) :=
          avg_congr fun π ↦ avg_congr fun k ↦ avg_comm _
      _ = avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Fin n → Round → X ↦ avg fun k : X → Z ↦
            avg fun k' : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y)) :=
          avg_congr fun π ↦ avg_comm _
      _ = avg fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦
            avg fun k' : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y)) := avg_comm _
      _ = avg fun y : Fin n → Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
            avg fun k : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y)) :=
          avg_congr fun y ↦ avg_congr fun π ↦ avg_comm _
      _ = _ := avg_congr fun y ↦ avg_comm _
  rw [reorder]
  have hy : ∀ y : Fin n → Round → X, (avg fun k' : X → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
      avg fun k : X → Z ↦ flag (¬(tableJ M π k k').Inj (Function.uncurry y))) ≤
        flag (¬Function.Injective (xpJ M y)) + B := fun y ↦ by
    by_cases hA : Function.Injective (xpJ M y)
    · refine le_add_left (avg_le fun k' ↦ ?_)
      calc (avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦
            flag (¬(tableJ M π k k').Inj (Function.uncurry y)))
          = avg fun π : Equiv.Perm (X × Z) ↦ avg fun c : Fin n × Round → Z ↦
              flag (¬InjCJ M y π k' c) :=
            avg_congr fun π ↦ avg_k_badJ M y π k' hA
        _ = avg fun c : Fin n × Round → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
              flag (¬InjCJ M y π k' c) := avg_comm _
        _ ≤ B := avg_le fun c ↦ avg_perm_InjCJ M y k' hA c h2
    · rw [flag_true hA]
      exact le_add_right (avg_le fun k' ↦ avg_le fun π ↦ avg_le fun k ↦ Load.flag_le_one _)
  calc _ ≤ avg fun y : Fin n → Round → X ↦ flag (¬Function.Injective (xpJ M y)) + B := avg_mono hy
    _ ≤ _ := by
        rw [avg_add, avg_const]
        exact add_le_add (avg_xpJ_not_injective M hP) le_rfl

end scheme

/-- `|X| / (|X × Z| - 1) ≤ 2^-511`. -/
theorem rateX_le :
    (Fintype.card X : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 511)⁻¹ := by
  have hc : (2 : ℝ≥0∞) ^ 1599 ≤ ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_prod, Load.card_rate, Load.card_capacity]
    have hs (n : ℕ) : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
      rw [pow_succ]
      have : 0 < 2 ^ n := Nat.two_pow_pos _
      omega
    rw [← pow_add, show 1088 + 512 = 1599 + 1 from rfl]
    exact_mod_cast hs 1599
  rw [Load.card_rate, Nat.cast_pow, Nat.cast_ofNat]
  exact (mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hc)).trans_eq (Load.two_pow_mul_inv 1088 511)

open Spec Private in
/-- **The global structural patch per profile**: `R² (2^-1088 + 2^-511) ≤ 2^-302` for `n ≤ 2^40`
users with injective public words (`R² ≤ 2^208`). -/
theorem maskBadJ_profile (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) {A : Fin n → Word}
    (T : Fin n → Table) (hA : Function.Injective A) :
    @maskBadJ p.params n (mats p A T) ≤ ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
  let _ := p.params
  refine (maskBadJ_le (mats p A T) (mats_P_inj p T hA) Load.two_le_card_state).trans ?_
  have hR : (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 ≤ 2 ^ 208 := by
    have := Nat.pow_le_pow_left (card_rows_le_pow p hn) 2
    rw [← pow_mul] at this
    exact_mod_cast this
  have hX : (Fintype.card X : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ 1088)⁻¹ := by
    rw [Load.card_rate, Nat.cast_pow, Nat.cast_ofNat]
  rw [hX]
  calc _ ≤ (2 : ℝ≥0∞) ^ 208 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ + 2 ^ 208 * ((2 : ℝ≥0∞) ^ 511)⁻¹ :=
        add_le_add (mul_le_mul' hR le_rfl) (mul_le_mul' hR rateX_le)
    _ = ((2 : ℝ≥0∞) ^ 880)⁻¹ + ((2 : ℝ≥0∞) ^ 303)⁻¹ := by
        rw [Load.two_pow_mul_inv 208 880, Load.two_pow_mul_inv 208 303]
    _ ≤ ((2 : ℝ≥0∞) ^ 303)⁻¹ + ((2 : ℝ≥0∞) ^ 303)⁻¹ :=
        add_le_add (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
    _ = _ := by
        rw [← two_mul]
        simpa only [pow_one] using Load.two_pow_mul_inv 1 302

end leanSphincs.QuantumGame.Multi.Qrpm
