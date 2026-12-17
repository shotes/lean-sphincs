module

public import Proof.Qrpm.Multi.Counts
public import Proof.Qrpm.Assembly.CoreTable
public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

/-!
# The joint forest of structural rounds and trials (multi-user QRPM)

All users share one permutation `π` and one joint key `f`. User `i` has private material `M i`
(public parameter `(M i).P`) and independent structural round outputs `y i : Round → X`. The rows
of the joint forest are indexed by users, not by transcript occurrences:

* structural rows `Fin n × Round`, entering `π` at `xpJ M y (i, r) = xp (M i) (y i) r`;
* static rows `Fin n × Idx` (`Idx = Round ⊕ trials`), entering at `xF M y (i, e) = xIn (M i) (y i) e`.

**Entering rates** (`avg_xpJ_not_injective`). Two distinct structural rows collide for at most
`1 / |X|` of `y`: two first rows have distinct first blocks (another position, or another public
parameter by `tweak_head_inj`); a later row adds the previous output rate `y i (prevR r)`, a
coordinate read by no label and by no other row. With injective public parameters, the structural
rates fail to be injective for at most `R² / |X|`, `R = n · #Round`.

**Trials** (`avg_kHitJ_le`, `avg_xF_not_injective`). A trial of user `i` enters at its one-block
rate, a function of `(M i).P` and the labels of user `i`. Distinct trials of one user have distinct
rates (`trialRate_inj`), trials of distinct users distinct public prefixes (`trialRate_P_eq`); a
first structural row is never a trial rate (`xp_ne_trialRate`), a later one is the fresh predecessor
coordinate plus a block. So the static entering rates fail to be injective for at most
`(R² + R N) / |X|`, `N = n · #trials`.

**The `k` reparametrization** (`ktableJ`): `k` at the structural entering rates of **all** users is
one masked table, ranked by block index; its values are the honest capacities entering `π`
(`ktableJ_tab`: per user the scalar `ktable`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView leanSphincs.Quantum.Selection Paths FixedTrial Finset
open leanSphincs.QuantumGame.Qrom.Assembly.Commit (keyTrial)
open leanSphincs.Concrete (OtsKey)
open _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

/-! ## One coordinate of a curried uniform function -/

theorem update_curry {I J W : Type} [DecidableEq I] [DecidableEq J] (Y : I × J → W) (i : I)
    (a : J) (x : W) :
    Equiv.curry I J W (Function.update Y (i, a) x) =
      Function.update (Equiv.curry I J W Y) i (Function.update (Equiv.curry I J W Y i) a x) := by
  funext j b
  by_cases hj : j = i
  · subst hj
    by_cases hb : b = a
    · subst hb
      simp
    · simp [Function.update_of_ne hb, Function.update_of_ne (fun e : (j, b) = (j, a) ↦
        hb (congrArg Prod.snd e))]
  · simp [Function.update_of_ne hj, Function.update_of_ne (fun e : (j, b) = (i, a) ↦
      hj (congrArg Prod.fst e))]

/-- **One coordinate of a uniform `I → J → W` against a function of the others.** -/
theorem avg_flag_coord2_eq {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype W] [DecidableEq W] [Nonempty W] (i : I) (a : J) (g : (I → J → W) → W)
    (hg : ∀ y x, g (Function.update y i (Function.update (y i) a x)) = g y) :
    avg (fun y : I → J → W ↦ flag (y i a = g y)) = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  rw [← avg_equiv (Equiv.curry I J W)]
  refine avg_flag_coord_eq (i, a) (fun Y ↦ g (Equiv.curry I J W Y)) fun Y x ↦ ?_
  simp only [update_curry, hg]

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat)

/-! ## Structural entering rates -/

/-- The entering rate of a structural row. -/
def xpJ (y : Fin n → Round → X) (u : Fin n × Round) : X := xp (M u.1) (y u.1) u.2

theorem update_ne {y : Fin n → Round → X} {i j : Fin n} (h : j ≠ i) (a : Round) (x : X) :
    Function.update y i (Function.update (y i) a x) j = y j :=
  Function.update_of_ne h _ _

theorem update_self' (y : Fin n → Round → X) (i : Fin n) (a : Round) (x : X) :
    Function.update y i (Function.update (y i) a x) i = Function.update (y i) a x :=
  Function.update_self ..

/-- The labels of every user are blind to a non-last coordinate. -/
theorem lab_updateJ {a : Round} (ha : ∀ c, a ≠ lastR c) (y : Fin n → Round → X) (i j : Fin n)
    (x : X) : lab (M j) (Function.update y i (Function.update (y i) a x) j) = lab (M j) (y j) := by
  by_cases hj : j = i
  · subst hj
    rw [update_self', lab_update _ ha]
  · rw [update_ne hj]

theorem bl_updateJ {a : Round} (ha : ∀ c, a ≠ lastR c) (y : Fin n → Round → X) (i j : Fin n)
    (x : X) (s : Position) :
    bl (M j) (Function.update y i (Function.update (y i) a x) j) s = bl (M j) (y j) s := by
  rw [bl, bl, lab_updateJ M ha]

/-- A first structural row enters at its first block. -/
theorem xp_head {M₀ : Mat} {y₀ : Round → X} {r : Round} (hr : r.1.2.val = 0) :
    some (xp M₀ y₀ r) = (bl M₀ y₀ r.1.1).head? := by
  unfold xp
  rw [hr]
  have hne := bl_ne_nil M₀ y₀ r.1.1
  cases e : bl M₀ y₀ r.1.1 with
  | nil => exact absurd e hne
  | cons b l => simp [xpAt, e]

/-- **Two first structural rows never collide** at injective public parameters. -/
theorem xpJ_ne_of_first (hP : Function.Injective fun i ↦ (M i).P) (y : Fin n → Round → X)
    {u v : Fin n × Round} (hne : u ≠ v) (hu : u.2.1.2.val = 0) (hv : v.2.1.2.val = 0) :
    xpJ M y u ≠ xpJ M y v := by
  intro e
  have h : (bl (M u.1) (y u.1) u.2.1.1).head? = (bl (M v.1) (y v.1) v.2.1.1).head? := by
    rw [← xp_head hu, ← xp_head hv]
    exact congrArg some e
  obtain ⟨hd, hp⟩ := tweak_head_inj h
  have hi : u.1 = v.1 := hP hp
  have hs : u.2.1.1 = v.2.1.1 := Position.fields_injective hd
  exact hne (Prod.ext hi (Subtype.ext (Prod.ext hs (Fin.ext (hu.trans hv.symm)))))

/-- A later structural row against any other row: the fresh predecessor coordinate. -/
theorem avg_xpJ_pair_later {u v : Fin n × Round} (hne : u ≠ v) (hu : u.2.1.2.val ≠ 0) :
    avg (fun y : Fin n → Round → X ↦ flag (xpJ M y u = xpJ M y v)) =
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
  obtain ⟨i, r⟩ := u
  obtain ⟨j, r'⟩ := v
  have ha := prevR_ne_lastR r hu
  have := avg_flag_coord2_eq i (prevR r hu)
    (fun y ↦ xp (M j) (y j) r' - (bl (M i) (y i) r.1.1).getD r.1.2.val 0) fun y x ↦ by
      have hb := bl_updateJ M ha y i i x r.1.1
      rw [update_self'] at hb
      have hx : xp (M j) (Function.update y i (Function.update (y i) (prevR r hu) x) j) r' =
          xp (M j) (y j) r' := by
        by_cases hj : j = i
        · subst hj
          rw [update_self', xp_update (M j) r hu r' (fun e ↦ hne (by rw [e])) (y j) x]
        · rw [update_ne hj]
      simp only [hx, update_self', hb]
  refine Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this
  simp only [xpJ]
  rw [xp_prev (M i) r hu, eq_sub_iff_add_eq]

theorem avg_xpJ_pair (hP : Function.Injective fun i ↦ (M i).P) {u v : Fin n × Round}
    (hne : u ≠ v) :
    avg (fun y : Fin n → Round → X ↦ flag (xpJ M y u = xpJ M y v)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ := by
  by_cases hu : u.2.1.2.val = 0
  · by_cases hv : v.2.1.2.val = 0
    · refine (avg_le fun y ↦ ?_).trans zero_le
      rw [flag_false (xpJ_ne_of_first M hP y hne hu hv)]
    · refine le_of_eq (Eq.trans (avg_congr fun y ↦ ?_) (avg_xpJ_pair_later M hne.symm hv))
      exact congrArg flag (propext eq_comm)
  · exact (avg_xpJ_pair_later M hne hu).le

/-- **The structural entering rates of all users** fail to be injective for at most
`R² / |X|`. -/
theorem avg_xpJ_not_injective (hP : Function.Injective fun i ↦ (M i).P) :
    avg (fun y : Fin n → Round → X ↦ flag (¬Function.Injective (xpJ M y))) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ :=
  avg_not_injective_le (fun y ↦ xpJ M y) fun _ _ h ↦ avg_xpJ_pair M hP h

/-! ## Trials -/

/-- The public structural data of user `i`. -/
def dataJ (y : Fin n → Round → X) (i : Fin n) : PublicData := publicData (lab (M i) (y i))

/-- Trials with equal rates have equal public parameters. -/
theorem trialRate_P_eq {P P' : PublicParameter} {data data' : PublicData} {key key' : OtsKey}
    {c c' : ℕ} (h : trialRate P data key c = trialRate P' data' key' c') : P = P' := by
  have e : (blocks (keyTrial P data key c)).head? = (blocks (keyTrial P' data' key' c')).head? := by
    rw [head_blocks_keyTrial, head_blocks_keyTrial, h]
  rw [keyTrial_eq, keyTrial_eq] at e
  exact (tweak_head_inj e).2

/-- A trial rate of some user is the structural entering rate of some user. -/
def KHitJ (y : Fin n → Round → X) : Prop :=
  ∃ iq ∈ (univ : Finset (Fin n)) ×ˢ trials, ∃ u : Fin n × Round,
    xpJ M y u = trialRate (M iq.1).P (dataJ M y iq.1) iq.2.1 iq.2.2

/-- One trial of one user against one structural row. -/
theorem avg_kHitJ_pair (iq : Fin n × (OtsKey × ℕ)) (u : Fin n × Round) :
      avg (fun y : Fin n → Round → X ↦
        flag (xpJ M y u = trialRate (M iq.1).P (dataJ M y iq.1) iq.2.1 iq.2.2)) ≤
        (Fintype.card X : ℝ≥0∞)⁻¹ := by
  obtain ⟨j, r⟩ := u
  by_cases hr : r.1.2.val = 0
  · refine le_trans (avg_le fun (y : Fin n → Round → X) ↦ ?_) zero_le
    exact (flag_false (xp_ne_trialRate (M iq.1).P (dataJ M y iq.1) (M j) (y j) hr iq.2.1
      iq.2.2)).le
  · have ha := prevR_ne_lastR r hr
    have := avg_flag_coord2_eq j (prevR r hr)
      (fun y ↦ trialRate (M iq.1).P (dataJ M y iq.1) iq.2.1 iq.2.2 -
        (bl (M j) (y j) r.1.1).getD r.1.2.val 0) fun y x ↦ by
        have hb := bl_updateJ M ha y j j x r.1.1
        rw [update_self'] at hb
        simp only [dataJ, lab_updateJ M ha y j iq.1 x, update_self', hb]
    refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
    simp only [xpJ]
    rw [xp_prev (M j) r hr, eq_sub_iff_add_eq]

/-- **No structural row of any user enters at a trial rate**, except for `R N / |X|`. -/
theorem avg_kHitJ_le :
    avg (fun y : Fin n → Round → X ↦ flag (KHitJ M y)) ≤
      (n * #trials : ℕ) * (Fintype.card (Fin n × Round) * (Fintype.card X : ℝ≥0∞)⁻¹) := by
  have hS : #((univ : Finset (Fin n)) ×ˢ trials) = n * #trials := by
    rw [card_product, card_univ, Fintype.card_fin]
  let Q : Fin n × (OtsKey × ℕ) → Fin n × Round → (Fin n → Round → X) → Prop :=
    fun iq u y ↦ xpJ M y u = trialRate (M iq.1).P (dataJ M y iq.1) iq.2.1 iq.2.2
  have hpair : ∀ iq ∈ (univ : Finset (Fin n)) ×ˢ trials, ∀ u : Fin n × Round,
      avg (fun y : Fin n → Round → X ↦ flag (Q iq u y)) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    intro iq _ u
    exact avg_kHitJ_pair M iq u
  have e := avg_flag_exists2_le _ Q hpair
  rw [hS] at e
  exact e

/-! ## The static rows of the joint forest -/

/-- The entering rate of a static row: a structural round or a trial of user `i`. -/
def xF (y : Fin n → Round → X) (u : Fin n × SkeletonMixed.Idx) : X :=
  SkeletonMixed.xIn (M u.1) (y u.1) u.2

theorem xF_inl (y : Fin n → Round → X) (i : Fin n) (r : Round) :
    xF M y (i, .inl r) = xpJ M y (i, r) := rfl

theorem xF_inr (y : Fin n → Round → X) (i : Fin n) (q : ↥(trials : Finset (OtsKey × ℕ))) :
    xF M y (i, .inr q) = trialRate (M i).P (dataJ M y i) q.val.1 q.val.2 := rfl

/-- **Injective static entering rates** off the two collision events. -/
theorem xF_inj (hP : Function.Injective fun i ↦ (M i).P) {y : Fin n → Round → X}
    (hA : Function.Injective (xpJ M y)) (hK : ¬KHitJ M y) : Function.Injective (xF M y) := by
  have hk (i j : Fin n) (q : ↥(trials : Finset (OtsKey × ℕ))) (r : Round)
      (h : xF M y (j, .inl r) = xF M y (i, .inr q)) : False :=
    hK ⟨(i, q.val), mem_product.2 ⟨mem_univ _, q.2⟩, (j, r), h⟩
  rintro ⟨i, r | q⟩ ⟨j, r' | q'⟩ h
  · have e := hA (show xpJ M y (i, r) = xpJ M y (j, r') from h)
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, congrArg _ e.2⟩
  · exact (hk j i q' r h).elim
  · exact (hk i j q r' h.symm).elim
  · rw [xF_inr, xF_inr] at h
    obtain rfl : i = j := hP (trialRate_P_eq h)
    obtain ⟨h1, h2⟩ := trialRate_inj _ _ (mem_trials.1 q.2).2 (mem_trials.1 q'.2).2 h
    exact congrArg (Prod.mk i) (congrArg _ (Subtype.ext (Prod.ext h1 h2)))

/-- **The static entering rates of the joint forest** fail to be injective for at most
`(R² + R N) / |X|`. -/
theorem avg_xF_not_injective (hP : Function.Injective fun i ↦ (M i).P) :
    avg (fun y : Fin n → Round → X ↦ flag (¬Function.Injective (xF M y))) ≤
      (Fintype.card (Fin n × Round) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
      (n * #trials : ℕ) * (Fintype.card (Fin n × Round) * (Fintype.card X : ℝ≥0∞)⁻¹) := by
  refine le_trans (avg_mono fun y ↦ ?_) ((avg_add _ _).trans_le
    (add_le_add (avg_xpJ_not_injective M hP) (avg_kHitJ_le M)))
  by_cases hA : Function.Injective (xpJ M y)
  · by_cases hK : KHitJ M y
    · rw [flag_true hK]
      exact (Load.flag_le_one _).trans le_add_self
    · rw [flag_false (not_not.2 (xF_inj M hP hA hK))]
      exact zero_le
  · rw [flag_true hA]
    exact (Load.flag_le_one _).trans le_self_add

/-! ## `k` at the structural rates of all users -/

variable (π : Equiv.Perm (X × Z)) (k' : X → Z) (y : Fin n → Round → X)

/-- **`k` at the structural entering rates of all users as one masked table**: the capacities
entering `π`, ranked by block index (dependencies stay inside each user). -/
noncomputable def ktableJ : MaskTable (Fin n × Round) X Z where
  cell u _ := xpJ M y u
  off u c := zpOf (M u.1) π k' (y u.1) u.2 fun r ↦ c (u.1, r)
  pre u v := rk u.2 < rk v.2
  wf := (measure fun u : Fin n × Round ↦ rk u.2).wf
  dep u c c' h := by
    refine ⟨rfl, ?_⟩
    unfold zpOf
    split_ifs with h0
    · rfl
    · dsimp only
      rw [h (u.1, prevR u.2 h0) (by simp only [rk, prevR]; omega)]

/-- Per user, the joint `k` table is the scalar one. -/
theorem ktableJ_tab (k : X → Z) (u : Fin n × Round) :
    (ktableJ M π k' y).tab k u = (ktable (M u.1) π k' (y u.1)).tab k u.2 := by
  have e : (ktableJ M π k' y).tab k = fun u ↦ (ktable (M u.1) π k' (y u.1)).tab k u.2 :=
    MaskTable.tab_unique fun u ↦ ((ktable (M u.1) π k' (y u.1)).tab_eq k u.2).symm
  rw [e]

theorem ktableJ_inj (hA : Function.Injective (xpJ M y)) (c : Fin n × Round → Z) :
    (ktableJ M π k' y).Inj c := hA

end scheme

/-! ## The private material of `n` users -/

open Spec Private in
/-- The structural material of every user. -/
noncomputable def mats (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table) :
    Fin n → @Mat p.params :=
  fun i ↦ Core.material p (A i) (T i)

open Spec Private in
/-- **Injective public words give injective public parameters.** -/
theorem mats_P_inj (p : Profile) {n : ℕ} {A : Fin n → Word} (T : Fin n → Table)
    (hA : Function.Injective A) : Function.Injective fun i ↦ @Mat.P p.params (mats p A T i) := by
  let _ := p.params
  intro i j h
  have e := (StaticWave.GraphSigner.par_bytes p (A i) (T i)).symm.trans
    ((congrArg (bytesLE hashBytes) h).trans (StaticWave.GraphSigner.par_bytes p (A j) (T j)))
  exact hA (Vector.toList_inj.mp e)

end leanSphincs.QuantumGame.Multi.Qrpm
