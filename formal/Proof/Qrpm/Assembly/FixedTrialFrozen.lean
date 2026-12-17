module

public import Proof.Qrpm.Assembly.FixedTrialInj
public import Proof.Qrpm.Assembly.Freeze
public import Proof.Qrpm.Assembly.GraphSurrogate
public import Proof.Qrpm.Assembly.MaskCost

@[expose] public section

/-!
# The honest WOTS+C commitment in the frozen graph (runtime 1)

Runtime 1 runs the honest algorithms against `overwrite (frozen M π y f) t`: fresh uniform
`t = (H, T, T')` with the frozen rows of `f` (the `k` rows at the entering rates `xp M y r`, the
`k'` rows at the round rates `(midAt M π y f r).1`) and the installed `h` cells (the caps
`capAt M π y f r`) of all structural rounds hardwired (`ow_k`, `ow_k'`, `ow_h`: off those cells the
actual functions are `t`'s).

A trial reads `k` at its rate `x`, `k'` at `ξ = (π (x, k x)).1` and `h` at its cap. The three
exceptional overlaps:

1. **`KHit`**: a trial rate is a frozen `k` row. First rounds never (`xp_ne_trialRate`); a later
   round's rate is the previous (non-label) output plus a block, uniform given the labels, so over
   uniform coordinates `y` this costs `#trials · R / |X|` (`avg_kHit_le`), for any public parameter
   and data that are functions of the labels `lab M y` (e.g. `publicData (lab M y)`).
2. **`K'Hit`**: a trial's `ξ` (at `k = T`) is a frozen `k'` row: at most `#trials · R · G / |Z|`
   over `T` for `PermGood π G` (`avg_k'Hit_le`, via the rate counts).
3. **`HHit`**: a trial's cap (at `T, T'`) is a frozen cap: at most `#trials · R / |Z|` over `T'`
   for every `T` (`avg_hHit_le`). No injectivity of the `ξ`: equal `ξ` share a `T'` cell but the
   union is per trial.

Off the three, the actual table agrees on the trials with `keccakAt π T T' H`
(`agreeTrials_frozen`), whose failure is at most `2^-412 + 2^-74` over `(T', H)`
(`avg_not_committed_keys_le74`). For fixed `(M, π, y, f)` (`avg_frozen_not_committed_le`):
`flag KHit + #trials·R·18/|Z| + #trials·R/|Z| + 2^-412 + 2^-74`; averaged over `y`
(`avg_y_frozen_not_committed_le`, per profile `avg_y_frozen_not_committed_profile`, also for the
private game's table at bases): **at most `2^-73`**.
-/

namespace leanSphincs.QuantumGame.Qrpm.FixedTrial

open Finset ENNReal
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Completeness TargetSum leanSphincs.Quantum.Selection StaticWave.GraphSigner Paths Stopped
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

/-! ### Averages -/

/-- **A double union**: over `a ∈ S` and every `b`. -/
theorem avg_flag_exists2_le {Θ A B : Type} [Fintype Θ] [Nonempty Θ] [Fintype B] (S : Finset A)
    (Q : A → B → Θ → Prop) {δ : ℝ≥0∞} (h : ∀ a ∈ S, ∀ b, avg (fun t ↦ flag (Q a b t)) ≤ δ) :
    avg (fun t ↦ flag (∃ a ∈ S, ∃ b, Q a b t)) ≤ #S * (Fintype.card B * δ) := by
  have hb : ∀ a, avg (fun t ↦ flag (a ∈ S ∧ ∃ b ∈ (univ : Finset B).toList, Q a b t)) ≤
      Fintype.card B * δ := by
    intro a
    by_cases ha : a ∈ S
    · refine (avg_mono fun t ↦ flag_mono fun h ↦ h.2).trans ?_
      refine (avg_flag_list _ (Q a) (h a ha)).trans_eq ?_
      rw [length_toList, card_univ]
    · exact (avg_le fun t ↦ (flag_false fun h ↦ ha h.1).le).trans zero_le
  calc avg (fun t ↦ flag (∃ a ∈ S, ∃ b, Q a b t))
      ≤ avg (fun t ↦ flag (∃ a ∈ S.toList, a ∈ S ∧ ∃ b ∈ (univ : Finset B).toList, Q a b t)) :=
        avg_mono fun t ↦ flag_mono fun ⟨a, ha, b, hq⟩ ↦
          ⟨a, mem_toList.2 ha, ha, b, mem_toList.2 (mem_univ b), hq⟩
    _ ≤ S.toList.length * (Fintype.card B * δ) := avg_flag_list _ _ hb
    _ = _ := by rw [length_toList]

theorem flag_or_le (A B : Prop) : flag (A ∨ B) ≤ flag A + flag B := by
  by_cases h : A
  · simp [h]
  · simp [h]

/-- The average over `t = (H, T, T')` in the order `T`, `T'`, `H`. -/
theorem avg_spongeKeys (g : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞) :
    avg (fun t : SpongeKeys X Z ↦ g t.2.1 t.2.2 t.1) =
      avg fun T : X → Z ↦ avg fun T' : X → Z ↦ avg fun H : Z → X ↦ g T T' H := by
  rw [avg_prod]
  rw [avg_congr fun H : Z → X ↦ avg_prod (fun kk : (X → Z) × (X → Z) ↦ g kk.1 kk.2 H)]
  rw [avg_comm]
  exact avg_congr fun T ↦ avg_comm _

/-- `a ≤ 2^m` gives `a / 2^(m + n) ≤ 2^-n`. -/
theorem natCast_mul_inv_le {a m n N : ℕ} (ha : a ≤ 2 ^ m) (hN : m + n ≤ N) :
    (a : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ N)⁻¹ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ :=
  (mul_le_mul' (by exact_mod_cast ha) (ENNReal.inv_le_inv.2
    (pow_le_pow_right₀ (by norm_num) hN))).trans_eq (Load.two_pow_mul_inv m n)

/-! ### One cell of a fresh key -/

/-- **`K'` overlap of one trial and one row**: at most `G / |Z|` over the fresh `k` cell. -/
theorem avg_xi_hit_le {π : Equiv.Perm (X × Z)} {G : ℕ} (hπ : PermGood π G) (x ξ0 : X) :
    avg (fun T : X → Z ↦ flag ((π (x, T x)).1 = ξ0)) ≤ (G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  rw [GraphSurrogate.avg_comp_eval x (fun z ↦ flag ((π (x, z)).1 = ξ0)), avg_flag_eq_card,
    mul_comm]
  exact mul_le_mul' (by exact_mod_cast hπ.rate x ξ0) le_rfl

/-- **`H` overlap of one trial and one cap**: at most `1 / |Z|` over the fresh `k'` cell. -/
theorem avg_cap_hit_le (z0 c0 : Z) (ξ : X) :
    avg (fun T' : X → Z ↦ flag (z0 + T' ξ = c0)) ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  rw [GraphSurrogate.avg_comp_eval ξ (fun w ↦ flag (z0 + w = c0))]
  exact Qrom.avg_flag_le_inv_card _ fun w w' h h' ↦ add_left_cancel (h.trans h'.symm)

/-! ### The frozen cells -/

theorem lookup_map_none {D Y : Type} [DecidableEq D] (g : D → Y) {d : D} :
    ∀ {S : List D}, d ∉ S → List.lookup d (S.map fun e ↦ (e, g e)) = none
  | [], _ => rfl
  | e :: S, h => by
    have hne : d ≠ e := fun h' ↦ h (h' ▸ List.mem_cons_self)
    have hS : d ∉ S := fun h' ↦ h (List.mem_cons_of_mem _ h')
    have hb : (d == e) = false := beq_false_of_ne hne
    simp only [List.map_cons, List.lookup, hb]
    exact lookup_map_none g hS

section frozen

variable [Params] (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)

theorem frozen_k_none {x : X} (hx : ∀ r, xp M y r ≠ x) : (frozen M π y f).2.1 x = none := by
  simp only [frozen, stored, rows, expose]
  exact lookup_map_none f (by simp [ports, hx])

theorem frozen_k'_none {x : X} (hx : ∀ r, (midAt M π y f r).1 ≠ x) :
    (frozen M π y f).2.2 x = none := by
  simp only [frozen, stored, rows, expose]
  exact lookup_map_none f (by simp [ports, hx])

theorem frozen_h_none {z : Z} (hz : ∀ r, capAt M π y f r ≠ z) : (frozen M π y f).1 z = none := by
  show installed (capAt M π y f) (fun r ↦ y r - (midAt M π y f r).1) z = none
  unfold installed
  split
  · rename_i h
    obtain ⟨_, hr⟩ := h
    exact absurd hr (hz _)
  · rfl

/-- Off the frozen `k` rows the actual `k` is the fresh one. -/
theorem ow_k (t : SpongeKeys X Z) {x : X} (hx : ∀ r, xp M y r ≠ x) :
    (overwrite (frozen M π y f) t).2.1 x = t.2.1 x := by
  show ((frozen M π y f).2.1 x).getD (t.2.1 x) = _
  rw [frozen_k_none M π y f hx]
  rfl

theorem ow_k' (t : SpongeKeys X Z) {x : X} (hx : ∀ r, (midAt M π y f r).1 ≠ x) :
    (overwrite (frozen M π y f) t).2.2 x = t.2.2 x := by
  show ((frozen M π y f).2.2 x).getD (t.2.2 x) = _
  rw [frozen_k'_none M π y f hx]
  rfl

theorem ow_h (t : SpongeKeys X Z) {z : Z} (hz : ∀ r, capAt M π y f r ≠ z) :
    (overwrite (frozen M π y f) t).1 z = t.1 z := by
  show ((frozen M π y f).1 z).getD (t.1 z) = _
  rw [frozen_h_none M π y f hz]
  rfl

/-! ### The overlaps -/

variable (P : PublicParameter) (data : PublicData)

/-- A trial rate is a frozen `k` row. -/
def KHit : Prop := ∃ q ∈ trials, ∃ r : Round, xp M y r = trialRate P data q.1 q.2

/-- A trial's `ξ` at the fresh `k` is a frozen `k'` row. -/
def K'Hit (T : X → Z) : Prop :=
  ∃ q ∈ trials, ∃ r : Round, trialXi P data π T q.1 q.2 = (midAt M π y f r).1

/-- A trial's cap at the fresh keys is a frozen cap. -/
def HHit (T T' : X → Z) : Prop :=
  ∃ q ∈ trials, ∃ r : Round, trialCap P data π T T' q.1 q.2 = capAt M π y f r

/-- The actual Keccak-256 table of runtime 1. -/
noncomputable def frozenTable (t : SpongeKeys X Z) : QueryImpl HashSpec Id :=
  keccakAt π (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
    (overwrite (frozen M π y f) t).1

theorem frozenTable_eq (t : SpongeKeys X Z) :
    frozenTable M π y f t = Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π)) :=
  rfl

variable {P data} in
theorem trialXi_congr {k₁ k₂ : X → Z} {key : OtsKey} {c : ℕ}
    (h : k₁ (trialRate P data key c) = k₂ (trialRate P data key c)) :
    trialXi P data π k₁ key c = trialXi P data π k₂ key c := by
  rw [trialXi_eq, trialXi_eq, h]

variable {P data} in
theorem trialCap_congr {k₁ k₂ k₁' k₂' : X → Z} {key : OtsKey} {c : ℕ}
    (h : k₁ (trialRate P data key c) = k₂ (trialRate P data key c))
    (h' : k₁' (trialXi P data π k₂ key c) = k₂' (trialXi P data π k₂ key c)) :
    trialCap P data π k₁ k₁' key c = trialCap P data π k₂ k₂' key c := by
  rw [trialCap_eq, trialCap_eq, trialXi_congr π h, h, h']

theorem mem_trials {q : OtsKey × ℕ} : q ∈ trials ↔ q.1 ∈ activeKeys ∧ q.2 < selectionCutoff := by
  rw [trials, mem_product, mem_range]

/-- **Off the overlaps the actual table is `keccakAt π T T' H` on the trials.** -/
theorem agreeTrials_frozen (t : SpongeKeys X Z) (h1 : ¬KHit M y P data)
    (h2 : ¬K'Hit M π y f P data t.2.1) (h3 : ¬HHit M π y f P data t.2.1 t.2.2) :
    AgreeTrials P data (frozenTable M π y f t) (keccakAt π t.2.1 t.2.2 t.1) := by
  intro i hi l c hc
  have hq : (keyAt i l, c) ∈ trials := (mem_trials).2 ⟨keyAt_mem_activeKeys hi l, hc⟩
  have hk := ow_k M π y f t fun r e ↦ h1 ⟨_, hq, r, e⟩
  have hk' := ow_k' M π y f t (x := trialXi P data π t.2.1 (keyAt i l) c)
    fun r e ↦ h2 ⟨_, hq, r, e.symm⟩
  have hh := ow_h M π y f t (z := trialCap P data π t.2.1 t.2.2 (keyAt i l) c)
    fun r e ↦ h3 ⟨_, hq, r, e.symm⟩
  show keccakAt π _ _ _ (keyTrial P data (keyAt i l) c) =
    keccakAt π _ _ _ (keyTrial P data (keyAt i l) c)
  rw [keccakAt_keyTrial, keccakAt_keyTrial, trialXi_congr π hk, trialCap_congr π hk hk', hh]

/-- Pointwise: a failure of the actual table is an overlap or a failure of `keccakAt π T T' H`. -/
theorem flag_frozen_le (t : SpongeKeys X Z) :
    flag (¬Committed P data (frozenTable M π y f t)) ≤
      flag (KHit M y P data) + (flag (K'Hit M π y f P data t.2.1) +
        (flag (HHit M π y f P data t.2.1 t.2.2) +
          flag (¬Committed P data (keccakAt π t.2.1 t.2.2 t.1)))) := by
  refine (flag_mono fun hn ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add le_rfl
    ((flag_or_le _ _).trans (add_le_add le_rfl (flag_or_le _ _)))))
  by_cases h1 : KHit M y P data
  · exact Or.inl h1
  by_cases h2 : K'Hit M π y f P data t.2.1
  · exact Or.inr (Or.inl h2)
  by_cases h3 : HHit M π y f P data t.2.1 t.2.2
  · exact Or.inr (Or.inr (Or.inl h3))
  exact Or.inr (Or.inr (Or.inr fun hc ↦
    hn ((committed_congr P data (agreeTrials_frozen M π y f P data t h1 h2 h3)).2 hc)))

/-! ### The overlap bounds -/

variable {M π y f P data}

theorem avg_k'Hit_le {G : ℕ} (hπ : PermGood π G) :
    avg (fun T : X → Z ↦ flag (K'Hit M π y f P data T)) ≤
      #trials * (Fintype.card Round * ((G : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹)) :=
  avg_flag_exists2_le trials (fun q r T ↦ trialXi P data π T q.1 q.2 = (midAt M π y f r).1)
    fun q _ r ↦ (avg_congr fun T ↦ by rw [trialXi_eq]).trans_le
      (avg_xi_hit_le hπ (trialRate P data q.1 q.2) _)

theorem avg_hHit_le (T : X → Z) :
    avg (fun T' : X → Z ↦ flag (HHit M π y f P data T T')) ≤
      #trials * (Fintype.card Round * (Fintype.card Z : ℝ≥0∞)⁻¹) :=
  avg_flag_exists2_le trials (fun q r T' ↦ trialCap P data π T T' q.1 q.2 = capAt M π y f r)
    fun q _ _ ↦ avg_cap_hit_le (trialZ P data π T q.1 q.2) _ (trialXi P data π T q.1 q.2)

variable (M) in
/-- **`K` overlap averaged over the coordinates**, for any parameter and data read off the labels. -/
theorem avg_kHit_le (P' : (Round → X) → PublicParameter) (D : (Round → X) → PublicData)
    (hP : ∀ y y', lab M y = lab M y' → P' y = P' y')
    (hD : ∀ y y', lab M y = lab M y' → D y = D y') :
    avg (fun y : Round → X ↦ flag (KHit M y (P' y) (D y))) ≤
      #trials * (Fintype.card Round * (Fintype.card X : ℝ≥0∞)⁻¹) := by
  refine avg_flag_exists2_le trials (fun q r y ↦ xp M y r = trialRate (P' y) (D y) q.1 q.2)
    fun q _ r ↦ ?_
  by_cases hr : r.1.2.val = 0
  · exact (avg_le fun y ↦
      (flag_false (xp_ne_trialRate (P' y) (D y) M y hr q.1 q.2)).le).trans zero_le
  · have ha := prevR_ne_lastR r hr
    have := avg_flag_coord_eq (prevR r hr)
      (fun y ↦ trialRate (P' y) (D y) q.1 q.2 - (bl M y r.1.1).getD r.1.2.val 0) fun y x ↦ by
        have hl := lab_update M ha y x
        simp only [hP _ _ hl, hD _ _ hl, bl_update M ha]
    refine le_of_eq (Eq.trans (avg_congr fun y ↦ congrArg flag (propext ?_)) this)
    rw [xp_prev M r hr, eq_sub_iff_add_eq]

/-! ### The commitment of `keccakAt π T T' H` at `2^-74` -/

/-- `2^31` keys at the per-key budget cost at most `2^-74`. -/
theorem budget_le74 {n : ℕ} (hn : n ≤ 2 ^ 31) :
    (n : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
      ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ≤
      ((2 : ℝ≥0∞) ^ 74)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 31 := by exact_mod_cast hn
  calc (n : ℝ≥0∞) * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
        ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)
      ≤ 2 ^ 31 * (((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
          ((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        mul_le_mul' hn' le_rfl
    _ = 2 ^ 31 * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff +
          2 ^ 31 * (((selectionCutoff * selectionCutoff : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) :=
        mul_add _ _ _
    _ ≤ ((2 : ℝ≥0∞) ^ 75)⁻¹ + ((2 : ℝ≥0∞) ^ 75)⁻¹ := add_le_add rate_le pair_budget_le
    _ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 74))⁻¹ := by rw [pow_one, two_mul]
    _ = ((2 : ℝ≥0∞) ^ 74)⁻¹ := Load.two_pow_mul_inv 1 74

/-- Over `(k', h)` for fixed `π`, `k`: at most `2^-412 + 2^-74`. -/
theorem avg_not_committed_keys_le74 (hkeys : keyBound ≤ 2 ^ 31) (k : X → Z) :
    avg (fun k' : X → Z ↦ avg fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h))) ≤
      ((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹ := by
  calc avg (fun k' : X → Z ↦ avg fun h : Z → X ↦ flag (¬Committed P data (keccakAt π k k' h)))
      ≤ avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k') + ((2 : ℝ≥0∞) ^ 74)⁻¹) := by
        refine avg_mono fun k' ↦ ?_
        by_cases hinj : CapInj P data π k k'
        · exact ((avg_not_committed_le_budget hinj).trans
            (budget_le74 (card_activeKeys_le.trans hkeys))).trans le_add_self
        · rw [flag_true hinj]
          exact (avg_le fun h ↦ (flag_mono fun _ ↦ trivial).trans_eq (flag_true trivial)).trans
            le_self_add
    _ = avg (fun k' : X → Z ↦ flag (¬CapInj P data π k k')) + ((2 : ℝ≥0∞) ^ 74)⁻¹ := by
        rw [avg_add, avg_const]
    _ ≤ ((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹ :=
        add_le_add (avg_not_capInj_le hkeys) le_rfl

/-! ### The frozen bound -/

/-- The overlap budget of a fixed world, without `K`. -/
noncomputable def frozenSlack : ℝ≥0∞ :=
  #trials * (Fintype.card Round * ((18 : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹)) +
    (#trials * (Fintype.card Round * (Fintype.card Z : ℝ≥0∞)⁻¹) +
      (((2 : ℝ≥0∞) ^ 412)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹))

/-- **For a fixed world** `(M, π, y, f)` with `PermGood π 18`: the actual table of runtime 1 fails
committedness for at most `flag KHit + frozenSlack` of the fresh `t`. -/
theorem avg_frozen_not_committed_le (hπ : PermGood π 18) (hkeys : keyBound ≤ 2 ^ 31) :
    avg (fun t : SpongeKeys X Z ↦ flag (¬Committed P data (frozenTable M π y f t))) ≤
      flag (KHit M y P data) + frozenSlack := by
  refine (avg_mono (flag_frozen_le M π y f P data)).trans ?_
  rw [avg_add, avg_const, avg_add, avg_add]
  refine add_le_add le_rfl (add_le_add ?_ (add_le_add ?_ ?_))
  · refine ((avg_spongeKeys fun T _ _ ↦ flag (K'Hit M π y f P data T)).trans ?_).trans_le
      (avg_k'Hit_le (M := M) (y := y) (f := f) (P := P) (data := data) hπ)
    exact avg_congr fun T ↦ (avg_congr fun _ ↦ avg_const _).trans (avg_const _)
  · refine ((avg_spongeKeys fun T T' _ ↦ flag (HHit M π y f P data T T')).trans ?_).trans_le
      (avg_le fun T ↦ avg_hHit_le (M := M) (π := π) (y := y) (f := f) (P := P) (data := data) T)
    exact avg_congr fun T ↦ avg_congr fun T' ↦ avg_const _
  · refine ((avg_spongeKeys fun T T' H ↦
      flag (¬Committed P data (keccakAt π T T' H)))).trans_le ?_
    exact avg_le fun T ↦ avg_not_committed_keys_le74 hkeys T

/-- The slack is at most `3 · 2^-76 + 2^-74`. -/
theorem frozenSlack_le (hkeys : keyBound ≤ 2 ^ 31) (hR : Fintype.card Round ≤ 2 ^ 76) :
    frozenSlack ≤ ((2 : ℝ≥0∞) ^ 76)⁻¹ + (((2 : ℝ≥0∞) ^ 76)⁻¹ +
      (((2 : ℝ≥0∞) ^ 76)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹)) := by
  have ht := card_trials_le hkeys
  have hZ : (Fintype.card Z : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 512 := by
    rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ le_rfl))
  · have e : (#trials : ℝ≥0∞) * (Fintype.card Round * ((18 : ℕ) * (Fintype.card Z : ℝ≥0∞)⁻¹)) =
        ((#trials * Fintype.card Round * 18 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
      rw [hZ]
      push_cast
      ring
    rw [e]
    refine natCast_mul_inv_le (m := 131) ?_ (by norm_num)
    calc #trials * Fintype.card Round * 18 ≤ 2 ^ 50 * 2 ^ 76 * 2 ^ 5 :=
          Nat.mul_le_mul (Nat.mul_le_mul ht hR) (by norm_num)
      _ = 2 ^ 131 := by rw [← pow_add, ← pow_add]
  · have e : (#trials : ℝ≥0∞) * (Fintype.card Round * (Fintype.card Z : ℝ≥0∞)⁻¹) =
        ((#trials * Fintype.card Round : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 512)⁻¹ := by
      rw [hZ]
      push_cast
      ring
    rw [e]
    refine natCast_mul_inv_le (m := 126) ?_ (by norm_num)
    calc #trials * Fintype.card Round ≤ 2 ^ 50 * 2 ^ 76 := Nat.mul_le_mul ht hR
      _ = 2 ^ 126 := by rw [← pow_add]
  · exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))

variable (M π f) in
/-- **Averaged over the coordinates**: for `PermGood π 18`, any `f`, and a public parameter and
data read off the labels, the actual table of runtime 1 fails committedness for at most `2^-73` of
`(y, t)`. -/
theorem avg_y_frozen_not_committed_le (hπ : PermGood π 18) (hkeys : keyBound ≤ 2 ^ 31)
    (hR : Fintype.card Round ≤ 2 ^ 76) (P' : (Round → X) → PublicParameter)
    (D : (Round → X) → PublicData) (hP : ∀ y y', lab M y = lab M y' → P' y = P' y')
    (hD : ∀ y y', lab M y = lab M y' → D y = D y') :
    avg (fun y : Round → X ↦ avg fun t : SpongeKeys X Z ↦
      flag (¬Committed (P' y) (D y) (frozenTable M π y f t))) ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  have hK : avg (fun y : Round → X ↦ flag (KHit M y (P' y) (D y))) ≤ ((2 : ℝ≥0∞) ^ 76)⁻¹ := by
    refine (avg_kHit_le M P' D hP hD).trans ?_
    have hX : (Fintype.card X : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 1088 := by
      rw [Load.card_rate, Nat.cast_pow, Nat.cast_ofNat]
    have e : (#trials : ℝ≥0∞) * (Fintype.card Round * (Fintype.card X : ℝ≥0∞)⁻¹) =
        ((#trials * Fintype.card Round : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ := by
      rw [hX]
      push_cast
      ring
    rw [e]
    refine natCast_mul_inv_le (m := 126) ?_ (by norm_num)
    calc #trials * Fintype.card Round ≤ 2 ^ 50 * 2 ^ 76 := Nat.mul_le_mul (card_trials_le hkeys) hR
      _ = 2 ^ 126 := by rw [← pow_add]
  calc avg (fun y : Round → X ↦ avg fun t : SpongeKeys X Z ↦
        flag (¬Committed (P' y) (D y) (frozenTable M π y f t)))
      ≤ avg (fun y : Round → X ↦ flag (KHit M y (P' y) (D y)) + frozenSlack) :=
        avg_mono fun y ↦ avg_frozen_not_committed_le hπ hkeys
    _ = avg (fun y : Round → X ↦ flag (KHit M y (P' y) (D y))) + frozenSlack := by
        rw [avg_add, avg_const]
    _ ≤ ((2 : ℝ≥0∞) ^ 76)⁻¹ + (((2 : ℝ≥0∞) ^ 76)⁻¹ + (((2 : ℝ≥0∞) ^ 76)⁻¹ +
          (((2 : ℝ≥0∞) ^ 76)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹))) :=
        add_le_add hK (frozenSlack_le hkeys hR)
    _ = 2 ^ 2 * ((2 : ℝ≥0∞) ^ (2 + 74))⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹ := by ring
    _ = ((2 : ℝ≥0∞) ^ 74)⁻¹ + ((2 : ℝ≥0∞) ^ 74)⁻¹ := by rw [Load.two_pow_mul_inv 2 74]
    _ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 73))⁻¹ := by rw [pow_one, two_mul]
    _ = ((2 : ℝ≥0∞) ^ 73)⁻¹ := Load.two_pow_mul_inv 1 73

end frozen

/-- **Per profile, for the graph's public data**, also for the private game's Keccak-256 at bases:
at most `2^-73` over `(y, t)`. -/
theorem avg_y_frozen_not_committed_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (M : Mat) (π : Equiv.Perm (X × Z)) (f : JointKey), PermGood π 18 → ∀ R : Private.Bases,
      avg (fun y : Round → X ↦ avg fun t : SpongeKeys X Z ↦
        flag (¬Committed M.P (GraphView.publicData (lab M y))
          (StaticWave.Wots.keccakTable (Private.withBases
            (publicH (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))) R)))) ≤
        ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  letI := p.params
  fun M π f hπ R ↦ by
    refine le_of_eq_of_le (avg_congr fun y ↦ avg_congr fun t ↦ congrArg flag (propext
      (not_congr (committed_congr _ _ (agreeTrials_withBases _ _ π
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (overwrite (frozen M π y f) t).1 R))))) ?_
    exact avg_y_frozen_not_committed_le M π f hπ (keyBound_profile_le p) (Load.round_count p)
      (fun _ ↦ M.P) (fun y ↦ GraphView.publicData (lab M y)) (fun _ _ _ ↦ rfl)
      (fun _ _ h ↦ by rw [h])

end leanSphincs.QuantumGame.Qrpm.FixedTrial

end
