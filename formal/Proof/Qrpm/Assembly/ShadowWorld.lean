module

public import Proof.Qrpm.Assembly.CutLoad
public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.SingleBound
public import Proof.Qrpm.Assembly.JointCoords
public import Proof.Qrpm.Assembly.MixedTarget
public import Proof.Qrpm.Assembly.FixedTrialStatic
public import Proof.Qrpm.Assembly.SkeletonMixed
public import Proof.Qrpm.Assembly.Sparse
public import Proof.Qrpm.Assembly.MaskCost
public import Proof.Qrpm.Assembly.EventTerms
public import Proof.Qrpm.Support
public import Proof.Qrpm.SwitchCore
public import Proof.Qrom.Assembly.SecretChunks
public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

/-!
# The prepared world of the QRPM shadow

* `Ready π p P T y f`: the static loads (`Good`), `PermGood π 18`, thin columns, the enabled single
  masks, the digest parameter apart from the multi-round address bytes, and injective entering
  rates `xp` and round capacities `capAt`. `ready_bad`: it fails for at most `2^-64` of
  `(P, T, π, y, f)`.
* `Prepared π p P T y f t` (`t = (h, k, k')`): `Ready`, the static trial package `StaticOK` and the
  separated mixed skeleton. `prepared_bad`: it fails for at most `2^-62` of
  `(P, T, π, y, f, k, k', h)`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

/-- **The ready world**. -/
structure Ready (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) : Prop where
  load : Pruning.Good π p P T y f
  perm : PermGood π 18
  thin : Live.Thin π
  enabled : Joint.enabled π p P (world p T y f)
  apart : letI := p.params; MixedTarget.ParamApart (material p P T).P
  xp : letI := p.params; Function.Injective (Paths.xp (material p P T) y)
  cap : letI := p.params; Function.Injective (Paths.capAt (material p P T) π y f)

/-- **The prepared world**: ready, the static trial package and the separated mixed skeleton at
the trial projections `t = (h, k, k')`. -/
structure Prepared (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) : Prop
    extends Ready π p P T y f where
  ok : FixedTrial.StaticOK π p P T y f t.2.1 t.2.2 t.1
  sep : letI := p.params
    Skeleton.Separated (SkeletonMixed.xIn (material p P T) y) SkeletonMixed.prevIn π
      (SkeletonMixed.aIn (material p P T) y π f t.2.1)
      (SkeletonMixed.capIn (material p P T) y π f t.2.1 t.2.2)

private theorem ipow {a b : ℕ} (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- At most `2^76` positions. -/
theorem position_card (p : Profile) : Fintype.card (@Security.Position p.params) ≤ 2 ^ 76 := by
  let _ := p.params
  refine (Fintype.card_le_of_injective (fun s ↦ (⟨(s, ⟨0, by decide⟩), nBlk_pos s⟩ : Round))
    fun s s' h ↦ congrArg (fun r : Round ↦ r.1.1) h).trans (round_count p)

/-- **The digest parameter is apart** from the multi-round address bytes but for
`2^76 · 2^-160 = 2^-84` of the private words. -/
theorem avg_not_apart (p : Profile) (T : Table) :
    avg (fun P : Word ↦ flag (¬letI := p.params; MixedTarget.ParamApart (material p P T).P)) ≤
      ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  let _ := p.params
  have hpt (P : Word) : flag (¬MixedTarget.ParamApart (material p P T).P) ≤
      ∑ s : Security.Position, flag ((tweakBytes s.domain).take 20 = P.toList) := by
    refine (flag_mono fun h ↦ ?_).trans (flag_exists_le_sum _)
    unfold MixedTarget.ParamApart at h
    push Not at h
    obtain ⟨s, -, hs⟩ := h
    exact ⟨s, hs.trans (GraphSigner.par_bytes p P T)⟩
  refine (avg_mono hpt).trans ?_
  rw [Qrpm.avg_finset_sum]
  have hu (s : Security.Position) : avg (fun P : Word ↦ flag ((tweakBytes s.domain).take 20 = P.toList)) ≤
      ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    refine (Qrpm.avg_flag_unique fun P P' h h' ↦ Vector.toList_inj.mp (h.symm.trans h')).trans ?_
    rw [Qrom.Assembly.Chunks.card_word, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ s : Security.Position, avg (fun P : Word ↦ flag ((tweakBytes s.domain).take 20 = P.toList))
      ≤ ∑ _s : Security.Position, ((2 : ℝ≥0∞) ^ 160)⁻¹ := Finset.sum_le_sum fun s _ ↦ hu s
    _ = (Fintype.card Security.Position : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (2 : ℝ≥0∞) ^ 76 * ((2 : ℝ≥0∞) ^ (76 + 84))⁻¹ := by
        gcongr
        exact_mod_cast position_card p
    _ = ((2 : ℝ≥0∞) ^ 84)⁻¹ := Load.two_pow_mul_inv 76 84
    _ ≤ _ := ipow (by norm_num)

/-- `PermGood π 18` fails for at most `2^-777` of the permutations. -/
theorem avg_not_permGood (p : Profile) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬PermGood π 18)) ≤ ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  let _ := p.params
  refine (Event.avg_le_of_permGood_keccak (fun π ↦ flag (¬PermGood π 18))
    (fun _ ↦ (flag_mono fun _ ↦ trivial).trans_eq (flag_true trivial))
    (fun π h ↦ (flag_false (not_not.mpr h)).le)).trans ?_
  rw [add_zero, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  exact ipow (by norm_num)

/-- The round capacities are injective but for `maskBad`. -/
theorem avg_not_cap (p : Profile) (M : @Mat p.params) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : @Round p.params → X ↦ avg fun f : JointKey ↦
      flag (¬letI := p.params; Function.Injective (Paths.capAt M π y f))) ≤
      ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  let _ := p.params
  have he : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (¬Function.Injective (Paths.capAt M π y f))) = maskBad M := by
    unfold maskBad
    refine avg_congr fun π ↦ ?_
    rw [avg_comm]
    exact avg_keys fun k k' ↦ avg fun y : Round → X ↦ flag (¬(Paths.table M π k k').Inj y)
  rw [he]
  exact (mask_cost p M).trans (ipow (by norm_num))

/-- The entering rates are injective but for `R² / |X|`. -/
theorem avg_not_xp (p : Profile) (M : @Mat p.params) :
    avg (fun y : @Round p.params → X ↦ flag (¬letI := p.params; Function.Injective (Paths.xp M y))) ≤
      ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
  let _ := p.params
  have hr : (Fintype.card Round : ℝ≥0∞) ≤ 2 ^ 76 := by exact_mod_cast round_count p
  refine (avg_xp_not_injective M).trans ?_
  rw [card_rate_inv]
  calc (Fintype.card Round : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹
      ≤ (2 ^ 76) ^ 2 * ((2 : ℝ≥0∞) ^ (152 + 936))⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 936)⁻¹ := by rw [← pow_mul]; exact Load.two_pow_mul_inv 152 936
    _ ≤ _ := ipow (by norm_num)

/-- Pointwise: a failed `Ready` is one of seven events. -/
theorem flag_not_ready (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) :
    flag (¬Ready π p P T y f) ≤
      flag (¬Pruning.Good π p P T y f) + (flag (¬PermGood π 18) + (flag (¬Live.Thin π) +
      (flag (¬letI := p.params; Joint.Unique (Joint.param p P) π f) +
      (flag (¬letI := p.params; MixedTarget.ParamApart (material p P T).P) +
      (flag (¬letI := p.params; Function.Injective (Paths.xp (material p P T) y)) +
      flag (¬letI := p.params; Function.Injective (Paths.capAt (material p P T) π y f))))))) := by
  refine (flag_mono fun hn ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add le_rfl
    ((flag_or_le _ _).trans (add_le_add le_rfl ((flag_or_le _ _).trans (add_le_add le_rfl
    ((flag_or_le _ _).trans (add_le_add le_rfl ((flag_or_le _ _).trans (add_le_add le_rfl
    (flag_or_le _ _)))))))))))
  by_contra hc
  simp only [not_or, not_not] at hc
  exact hn ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩

/-- **`Ready` fails for at most `2^-64`** of `(P, T, π, y, f)`. -/
theorem ready_bad (p : Profile) :
    avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : @Round p.params → X ↦
      avg fun f : JointKey ↦ flag (¬Ready π p w.1 w.2 y f)) ≤ ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
  let _ := p.params
  set c := ((2 : ℝ≥0∞) ^ 68)⁻¹
  have hA : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun f : JointKey ↦ flag (¬Pruning.Good π p w.1 w.2 y f)) ≤ c :=
    avg_le fun w ↦ (bad_le p w.1 w.2).trans (ipow (by norm_num))
  have hB : avg (fun _ : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun _ : Round → X ↦
      avg fun _ : JointKey ↦ flag (¬PermGood π 18)) ≤ c := by
    simp only [avg_const]
    exact avg_not_permGood p
  have hC : avg (fun _ : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun _ : Round → X ↦
      avg fun _ : JointKey ↦ flag (¬Live.Thin π)) ≤ c := by
    simp only [avg_const]
    exact Live.avg_not_thin.trans (ipow (by norm_num))
  have hD : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun _ : Round → X ↦
      avg fun f : JointKey ↦ flag (¬Joint.Unique (Joint.param p w.1) π f)) ≤ c := by
    simp only [avg_const]
    refine avg_le fun w ↦ ?_
    rw [avg_comm]
    exact avg_le fun f ↦ Joint.unique_bad p (Joint.param p w.1) f
  have hE : avg (fun w : Word × Table ↦ avg fun _ : Equiv.Perm (X × Z) ↦ avg fun _ : Round → X ↦
      avg fun _ : JointKey ↦ flag (¬MixedTarget.ParamApart (material p w.1 w.2).P)) ≤ c := by
    simp only [avg_const]
    rw [avg_prod, avg_comm]
    exact avg_le fun T ↦ avg_not_apart p T
  have hF : avg (fun w : Word × Table ↦ avg fun _ : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun _ : JointKey ↦ flag (¬Function.Injective (Paths.xp (material p w.1 w.2) y))) ≤ c := by
    simp only [avg_const]
    exact avg_le fun w ↦ avg_not_xp p _
  have hG : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun f : JointKey ↦
        flag (¬Function.Injective (Paths.capAt (material p w.1 w.2) π y f))) ≤ c :=
    avg_le fun w ↦ avg_not_cap p _
  refine (avg_mono fun (w : Word × Table) ↦ avg_mono fun (π : Equiv.Perm (X × Z)) ↦
    avg_mono fun (y : Round → X) ↦ avg_mono fun (f : JointKey) ↦
      flag_not_ready π p w.1 w.2 y f).trans ?_
  simp only [avg_add]
  refine (add_le_add hA (add_le_add hB (add_le_add hC (add_le_add hD (add_le_add hE
    (add_le_add hF hG)))))).trans ?_
  simp only [c]
  ennreal_num

/-- Pointwise: a failed `Prepared` of a ready world fails the static package or the separation. -/
theorem flag_not_prepared (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) (k k' : X → Z) (h : Z → X) :
    flag (¬Prepared π p P T y f (h, k, k')) ≤ flag (¬Ready π p P T y f) +
      (flag (PermGood π 18 ∧
        Load.HCapLoad18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
        ¬FixedTrial.StaticOK π p P T y f k k' h) +
      flag (letI := p.params; Function.Injective (Paths.xp (material p P T) y) ∧
        ¬FixedTrial.KHit (material p P T) y (material p P T).P
          (Security.GraphView.publicData (lab (material p P T) y)) ∧
        ¬Skeleton.Separated (SkeletonMixed.xIn (material p P T) y) SkeletonMixed.prevIn π
          (SkeletonMixed.aIn (material p P T) y π f k)
          (SkeletonMixed.capIn (material p P T) y π f k k'))) := by
  let _ := p.params
  refine (flag_mono fun hn ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add le_rfl
    (flag_or_le _ _)))
  by_cases hr : Ready π p P T y f
  · by_cases ho : FixedTrial.StaticOK π p P T y f k k' h
    · exact Or.inr (Or.inr ⟨hr.xp, ho.1, fun hs ↦ hn ⟨hr, ho, hs⟩⟩)
    · exact Or.inr (Or.inl ⟨hr.perm, hr.load.1.2, ho⟩)
  · exact Or.inl hr

/-- **`Prepared` fails for at most `2^-62`** of `(P, T, π, y, f, k, k', h)`. -/
theorem prepared_bad (p : Profile) :
    avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : @Round p.params → X ↦
      avg fun f : JointKey ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
        flag (¬Prepared π p w.1 w.2 y f (h, k, k'))) ≤ ((2 : ℝ≥0∞) ^ 62)⁻¹ := by
  let _ := p.params
  have h1 : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun f : JointKey ↦ avg fun _ : X → Z ↦ avg fun _ : X → Z ↦ avg fun _ : Z → X ↦
        flag (¬Ready π p w.1 w.2 y f)) ≤ ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
    simp only [avg_const]
    exact ready_bad p
  have h2 : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun f : JointKey ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
        flag (PermGood π 18 ∧
          Load.HCapLoad18 w.1.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
          ¬FixedTrial.StaticOK π p w.1 w.2 y f k k' h)) ≤ ((2 : ℝ≥0∞) ^ 63)⁻¹ :=
    avg_le fun w ↦ FixedTrial.avg_staticOK_profile p w.1 w.2
  have h3 : avg (fun w : Word × Table ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
      avg fun f : JointKey ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun _ : Z → X ↦
        flag (Function.Injective (Paths.xp (material p w.1 w.2) y) ∧
          ¬FixedTrial.KHit (material p w.1 w.2) y (material p w.1 w.2).P
            (Security.GraphView.publicData (lab (material p w.1 w.2) y)) ∧
          ¬Skeleton.Separated (SkeletonMixed.xIn (material p w.1 w.2) y) SkeletonMixed.prevIn π
            (SkeletonMixed.aIn (material p w.1 w.2) y π f k)
            (SkeletonMixed.capIn (material p w.1 w.2) y π f k k'))) ≤
      ((2 : ℝ≥0∞) ^ 300)⁻¹ := by
    simp only [avg_const]
    refine avg_le fun w ↦ ?_
    rw [avg_comm]
    refine avg_le fun y ↦ ?_
    by_cases hc : Function.Injective (Paths.xp (material p w.1 w.2) y) ∧
        ¬FixedTrial.KHit (material p w.1 w.2) y (material p w.1 w.2).P
          (Security.GraphView.publicData (lab (material p w.1 w.2) y))
    · refine (avg_mono fun π ↦ avg_mono fun f ↦ avg_mono fun k ↦ avg_mono fun k' ↦
        flag_mono fun h ↦ h.2.2).trans ?_
      exact SkeletonMixed.avg_not_separated_profile p _ y hc.1 hc.2
    · refine (avg_le fun π ↦ avg_le fun f ↦ avg_le fun k ↦ avg_le fun k' ↦ ?_).trans zero_le
      rw [flag_false fun h ↦ hc ⟨h.1, h.2.1⟩]
  refine (avg_mono fun (w : Word × Table) ↦ avg_mono fun (π : Equiv.Perm (X × Z)) ↦
    avg_mono fun (y : Round → X) ↦ avg_mono fun (f : JointKey) ↦ avg_mono fun (k : X → Z) ↦
      avg_mono fun (k' : X → Z) ↦ avg_mono fun (h : Z → X) ↦
        flag_not_prepared π p w.1 w.2 y f k k' h).trans ?_
  simp only [avg_add]
  refine (add_le_add h1 (add_le_add h2
    (h3.trans (ipow (a := 300) (b := 64) (by norm_num))))).trans ?_
  ennreal_num

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
