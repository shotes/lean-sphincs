module

public import Proof.Qrpm.Assembly.GraphLabels

@[expose] public section

/-!
# The static loads at the actual root

`Loaded.regular` asks for `HStatic18 ∧ SelfLoad36` at the root of the key generated under the
transformed permutation, a root that depends on all coordinates `(h, k, k', π)`. A union over the
`2^160` roots does not bound the failure of `HStatic18` (`2^160 · 2^-128 > 1`). Instead:

* `frozen_le`: for a fixed private sample `w` and any test `G ≤ 1` of the transformed sample, the
  average of `G` is at most the mask failure `2^-358` (`mask_cost`) plus its average on the mask
  `Function.Injective (capAt M π y f)`, at the functions `overwrite (frozen M π y f) t`
  (`A.avg_mask_fn`, `A.avg_flag_not_tab`, `avg_keys`, `freeze_law`, for `A = Paths.table`).
* On this mask the actual root is `rootBytes p y`, a function of the structural outputs `y` alone
  (`GraphLabels.root_material`; `Loaded.perm` and `toKeccak` are the same permutation). The
  irregularity is then a test of the overwritten keys alone at fixed `(π, y)`, and
  `freeze_test_le` bounds its weighted frozen average by the fresh average over `(k, k')`; no
  independence under the mask is asserted. With `y` before the fresh `(π, k, k')`, the fixed-root
  bound `avg_not_hStatic18_selfLoad36_le` applies (`frozen_irregular_le`).
* `irregular_le`: the irregular mass is at most `2^-358 + 2^-128 + 2^-96 + 2^-256 ≤ 2^-79 + 2^-240`.
* `events_le_loaded`, `event_bound`, `bound_of_masked`: the event bound through `Load.loaded` and
  `Load.masked`, the mask of the game reduction paid separately by `mask_cost`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Private Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge Paths Core
  GraphLabels
open scoped ENNReal

local instance : Fintype Sample :=
  instFintypeProd (Word × Table) (SpongeKeys X Z × Equiv.Perm (X × Z))

variable (p : Profile)

/-- The average of a test on the physical mask, at the hardwired functions. -/
noncomputable def frozenAvg (w : Word × Table) (G : Sample → ℝ≥0∞) : ℝ≥0∞ :=
  letI := p.params
  let M := material p w.1 w.2
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
    flag (Function.Injective (capAt M π y f)) *
      avg fun t : SpongeKeys X Z ↦ G (w, overwrite (frozen M π y f) t, π)

/-- **A bounded test through the mask and the frozen table**, for a fixed private sample. -/
theorem frozen_le (w : Word × Table) (G : Sample → ℝ≥0∞) (hG : ∀ θ, G θ ≤ 1) :
    (avg fun z : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ G (w, z)) ≤
      frozenAvg p w G + ((2 : ℝ≥0∞) ^ 358)⁻¹ := by
  let _ := p.params
  let M := material p w.1 w.2
  refine le_trans ?_ (add_le_add le_rfl (mask_cost p M))
  rw [avg_prod, avg_comm]
  unfold frozenAvg maskBad
  dsimp only
  rw [← avg_add]
  refine avg_mono fun π ↦ ?_
  let F := fun t : SpongeKeys X Z ↦ G (w, t, π)
  have he : (avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (Function.Injective (capAt M π y f)) * avg fun t : SpongeKeys X Z ↦
        G (w, overwrite (frozen M π y f) t, π)) =
      avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun y : Round → X ↦
        let A := Paths.table M π k k'
        flag (A.Inj y) * avg fun h ↦ F (A.fillV y h, k, k') := by
    symm
    conv_lhs => enter [1, k]; rw [avg_comm]
    rw [avg_comm]
    refine avg_congr fun y ↦ ?_
    rw [← avg_keys]
    exact freeze_law M π y F
  rw [he]
  change avg F ≤ _
  rw [avg_prod F, avg_comm, avg_prod, ← avg_add]
  refine avg_mono fun k ↦ ?_
  rw [← avg_add]
  refine avg_mono fun k' ↦ ?_
  let A := Paths.table M π k k'
  let g := fun h ↦ F (h, k, k')
  change avg g ≤ (avg fun y ↦ flag (A.Inj y) * avg fun h ↦ g (A.fillV y h)) +
    avg fun y ↦ flag (¬A.Inj y)
  rw [← A.avg_mask_fn, ← A.avg_flag_not_tab, ← avg_add]
  refine avg_mono fun h ↦ ?_
  by_cases hi : A.Inj (A.tab h)
  · simp [hi]
  · rw [flag_false hi, zero_mul, zero_add, flag_true hi]
    exact hG _

/-- **The fixed-root failure on the mask**: at most `2^-128 + 2^-96 + 2^-256`. -/
theorem frozen_irregular_le (w : Word × Table) :
    frozenAvg p w (fun θ ↦ flag (¬regular p θ)) ≤
      ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
  let _ := p.params
  let M := material p w.1 w.2
  have hP : w.1.toList.length = N := by rw [Vector.length_toList]; rfl
  have hR (y : Round → X) : (rootBytes p y).length = N := (bytesLE_length _ _).trans hashBytes_eq
  let g (y : Round → X) (π : Equiv.Perm (X × Z)) (k k' : X → Z) : ℝ≥0∞ :=
    flag (¬(HStatic18 w.1.toList (rootBytes p y) k k' π ∧
      SelfLoad36 w.1.toList (rootBytes p y) k k' π))
  have hpt (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) :
      flag (Function.Injective (capAt M π y f)) *
          avg (fun t : SpongeKeys X Z ↦
            flag (¬regular p (w, overwrite (frozen M π y f) t, π))) =
        flag (Function.Injective (capAt M π y f)) *
          avg fun t : SpongeKeys X Z ↦ let u := overwrite (frozen M π y f) t; g y π u.2.1 u.2.2 := by
    by_cases hf : Function.Injective (capAt M π y f)
    · refine congrArg (flag (Function.Injective (capAt M π y f)) * ·) (avg_congr fun t ↦ ?_)
      have hr : sampledRoot p (w, overwrite (frozen M π y f) t, π) = rootBytes p y :=
        root_material p w.1 w.2 π y hf t
      exact congrArg (fun r ↦ flag (¬(HStatic18 w.1.toList r (overwrite (frozen M π y f) t).2.1
        (overwrite (frozen M π y f) t).2.2 π ∧ SelfLoad36 w.1.toList r
          (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2 π))) hr
    · rw [flag_false hf, zero_mul, zero_mul]
  unfold frozenAvg
  dsimp only
  calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
          flag (Function.Injective (capAt M π y f)) *
            avg fun t : SpongeKeys X Z ↦
              let u := overwrite (frozen M π y f) t; g y π u.2.1 u.2.2) :=
        avg_congr fun π ↦ avg_congr fun y ↦ avg_congr fun f ↦ hpt π y f
    _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦
          avg fun k : X → Z ↦ avg (g y π k)) :=
        avg_mono fun π ↦ avg_mono fun y ↦ freeze_test_le M π y (g y π)
    _ = avg (fun y : Round → X ↦ avg fun k : X → Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg (g y π k)) :=
        (avg_comm _).trans (avg_congr fun y ↦ avg_comm _)
    _ ≤ _ := avg_le fun y ↦ avg_le fun k ↦
        avg_not_hStatic18_selfLoad36_le hP (hR y) k

/-- **The irregular mass**: the mask failure plus the fixed-root failure,
`2^-358 + 2^-128 + 2^-96 + 2^-256 ≤ 2^-79 + 2^-240`. -/
theorem irregular_le :
    avg (fun θ : Sample ↦ flag (¬regular p θ)) ≤ ((2 : ℝ≥0∞)^79)⁻¹ + ((2 : ℝ≥0∞)^240)⁻¹ := by
  have e {a b : ℕ} (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)
  refine le_trans ?_ ((show ((2 : ℝ≥0∞) ^ 82)⁻¹ + (2 ^ 82)⁻¹ + (2 ^ 81)⁻¹ + (2 ^ 80)⁻¹ ≤
    (2 ^ 79)⁻¹ by ennreal_num).trans le_self_add)
  rw [avg_prod]
  exact avg_le fun w ↦ (frozen_le p w (fun θ ↦ flag (¬regular p θ)) fun _ ↦ flag_le_one _).trans
    (add_le_add ((frozen_irregular_le p w).trans (add_le_add (add_le_add (e (by norm_num))
      (e (by norm_num))) (e (by norm_num)))) (e (by norm_num)))

theorem events_le_loaded (a : Adversary Ports) :
    qrpmEvents p a ≤ loaded p a + (((2 : ℝ≥0∞)^79)⁻¹ + ((2 : ℝ≥0∞)^240)⁻¹) := by
  rw [events_eq]
  refine le_trans ?_ (add_le_add le_rfl (irregular_le p))
  rw [loaded, ← avg_add]
  refine avg_mono fun θ ↦ ?_
  by_cases h : regular p θ
  · simp [h]
  simpa only [flag_false h, zero_mul, zero_add, flag_true h] using mass_le p a θ

theorem event_bound (h : ∀ q ≤ 2 ^ 65, ∀ a : Adversary Ports, Bounded a q p.limit →
    loaded p a ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2 ^ 49)⁻¹)) : RpmEventBound p := by
  intro q hq a ha
  refine (events_le_loaded p a).trans ((add_le_add (h q hq a ha) le_rfl).trans ?_)
  unfold Curves.beforeStatic
  rw [add_assoc]
  exact add_le_add le_rfl (by ennreal_num)

/-- After masking, the remaining event estimate may use a completely
independent array of structural rate outputs. -/
theorem bound_of_masked (M : Word × Table → @Mat p.params)
    (h : ∀ q ≤ 2 ^ 65, ∀ a : Adversary Ports, Bounded a q p.limit →
      (avg fun w ↦ masked p a w (M w)) ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2 ^ 50)⁻¹)) :
    RpmEventBound p := by
  apply event_bound
  intro q hq a ha
  refine (loaded_le p a M).trans ((add_le_add (h q hq a ha) (avg_le fun w ↦ mask_cost p (M w))).trans ?_)
  unfold Curves.beforeStatic
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans (add_le_add le_rfl
    (show ((2 : ℝ≥0∞) ^ 358)⁻¹ ≤ (2 ^ 50)⁻¹ by gcongr <;> norm_num)) ?_)
  ennreal_num

end leanSphincs.QuantumGame.Qrpm.Load

end
