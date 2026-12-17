module

public import Proof.Qrpm.Assembly.Monitored
public import Proof.Qrpm.Assembly.EligibleWindow
public import Proof.Qrpm.Assembly.LoadSelf

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

theorem root_length (p : Profile) (y : @Round p.params → X) : (rootBytes p y).length = N := by
  let _ := p.params
  exact (bytesLE_length _ _).trans hashBytes_eq

private theorem inv_two_pow_le {a b : ℕ} (h : b ≤ a) : ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ :=
  ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- The static loads of the structural hardwire and of the message hash. -/
def Good (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)
    (f : Paths.JointKey) : Prop :=
  letI := p.params
  HStatic18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
    SelfLoad36 P.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
    HwLoad2 (material p P T) P.toList π (keys f).1 (keys f).2 y

/-- **The static loads fail for at most `2^-92`** of `(π, y, f)`: `2^-94` for `HwLoad2`, and
`2^-128 + 2^-96 + 2^-256 ≤ 2^-94` for `HStatic18` and `SelfLoad36` at the root `rootBytes p y`,
which is fixed by `y` alone, so the fixed-root bound applies directly. -/
theorem bad_le (p : Profile) (P : Word) (T : Table) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : @Round p.params → X ↦ avg fun f : Paths.JointKey ↦
      flag (¬ Good π p P T y f)) ≤ ((2 : ℝ≥0∞) ^ 92)⁻¹ := by
  let _ := p.params
  have hP : P.toList.length = N := by rw [Vector.length_toList]; rfl
  have hpt (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey) : flag (¬ Good π p P T y f) ≤
      flag (¬HwLoad2 (material p P T) P.toList π (keys f).1 (keys f).2 y) +
        flag (¬(HStatic18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
          SelfLoad36 P.toList (rootBytes p y) (keys f).1 (keys f).2 π)) := by
    refine (flag_mono fun h ↦ ?_).trans (flag_or_le _ _)
    unfold Good at h
    tauto
  have hC : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (¬HwLoad2 (material p P T) P.toList π (keys f).1 (keys f).2 y)) ≤
      ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
    refine le_of_eq_of_le (avg_congr fun π ↦ ?_) (avg_not_hwLoad2_masked_le p (material p P T) hP)
    exact (avg_comm _).trans
      (avg_keys fun k k' ↦ avg fun y : Round → X ↦
        flag (¬HwLoad2 (material p P T) P.toList π k k' y))
  have hA : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (¬(HStatic18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π ∧
        SelfLoad36 P.toList (rootBytes p y) (keys f).1 (keys f).2 π))) ≤
      ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ := by
    refine le_of_eq_of_le (avg_comm _) (avg_le fun y ↦ ?_)
    refine le_of_eq_of_le (avg_congr fun π ↦ avg_keys fun k k' ↦
      flag (¬(HStatic18 P.toList (rootBytes p y) k k' π ∧
        SelfLoad36 P.toList (rootBytes p y) k k' π))) ?_
    exact le_of_eq_of_le (avg_comm _)
      (avg_le fun k ↦ avg_not_hStatic18_selfLoad36_le hP (root_length p y) k)
  have hAB : ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
    calc _ ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 95)⁻¹ :=
          add_le_add (add_le_add (inv_two_pow_le (by norm_num)) le_rfl)
            (inv_two_pow_le (by norm_num))
      _ = ((2 : ℝ≥0∞) ^ 94)⁻¹ := by rw [← two_mul, two_mul_inv_pow, ← two_mul, two_mul_inv_pow]
  refine (avg_mono fun π ↦ avg_mono fun y ↦ avg_mono fun f ↦ hpt π y f).trans ?_
  simp only [avg_add]
  calc _ ≤ ((2 : ℝ≥0∞) ^ 94)⁻¹ + (((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ +
        ((2 : ℝ≥0∞) ^ 256)⁻¹) := add_le_add hC hA
    _ ≤ ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((2 : ℝ≥0∞) ^ 94)⁻¹ := add_le_add le_rfl hAB
    _ = ((2 : ℝ≥0∞) ^ 93)⁻¹ := by rw [← two_mul, two_mul_inv_pow]
    _ ≤ _ := inv_two_pow_le (by norm_num)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
