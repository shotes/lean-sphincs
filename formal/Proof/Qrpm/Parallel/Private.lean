module

public import Proof.Qrpm.Parallel.Decouple
public import Proof.Qrpm.Assembly.DecouplingCost
public import Proof.Qrpm.Assembly.Verified
public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Curves.Root

@[expose] public section

/-!
# The P1 loss in closed form and the private game at the serial expansion

Each hop has lane densities `δ ≤ 4 / 2^256` and bad masses `β ≤ 4 / 2^256` (the scalar
`shakeHit_le`, `shakeBad_le`, `prfHit_le`, `prfBad_le`). With `s ≤ 2^26` signing requests, a hop
costs `(4 q √P + 2^33) / 2^128` (`hop_le`), both hops `(8 q √P + 2^34) / 2^128` (`loss_le`). The
fixed history terms are exactly the scalar ones at depth zero; only the layer term sees `P`.

Only after both hops is the parallel adversary serialized: at fixed unitaries the private game of
`a` is the scalar private game of `serial P a` (`privateWin_eq`). Hiding the disclosed suffix
commutes with the serialization (`forget_serial`), so the scalar static reduction
`Load.private_le_frozenWin` applies to `serial P (Surrogates.forget p a)`, with
`Bounded (Surrogates.forget p a) q s` retained (`bounded_forget`). The resulting adversary is never
replaced by an arbitrary scalar one, and no scalar depth estimate is used on it.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumBridge QuantumGame.Qrpm StaticWave
open scoped ENNReal

variable {P q : ℕ}

/-- The layer term at a lane density `δ ≤ 4 / 2^256`. -/
theorem layer_le (q P : ℕ) {δ : ℝ≥0∞} (hδ : δ ≤ 4 / 2 ^ 256) :
    2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) ≤
      4 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 128 := by
  have h4 : (4 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, Stopped.Grades.rpow_inv_two_sq]
  calc 2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ)
      ≤ 2 * q * ((P : ℝ≥0∞) * (4 * (2 ^ 256 : ℝ≥0∞)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← div_eq_mul_inv]
        gcongr
    _ = 2 * (2 * q * ((P : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) := by
        rw [mul_left_comm (P : ℝ≥0∞) 4, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), h4]
        ring
    _ = _ := by
        rw [hop_width]
        simp only [div_eq_mul_inv]
        ring

/-- One hop, at the signing limit of either profile. -/
theorem hop_le (p : Profile) (P q : ℕ) {δ β : ℝ≥0∞} (hδ : δ ≤ 4 / 2 ^ 256)
    (hβ : β ≤ 4 / 2 ^ 256) :
    cost P q p.limit δ + β ^ (2⁻¹ : ℝ) ≤
      (4 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 33) / 2 ^ 128 := by
  have e : cost P q p.limit δ + β ^ (2⁻¹ : ℝ) =
      (QuantumGame.Qrpm.cost 0 p.limit δ + β ^ (2⁻¹ : ℝ)) +
        2 * (q : ℝ≥0∞) * ((P : ℝ≥0∞) * δ) ^ (2⁻¹ : ℝ) := by
    simp only [cost, QuantumGame.Qrpm.cost, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    ring
  rw [e]
  refine (add_le_add (QuantumGame.Qrpm.hop_le p 0 hδ hβ) (layer_le q P hδ)).trans_eq ?_
  simp only [Nat.cast_zero, mul_zero, zero_add, div_eq_mul_inv]
  ring

/-- **Both hops in closed form**: `(8 q √P + 2^34) / 2^128`. -/
theorem loss_le (p : Profile) (P q : ℕ) :
    loss P q p.limit ≤ (8 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128 := by
  refine (add_le_add (hop_le p P q prfHit_le prfBad_le)
    (hop_le p P q shakeHit_le shakeBad_le)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

/-- At fixed unitaries the parallel private game is the scalar private game of the serial
expansion, with `P * q` scalar calls. -/
theorem privateWin_eq (p : Profile) (a : Adversary P Ports) :
    privateWin p a = QuantumGame.Qrpm.privateWin p (serial P a) := by
  simp only [privateWin, QuantumGame.Qrpm.privateWin, win_serial]

/-- Hiding the disclosed suffix of the public key commutes with the serial expansion. -/
theorem forget_serial (p : Profile) (a : Adversary P Ports) :
    Surrogates.forget p (serial P a) = serial P (Surrogates.forget p a) :=
  rfl

theorem bounded_forget (p : Profile) {a : Adversary P Ports} {s : ℕ} (ha : Bounded a q s) :
    Bounded (Surrogates.forget p a) q s :=
  Surrogates.bounded_forget p ha

/-- The static remainder after both hops, at the frozen game of the serial expansion `b`. -/
noncomputable def frozenRest (p : Profile) (b : QuantumGame.Adversary Ports) : ℝ≥0∞ :=
  (avg (Load.frozenWin p b) + (2 ^ 358)⁻¹ + (2 ^ 79)⁻¹ + (2 ^ 240)⁻¹) +
    Wots.qrpmWotsLoss p + windowLoss p

/-- **P1 for a parallel adversary.** The public parallel game, at the original permutation,
is bounded in square-root win by the static frozen game of `serial P (Surrogates.forget p a)` and
the explicit loss of both hops. -/
theorem sampledWin_root_le (p : Profile) {a : Adversary P Ports} (ha : Bounded a q p.limit) :
    sampledWin (uniform PermWorld) (fun w ↦ oracle P (rpmAction w.1)) (permHonest p) a ^
        (2⁻¹ : ℝ) ≤
      frozenRest p (serial P (Surrogates.forget p a)) ^ (2⁻¹ : ℝ) +
        (8 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128 := by
  refine (decouple p ha).trans (add_le_add (root_mono ?_) (loss_le p P q))
  rw [privateWin_eq, frozenRest, ← forget_serial]
  exact Load.private_le_frozenWin p (serial P a)

theorem sampledWin_le (p : Profile) {a : Adversary P Ports} (ha : Bounded a q p.limit) :
    sampledWin (uniform PermWorld) (fun w ↦ oracle P (rpmAction w.1)) (permHonest p) a ≤
      (frozenRest p (serial P (Surrogates.forget p a)) ^ (2⁻¹ : ℝ) +
        (8 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128) ^ 2 :=
  Curves.le_sq_of_root_le (sampledWin_root_le p ha)

/-- The serial witness: the frozen game is played by `serial P b` for a parallel `b` with the
original `q` layers and signing limit. -/
theorem sampledWin_to_frozenWin (p : Profile) {a : Adversary P Ports}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary P Ports, Bounded b q p.limit ∧
      sampledWin (uniform PermWorld) (fun w ↦ oracle P (rpmAction w.1)) (permHonest p) a ≤
        (frozenRest p (serial P b) ^ (2⁻¹ : ℝ) +
          (8 * (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128) ^ 2 :=
  ⟨_, bounded_forget p ha, sampledWin_le p ha⟩

end leanSphincs.QuantumGame.Parallel.Qrpm
