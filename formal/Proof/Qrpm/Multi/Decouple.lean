module

public import Proof.Qrpm.Multi.Private
public import Proof.Quantum.Multi.Budgets

@[expose] public section

/-!
# Both joint switches, at the original multi-user game

The public multi-user game (`Multi.rpmWin`) is compared with the private game (`privateWin`)
against the same tagged parallel adversary, with one shared permutation in every lane, every
user and every honest algorithm. There is no user-by-user hybrid and no guessed user:

1. the SHAKE hop switches all `n` expansions at once (`shake`);
2. colliding public key words are split off once at `C(n, 2) / 2^160`, as an outer flag;
3. on injective key words the PRF hop switches all `n · 2^320` PRF inputs at once (`prf`).

Each hop costs `cost n P q t δ + √β` with the *total* signing budget `t` of `Bounded a q t s`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Compare (root_add avg_shift)
open scoped ENNReal

variable {n P : ℕ}

/-- The P1 loss of both joint switches and of the public-field split. -/
noncomputable def loss (n P q t : ℕ) : ℝ≥0∞ :=
  (cost n P q t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ)) + fieldBad n ^ (2⁻¹ : ℝ) +
    (cost n P q t (shakeHitN n) + shakeBadN n ^ (2⁻¹ : ℝ))

variable (p : Profile) {q t s : ℕ} {a : Adversary n P Parallel.Rpm}

/-- The SHAKE hop: all rates are conditioned on, every PRF key stays private. -/
theorem shake (ha : Bounded a q t s) :
    originalWin p a ^ (2⁻¹ : ℝ) ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost n P q t (shakeHitN n) +
      shakeBadN n ^ (2⁻¹ : ℝ) := by
  rw [originalWin, avg_comm, ← avg_extracted]
  exact shake_hop p ha

/-- The public-field split and the PRF hop on injective key words. -/
theorem prf (ha : Bounded a q t s) :
    middleWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) +
      (cost n P q t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ)) + fieldBad n ^ (2⁻¹ : ℝ) := by
  have split := avg_field_split (n := n) (fun A ↦ avg fun T ↦ avg fun k ↦ avg fun π ↦
      winOf (Parallel.oracle P (rpmAction π)) (middleN p A k T π) a)
    fun A ↦ avg_le fun T ↦ avg_le fun k ↦ avg_le fun π ↦ winOf_le_one ..
  refine (root_add split).trans (add_le_add ?_ le_rfl)
  unfold privateWin
  refine avg_shift _ _ _ fun A ↦ ?_
  by_cases hA : Function.Injective A
  · rw [flag_true hA, one_mul, one_mul]
    refine avg_shift _ _ _ fun T ↦ ?_
    rw [← add_assoc]
    exact prf_hop p hA T ha
  · rw [flag_false hA, zero_mul, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le

/-- **Both joint switches.** The public multi-user game against the private game with the outer
flag `Function.Injective A`, for the same tagged parallel adversary. -/
theorem decouple (ha : Bounded a q t s) :
    rpmWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) + loss n P q t := by
  rw [rpmWin_eq_original]
  calc originalWin p a ^ (2⁻¹ : ℝ)
      ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost n P q t (shakeHitN n) + shakeBadN n ^ (2⁻¹ : ℝ) :=
        shake p ha
    _ ≤ privateWin p a ^ (2⁻¹ : ℝ) + (cost n P q t (prfHitN n) + prfBadN n ^ (2⁻¹ : ℝ)) +
          fieldBad n ^ (2⁻¹ : ℝ) + cost n P q t (shakeHitN n) + shakeBadN n ^ (2⁻¹ : ℝ) :=
        add_le_add (add_le_add (prf p ha) le_rfl) le_rfl
    _ = privateWin p a ^ (2⁻¹ : ℝ) + loss n P q t := by
        rw [loss]
        ring

end leanSphincs.QuantumGame.Multi.Qrpm
