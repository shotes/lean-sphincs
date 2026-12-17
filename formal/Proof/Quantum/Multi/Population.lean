module

public import Proof.Qrom.Multi.Price
public import Proof.Quantum.Curves.Root

/-! # User tiers, signing policies and deterministic read budgets -/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open Spec Stopped Curves
open scoped ENNReal

/-- Both policies cap requests to the forged user at `s`. The total allowance is `s`
for `shared` and `n * s` for `perUser`, with no individual limit on any other user. -/
inductive Policy where
  | shared
  | perUser
deriving DecidableEq

def cap (p : Profile) (n : ℕ) : Policy → ℕ
  | .shared => p.limit
  | .perUser => n * p.limit

/-- The four evaluated populations `2^10, 2^20, 2^30, 2^40`. -/
def users (k : Fin 4) : ℕ := 2 ^ (10 * (k.val + 1))

/-- Physical room for signing requests, independent of the cap on the eventual target. -/
def attempts (_p : Profile) (n B : ℕ) : ℕ := min B (n * 2^27)

/-- Unordered pairs of keys, `C = n choose 2`. -/
def pairCount (n : ℕ) : ℕ := n.choose 2

/-- Honest reads `r = t (L + 3 J) + 920`, `J = 2^19`, with one selected verifier. -/
def readCount (p : Profile) (n B : ℕ) : ℕ := attempts p n B * (limit p + 3 * 2^19) + 920

theorem attempts_mono (p : Profile) {n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    attempts p n B ≤ attempts p n' B' :=
  min_le_min hB (Nat.mul_le_mul_right _ hn)

theorem readCount_mono (p : Profile) {n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    readCount p n B ≤ readCount p n' B' := by
  unfold readCount
  have := attempts_mono p hn hB
  gcongr

theorem pairCount_mono {n n' : ℕ} (hn : n ≤ n') : pairCount n ≤ pairCount n' :=
  Nat.choose_le_choose 2 hn

theorem rpow_inv_two_mono {a b : ℝ≥0∞} (h : a ≤ b) : a ^ (2⁻¹ : ℝ) ≤ b ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_le_rpow h (by norm_num)

theorem depth_root_mono {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    (q : ℝ≥0∞) * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ (q' : ℝ≥0∞) * (P' : ℝ≥0∞) ^ (2⁻¹ : ℝ) := by
  have hwq : (↑(P*q*q) : ℝ≥0∞) ≤ ↑(P'*q'*q') := by exact_mod_cast Nat.mul_le_mul hw hq
  have hsq (w k : ℕ) : (↑(w*k*k) : ℝ≥0∞) =
      ((k : ℝ≥0∞) * (w : ℝ≥0∞) ^ (2⁻¹ : ℝ))^2 := by
    rw [mul_pow, Grades.sq_rpow_inv_two, Nat.cast_mul, Nat.cast_mul]; ring
  rw [hsq, hsq] at hwq
  simpa only [Grades.rpow_inv_two_sq] using rpow_inv_two_mono hwq

end leanSphincs.QuantumGame.Multi
