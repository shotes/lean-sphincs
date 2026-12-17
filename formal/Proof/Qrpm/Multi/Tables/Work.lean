module

public import Proof.Qrpm.Multi.Tables.Interval

@[expose] public section

/-! # Two coherent work certificates at depth `2^40`

At the limiting depth, take exactly `2^(W - 40)` lanes and double them for coherent choice.
The upper integer endpoint suffices; smaller depths and smaller work follow by monotonicity.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Parallel.Certificate
open scoped ENNReal

def depth40Exp : Profile → ℕ
  | .standard => 91
  | .automated => 94

private theorem endpoint (p : Profile) :
    Tables.rowRaw p .perUser 3 (2 * 2^(depth40Exp p - 40)) (2^40) ≤ dyad 1 1 := by
  apply Tables.rowRaw_le
  · cases p <;> decide
  · cases p <;> decide +kernel

theorem curve_depth40_half_coherent (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P * q ≤ 2^depth40Exp p) :
    curve p (2^40) q (2*P) q ≤ 1 / 2 := by
  have hcap : q ≤ cap p (users 3) .perUser := hq.trans (by cases p <;> decide)
  have hwork : 2*P*q ≤ 2 * 2^(depth40Exp p - 40) * 2^40 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 hw).trans (by cases p <;> decide)
  refine (curve_mono_cap p _ _ (n := users 3) (Tables.users_le 3) hcap).trans ?_
  rw [Tables.curve_row]
  refine (Tables.row_mono p .perUser 3 hwork hq).trans (min_le_of_right_le ?_)
  simpa only [dyad, Nat.cast_one, pow_one] using endpoint p

end leanSphincs.QuantumGame.Multi.Qrpm
