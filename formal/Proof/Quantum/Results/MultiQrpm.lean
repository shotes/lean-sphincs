module

public import Proof.Qrpm.Multi.Instances
public import Proof.Qrpm.Multi.Tables.Work
public import Proof.Qrpm.Multi.Closed
import Proof.Qrpm.Multi.Security
import Proof.Quantum.Multi.Compare

/-! # Coherent bounds with both individual counts at most `q` -/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

/-- On a full population the ledger covers `2^67` requests. Outside either room guard,
the quadratic term alone bounds any subprobability. -/
theorem countedCoherent (p : Profile) (P q : ℕ) (hP : 1 ≤ P)
    (a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q q p.limit a ≤ Multi.Qrpm.countedBound p P q := by
  by_cases h : q ≤ 2^67 ∧ 2 * P * q ≤ 2^151
  · have ht : q ≤ 2^40 * 2^27 := h.1.trans (by decide)
    exact (Multi.rpmSecure_widen p (Multi.Qrpm.secure_forecast p (2^40) q (2*P) ht) q a).trans
      (min_le_of_right_le (Multi.Qrpm.counted_closed p hP h.2))
  refine le_trans ?_ (Multi.Qrpm.counted_one p hP (by omega))
  rw [Multi.rpmChoiceWinWithin_eq_stop, Multi.rpmChoiceWin, Multi.sampledWin_uniform]
  exact avg_le fun _ ↦ Multi.winOf_le_one _ _ _

/-- At depth at most `2^40` the original fee allowance suffices. -/
theorem countedCoherent_half (p : Profile) (P q : ℕ) (hq : q ≤ 2^40)
    (hw : P*q ≤ 2^Multi.Qrpm.depth40Exp p)
    (a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts) :
    Multi.rpmChoiceWinWithin p q q p.limit a ≤ 1 / 2 := by
  have ht : q ≤ 2^40 * p.limit := hq.trans (by cases p <;> decide)
  exact (Multi.rpmSecure_widen p (Multi.Qrpm.secure p (2^40) q (2*P) ht) q a).trans
    (Multi.Qrpm.curve_depth40_half_coherent p hq hw)

end leanSphincs.QuantumEstimates
