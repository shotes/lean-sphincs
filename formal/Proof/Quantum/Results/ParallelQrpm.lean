module

public import Proof.Quantum.Compat.Security
public import Proof.Quantum.Bounds.Parallel
import Proof.Qrpm.Parallel.Security
import Proof.Qrpm.Parallel.Tables.Work

/-! # Coherent single-key estimates at the original layer width and depth -/

@[expose] public section

namespace leanSphincs.QuantumEstimates

open QuantumGame Spec
open scoped ENNReal

theorem parallelRpmChoiceWin_le (p : Profile) (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ Parallel.Qrpm.curve p (2 * P) q :=
  Parallel.rpmSecure_widen p (Parallel.Qrpm.secure p (2 * P)) q a

theorem parallelRpmChoiceWin_standard_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin .standard q 130_687 a ≤
    (5400 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q * 2^20) / 2^160 + 3 / 2^56 :=
  (parallelRpmChoiceWin_le .standard P q a).trans (Parallel.Qrpm.standard_choice_closed P q)

theorem parallelRpmChoiceWin_automated_closed (P q : ℕ) (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin .automated q 33_981_680 a ≤
    (7776 * (P : ℝ≥0∞) * (q : ℝ≥0∞)^2 + 3456 * P * q) / 2^160 + 3 / 2^56 :=
  (parallelRpmChoiceWin_le .automated P q a).trans (Parallel.Qrpm.automated_choice_closed P q)

theorem parallelRpmChoiceWin_depth40_half (p : Profile) (P q : ℕ)
    (hq : q ≤ 2^40) (hw : P * q ≤ (if p = .standard then 2^108 else 2^107))
    (a : Parallel.Adversary P Parallel.RpmC) :
  Parallel.rpmChoiceWinWithin p q p.limit a ≤ 2⁻¹ :=
  (parallelRpmChoiceWin_le p P q a).trans
    (Parallel.Qrpm.depth40_half_coherent p hq hw)

end leanSphincs.QuantumEstimates
