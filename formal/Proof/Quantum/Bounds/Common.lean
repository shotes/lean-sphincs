module

public import Scheme.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

/-!
# Shared constants of the quantum bounds

Definitions only, shared by the scalar and parallel curves: the scan cutoff `Stopped.limit`
(not `Profile.limit`), the prior-record amplitude `Stopped.Grades.priorBudget`, the certified FORS
price `Curves.priceBound` and the static losses `StaticWave.Wots.qromWotsLoss` and
`StaticWave.windowLoss`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Stopped

open Spec

def limit : Profile → ℕ
  | .standard => 2^20
  | .automated => 1

namespace Grades

/-- The bad window mass of one fresh request against `T` eligible labels: `T L / 2^160`. -/
noncomputable def priorRate (T L : ℕ) : ℝ≥0∞ := (T * L / 2 ^ 160 : ℝ≥0∞)

/-- The prior-record amplitude over `s` fresh requests: `s (4 T L / 2^160)^(1/2)`. -/
noncomputable def priorBudget (s T L : ℕ) : ℝ≥0∞ := s * (4 * priorRate T L) ^ (2⁻¹ : ℝ)

end Grades

end leanSphincs.QuantumGame.Stopped

namespace leanSphincs.QuantumGame.Curves

open Spec

/-- The certified expected FORS price of a key (`Proof.Quantum.Expectation.Certified`). -/
noncomputable def priceBound : Profile → ℝ≥0∞
  | .automated => ENNReal.ofReal (15668 / 10000 / 2 ^ 160)
  | .standard => ENNReal.ofReal (4242 / 10000 / 2 ^ 160)

end leanSphincs.QuantumGame.Curves

namespace leanSphincs.QuantumGame.StaticWave

open Spec

namespace Wots

/-- The WOTS+C loss of a profile in the QROM. -/
noncomputable def qromWotsLoss : Profile → ℝ≥0∞
  | .standard => (2 ^ 347)⁻¹
  | .automated => (2 ^ 337)⁻¹

end Wots

/-- The window loss of each profile. -/
noncomputable def windowLoss : Profile → ℝ≥0∞
  | .standard => (2 ^ 800)⁻¹
  | .automated => 0

end leanSphincs.QuantumGame.StaticWave
