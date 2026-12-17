module

public import Proof.Quantum.Bounds.Common

@[expose] public section

/-!
# The scalar QROM and QRPM curves

Definitions only. `Stopped.CostLedger` keeps the costs of the stages separate in the order of
Gate 0: `classical = (√(selection + jump) + √recorded)² + program`,
`event = (fresh + verifier + √(classical + linear))² + errors`,
`total = (√event + hidden + reads + scan + comparisons + √bad)²`.

For each mode and profile `budget p q` is the ledger at direct query count `q`,
`raw p q = (√total + lossBound q)^2`, and `curve p q` is `raw p q` for `q ≤ 2^65` and `1` above.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Stopped

/-- The separately bounded components of the event analysis. -/
structure CostLedger where
  /-- Selecting reads, at `1/α`. -/
  selection : ℝ≥0∞
  /-- Re-grinding jumps. -/
  jump : ℝ≥0∞
  /-- Recorded first meetings with fixed targets and prior records. -/
  recorded : ℝ≥0∞
  /-- Programming. -/
  program : ℝ≥0∞
  /-- Fresh transitions (amplitude). -/
  fresh : ℝ≥0∞
  /-- The final verifier (amplitude). -/
  verifier : ℝ≥0∞
  /-- Linear charges. -/
  linear : ℝ≥0∞
  /-- Event errors, including output measurement. -/
  errors : ℝ≥0∞
  /-- Hidden mass (amplitude). -/
  hidden : ℝ≥0∞
  /-- Read errors (amplitude). -/
  reads : ℝ≥0∞
  /-- The prior-scan term (amplitude). -/
  scan : ℝ≥0∞
  /-- Comparisons (amplitude). -/
  comparisons : ℝ≥0∞
  /-- Static bad fractions, paid once. -/
  bad : ℝ≥0∞

namespace CostLedger

/-- The classical cost. -/
noncomputable def classical (l : CostLedger) : ℝ≥0∞ :=
  ((l.selection + l.jump) ^ (2⁻¹ : ℝ) + l.recorded ^ (2⁻¹ : ℝ)) ^ 2 + l.program

/-- The event weight. -/
noncomputable def event (l : CostLedger) : ℝ≥0∞ :=
  (l.fresh + l.verifier + (l.classical + l.linear) ^ (2⁻¹ : ℝ)) ^ 2 + l.errors

/-- The final bound. -/
noncomputable def total (l : CostLedger) : ℝ≥0∞ :=
  (l.event ^ (2⁻¹ : ℝ) + l.hidden + l.reads + l.scan + l.comparisons + l.bad ^ (2⁻¹ : ℝ)) ^ 2

end CostLedger

end leanSphincs.QuantumGame.Stopped

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped

namespace Qrpm

/-- The fresh coefficient in units of `q / 2^80`. -/
def freshCoeff : Profile → ℕ
  | .automated => 34
  | .standard => 25

/-- **The QRPM budget** at direct query count `q`. -/
noncomputable def budget (p : Profile) (q : ℕ) : CostLedger where
  selection := (2 ^ 56)⁻¹
  jump := (2 ^ 96)⁻¹
  recorded := (2 ^ 64)⁻¹
  program := (2 ^ 180)⁻¹
  fresh := freshCoeff p * q / 2 ^ 80
  verifier := (2 ^ 50)⁻¹
  linear := (2 ^ 120)⁻¹
  errors := (2 ^ 60)⁻¹
  hidden := 53 * q / 2 ^ 80
  reads := (2 ^ 40)⁻¹
  scan := Grades.priorBudget p.limit (108 * q + 2 ^ 53) (limit p)
  comparisons := (q + 2 ^ 60) / 2 ^ 124
  bad := (2 ^ 46)⁻¹

/-- The parent's bound on the P1 decoupling loss `Qrpm.loss q p.limit`. -/
noncomputable def lossBound (q : ℕ) : ℝ≥0∞ := (8 * q + 2 ^ 34) / 2 ^ 128

/-- The bound before capping: `(√total + loss)^2`. -/
noncomputable def raw (p : Profile) (q : ℕ) : ℝ≥0∞ :=
  ((budget p q).total ^ (2⁻¹ : ℝ) + lossBound q) ^ 2

/-- **The QRPM curve**, capped at one above `q = 2^65`. -/
noncomputable def curve (p : Profile) (q : ℕ) : ℝ≥0∞ := if q ≤ 2 ^ 65 then raw p q else 1

end Qrpm

namespace Qrom

/-- **The QROM budget** at direct query count `q`. -/
noncomputable def budget (p : Profile) (q : ℕ) : CostLedger where
  selection := (2 ^ 58)⁻¹
  jump := 0
  recorded := (2 ^ 70)⁻¹
  program := 0
  fresh := 4 * q / 2 ^ 80
  verifier := (2 ^ 52)⁻¹
  linear := (2 ^ 120)⁻¹
  errors := (2 ^ 70)⁻¹
  hidden := 3 * q / 2 ^ 80
  reads := (2 ^ 42)⁻¹
  scan := Grades.priorBudget p.limit (q + 2 ^ 46) (limit p)
  comparisons := (q + 2 ^ 60) / 2 ^ 124
  bad := (2 ^ 70)⁻¹

/-- The parent's Q1 decoupling loss `4 q / 2^128` (`Qrom.decouple`). -/
noncomputable def lossBound (q : ℕ) : ℝ≥0∞ := 4 * q / 2 ^ 128

/-- The bound before capping: `(√total + loss)^2`. -/
noncomputable def raw (p : Profile) (q : ℕ) : ℝ≥0∞ :=
  ((budget p q).total ^ (2⁻¹ : ℝ) + lossBound q) ^ 2

/-- **The QROM curve**, capped at one above `q = 2^65`. -/
noncomputable def curve (p : Profile) (q : ℕ) : ℝ≥0∞ := if q ≤ 2 ^ 65 then raw p q else 1

end Qrom

end leanSphincs.QuantumGame.Curves
