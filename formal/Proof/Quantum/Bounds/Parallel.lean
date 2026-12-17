module

public import Proof.Quantum.Bounds.Common

@[expose] public section

/-!
# The parallel QROM and QRPM curves

Definitions only. For width `P` and depth `q`, `Parallel.curve p P q` (QROM) and
`Parallel.Qrpm.curve p P q` (QRPM) cap `raw p P q` at one by `min 1`. `Parallel.Qrpm.slots m P` is
the number of logical slots of a width-`P` round in port mode `m`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open Spec StaticWave Stopped Curves

noncomputable section

def freshRate (p : Profile) : ℝ≥0∞ :=
  (6 * ((2 ^ 160)⁻¹ + priceBound p)) ^ (2⁻¹ : ℝ)

def reads (p : Profile) : ℕ := p.limit * (limit p + 3 * 2^19) + 920

def keys : Profile → ℕ
  | .standard => 2^20 + 2^15 + 2^10
  | .automated => 2^30 + 2^25 + 2^20

def commitment (p : Profile) : ℝ≥0∞ :=
  Wots.qromWotsLoss p + keys p * ((2^19 : ℝ≥0∞)^2 * (2^160)⁻¹)

def truncation (p : Profile) : ℝ≥0∞ := Wots.qromWotsLoss p + windowLoss p

def scan (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((↑(P * q) : ℝ≥0∞) * limit p / 2^160) ^ (2⁻¹ : ℝ)

/-- Coefficient of the square root of work times depth. -/
def alpha (p : Profile) : ℝ≥0∞ := freshRate p + 2 / 2^80 + 4 / 2^128

/-- Costs independent of both the width and depth, including one final verifier. -/
def floorAmp (p : Profile) : ℝ≥0∞ :=
  4096 * freshRate p + (2^44)⁻¹ + ((reads p : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ) +
    (commitment p + truncation p) ^ (2⁻¹ : ℝ)

def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (q * ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * alpha p) + scan p P q + floorAmp p)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

end

namespace Qrpm

inductive Mode where
  | direct
  | coherent
  deriving DecidableEq

def slots : Mode → ℕ → ℕ
  | .direct, P => P
  | .coherent, P => 2 * P

def coeff : Profile → ℕ
  | .standard => 30
  | .automated => 36

def floorExp : Profile → ℕ
  | .standard => 28
  | .automated => 28

noncomputable section

/-- Depth-amplified search, work-dependent contact and window costs, and the fixed floor. -/
def raw (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((q : ℝ≥0∞) * ((P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^160) ^ (2⁻¹ : ℝ) +
    (((P*q*limit p*24^2 : ℕ) : ℝ≥0∞) / 2^160) ^ (2⁻¹ : ℝ) + (2^floorExp p)⁻¹)^2

def curve (p : Profile) (P q : ℕ) : ℝ≥0∞ := min 1 (raw p P q)

end

end Qrpm

end leanSphincs.QuantumGame.Parallel
