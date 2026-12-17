module

public import Proof.Qrpm.Parallel.Curve
public import Proof.Quantum.Parallel.Certificate

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped Certificate

/-- Search radicand `P a² B²` with `B = 2^200`; its root is the search amplitude in units
of `2^-280`. -/
def searchRad (p : Profile) (P : ℕ) : ℕ := P * coeff p ^ 2 * 2^400

/-- Window radicand `576 P q L B²`. -/
def windowRad (p : Profile) (P q : ℕ) : ℕ := P * q * limit p * 24^2 * 2^400

/-- The fixed floor `2^-f` in units of `2^-280`. -/
def bias (p : Profile) : ℕ := 2^(280 - floorExp p)

/-- Conservative upper amplitude in units of `2^-280`, with the successor of every root. -/
def ampHigh (p : Profile) (P q : ℕ) : ℕ := high q (searchRad p P) (windowRad p P q) (bias p)

/-- Lower amplitude in units of `2^-280`. -/
def ampLow (p : Profile) (P q : ℕ) : ℕ := low q (searchRad p P) (windowRad p P q) (bias p)

private theorem dyad_scale (n e k : ℕ) : dyad n e = dyad (n * 2^k) (e + k) :=
  le_antisymm (dyad_le.mpr (le_of_eq (by ring))) (dyad_le.mpr (le_of_eq (by ring)))

theorem search_eq (p : Profile) (P : ℕ) :
    (P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^160 = dyad (searchRad p P) (2*280) := by
  rw [searchRad, ← dyad_scale]
  simp only [dyad, Nat.cast_mul, Nat.cast_pow]

theorem window_eq (p : Profile) (P q : ℕ) :
    ((P*q*limit p*24^2 : ℕ) : ℝ≥0∞) / 2^160 = dyad (windowRad p P q) (2*280) := by
  rw [windowRad, ← dyad_scale]
  rfl

theorem floor_eq (p : Profile) : ((2 : ℝ≥0∞)^floorExp p)⁻¹ = dyad (bias p) 280 := by
  have h := dyad_scale 1 (floorExp p) (280 - floorExp p)
  rw [Nat.add_sub_cancel' (by cases p <;> decide), one_mul] at h
  rw [bias, ← h]
  simp only [dyad, Nat.cast_one, one_div]

theorem enclose (p : Profile) (P q : ℕ) :
    dyad (ampLow p P q ^ 2) (2*280) ≤ raw p P q ∧
      raw p P q ≤ dyad (ampHigh p P q ^ 2) (2*280) := by
  obtain ⟨al, au⟩ := radical (searchRad p P) 280
  obtain ⟨sl, su⟩ := radical (windowRad p P q) 280
  rw [raw, search_eq, window_eq, floor_eq, ← dyad_sq, ← dyad_sq]
  unfold ampLow low ampHigh high
  constructor <;> rw [← dyad_add, ← dyad_add, ← dyad_mul] <;> gcongr

theorem raw_le {p : Profile} {P q n e : ℕ}
    (h : ampHigh p P q ^ 2 * 2^e ≤ n * 2^(2*280)) : raw p P q ≤ dyad n e :=
  (enclose p P q).2.trans (dyad_le.mpr h)

theorem lt_raw {p : Profile} {P q n e : ℕ}
    (h : n * 2^(2*280) < ampLow p P q ^ 2 * 2^e) : dyad n e < raw p P q :=
  (dyad_lt.mpr h).trans_le (enclose p P q).1

end leanSphincs.QuantumGame.Parallel.Qrpm
