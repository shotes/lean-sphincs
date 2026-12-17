module

public import Proof.Quantum.Curves.Root
public import Proof.Quantum.Bounds.Scalar

@[expose] public section

/-!
# Scalar budgets of the QROM and QRPM assemblies

**Scalar arithmetic, not a win claim.** For each mode and profile `budget p q` is a
`Stopped.CostLedger` with explicit simple components, `q` being the direct query count of the
adversary of the private game (the coherent choice enters as `2q`). The components follow the
Gate 0 ledger (`QUANTUM-GATE0.md`, "Symbolic ledger"), with `u = 2^-160`:

* **fresh**: QRPM `n √6 (√(u + 2ε) + √price)` with `n = 6q` ports, enveloped by `34 q / 2^80`
  (automated) and `25 q / 2^80` (standard); QROM `q √(6 (u + price))` by `4 q / 2^80`
  (`Proof.Quantum.Curves.Rates`);
* **hidden**: QRPM `2 n √((1 + m) u + κ)` with capacity load `m = 18` **inside** the square root,
  enveloped by `53 q / 2^80`; QROM `2 q √(u + κ)` by `3 q / 2^80`;
* **scan**: the prior-record amplitude `Stopped.Grades.priorBudget p.limit T (limit p)` of
  `p.limit` signatures (`33,981,680` automated, `130,687` standard) and scan cutoff `limit p`, with
  `T = 18 (6q + 2^48) ≤ 108 q + 2^53` (QRPM, incidence eighteen, `K + P ≤ 2^48`) and
  `T = q + 2^46` (QROM, incidence one);
* **comparisons**: `(q + 2^60) / 2^124`;
* the classical masses, verifier, reads, event errors and static bad fractions: constants with
  room above the Gate 0 estimates (QRPM: `2^-56, 2^-96, 2^-64, 2^-180, 2^-50, 2^-120, 2^-60, 2^-40`;
  QROM: `2^-58, 0, 2^-70, 0, 2^-52, 2^-120, 2^-70, 2^-42, 2^-70`);
* QRPM static bad fraction `2^-46`: the exposed WOTS charge `W₀ + 2^-440` (`W₀ = 2^-337`
  automated, `2^-347` standard), the window loss and at most `2^-48` for the remaining static
  failures.

The decoupling losses enter outside the staged total, as in `Qrpm.decouple` and `Qrom.decouple`:
`raw p q = (√total + loss)^2` with the parent's bounds `loss ≤ (8q + 2^34) / 2^128` (QRPM, P1) and
`4q / 2^128` (QROM, Q1). `curve p q` caps `raw` at one above `q = 2^65`.

Proved, with no hypothesis other than the stated range:
* `raw_mono`, `curve_eq`, `curve_le_one`;
* `curve_le_half`: `curve p q ≤ 1/2` for `q ≤ 2^65`, both profiles (at `2^65`: QRPM
  `≤ 949/2^27` automated, `≤ 770/2^27` standard; QROM `≤ 794/2^34` standard, `≤ 787/2^34`
  automated; the `2^-46` bad fraction adds `2^-23` in amplitude);
* `raw_le_envelope`: `raw p q ≤ (envelope p q σ)^2` for any bound `σ` of the scan term, the
  envelope being the explicit sum of linear terms in `q`, constants and `σ`;
* `win_le_raw`, `win_le_half`, `win_le_curve`: the transfer from `W^(1/2) ≤ P^(1/2) + d`,
  `P ≤ l.total`, `l.Le (budget p q)` and `d` below the loss bound.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped

theorem root_inv_pow' (k m : ℕ) (h : m = 2 * k) :
    ((2 : ℝ≥0∞) ^ m)⁻¹ ^ (2⁻¹ : ℝ) = (2 ^ k)⁻¹ := by
  rw [h, root_inv_pow]

/-! ## QRPM -/

namespace Qrpm

/-- The explicit amplitude envelope with scan bound `σ`. -/
noncomputable def envelope (p : Profile) (q : ℕ) (σ : ℝ≥0∞) : ℝ≥0∞ :=
  freshCoeff p * q / 2 ^ 80 + (2 ^ 50)⁻¹ + (2 ^ 28)⁻¹ + (2 ^ 48)⁻¹ + (2 ^ 32)⁻¹ + (2 ^ 90)⁻¹ +
    (2 ^ 60)⁻¹ + (2 ^ 30)⁻¹ + 53 * q / 2 ^ 80 + (2 ^ 40)⁻¹ + σ + (q + 2 ^ 60) / 2 ^ 124 +
    (2 ^ 23)⁻¹ + (8 * q + 2 ^ 34) / 2 ^ 128

theorem curve_eq (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : curve p q = raw p q :=
  ite_eq_left_iff.2 fun h' ↦ absurd h h'

theorem budget_mono (p : Profile) {q q' : ℕ} (h : q ≤ q') : (budget p q).Le (budget p q') := by
  have hc : (q : ℝ≥0∞) ≤ q' := by exact_mod_cast h
  dsimp only [CostLedger.Le, budget]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by gcongr, le_rfl, le_rfl, le_rfl, by gcongr, le_rfl,
    Grades.priorBudget_mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left 108 h) _) le_rfl,
    by gcongr, le_rfl⟩

theorem raw_mono (p : Profile) {q q' : ℕ} (h : q ≤ q') : raw p q ≤ raw p q' := by
  have hc : (q : ℝ≥0∞) ≤ q' := by exact_mod_cast h
  have ht := CostLedger.total_mono (budget_mono p h)
  unfold raw lossBound
  gcongr

theorem raw_le_envelope (p : Profile) (q : ℕ) {σ : ℝ≥0∞}
    (hσ : Grades.priorBudget p.limit (108 * q + 2 ^ 53) (limit p) ≤ σ) :
    raw p q ≤ envelope p q σ ^ 2 := by
  unfold raw
  gcongr
  refine (add_le_add_left (total_root_le_amp _) _).trans ?_
  dsimp only [amp, budget, lossBound, envelope]
  rw [root_inv_pow' 28 56 rfl, root_inv_pow' 48 96 rfl, root_inv_pow' 32 64 rfl,
    root_inv_pow' 90 180 rfl, root_inv_pow' 60 120 rfl, root_inv_pow' 30 60 rfl,
    root_inv_pow' 23 46 rfl]
  gcongr

/-- The envelope with the scan term bounded by one integer inequality. -/
theorem raw_le_num (p : Profile) (q a : ℕ)
    (h : 4 * (108 * q + 2 ^ 53) * limit p * (2 ^ 100) ^ 2 ≤ a ^ 2 * 2 ^ 160) :
    raw p q ≤ envelope p q (p.limit * a / 2 ^ 100) ^ 2 :=
  raw_le_envelope p q (priorBudget_le_div h)

theorem raw_top (p : Profile) : raw p (2 ^ 65) ≤ 2⁻¹ := by
  cases p
  · refine (raw_le_num .standard _ 135555484404377919311 (by norm_num [limit])).trans ?_
    simp only [envelope, freshCoeff, Profile.limit]
    ennreal_num
  · refine (raw_le_num .automated _ 132378402738650312 (by norm_num [limit])).trans ?_
    simp only [envelope, freshCoeff, Profile.limit]
    ennreal_num

theorem raw_le_half (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : raw p q ≤ 2⁻¹ :=
  (raw_mono p h).trans (raw_top p)

/-- **Both profiles, `q ≤ 2^65`.** -/
theorem curve_le_half (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : curve p q ≤ 2⁻¹ := by
  rw [curve_eq p h]
  exact raw_le_half p h

theorem curve_le_one (p : Profile) (q : ℕ) : curve p q ≤ 1 := by
  unfold curve
  split_ifs with h
  · exact (raw_le_half p h).trans (by norm_num)
  · exact le_rfl

/-- **Transfer.** A win whose square root is within `d` of a private win `P` bounded by a ledger
below the budget. -/
theorem win_le_raw (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ (8 * q + 2 ^ 34) / 2 ^ 128) : W ≤ raw p q :=
  le_sq_of_root_le (hW.trans (add_le_add (ENNReal.rpow_le_rpow (hP.trans
    (CostLedger.total_mono hl)) (by norm_num)) hd))

theorem win_le_half (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ (8 * q + 2 ^ 34) / 2 ^ 128) (hq : q ≤ 2 ^ 65) : W ≤ 2⁻¹ :=
  (win_le_raw p hP hl hW hd).trans (raw_le_half p hq)

theorem win_le_curve (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ (8 * q + 2 ^ 34) / 2 ^ 128) (hW1 : W ≤ 1) : W ≤ curve p q := by
  unfold curve
  split_ifs
  · exact win_le_raw p hP hl hW hd
  · exact hW1

end Qrpm

/-! ## QROM -/

namespace Qrom

/-- The explicit amplitude envelope with scan bound `σ`. -/
noncomputable def envelope (q : ℕ) (σ : ℝ≥0∞) : ℝ≥0∞ :=
  4 * q / 2 ^ 80 + (2 ^ 52)⁻¹ + (2 ^ 29)⁻¹ + (2 ^ 35)⁻¹ + (2 ^ 60)⁻¹ + (2 ^ 35)⁻¹ +
    3 * q / 2 ^ 80 + (2 ^ 42)⁻¹ + σ + (q + 2 ^ 60) / 2 ^ 124 + (2 ^ 35)⁻¹ + 4 * q / 2 ^ 128

theorem curve_eq (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : curve p q = raw p q :=
  ite_eq_left_iff.2 fun h' ↦ absurd h h'

theorem budget_mono (p : Profile) {q q' : ℕ} (h : q ≤ q') : (budget p q).Le (budget p q') := by
  have hc : (q : ℝ≥0∞) ≤ q' := by exact_mod_cast h
  dsimp only [CostLedger.Le, budget]
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, by gcongr, le_rfl, le_rfl, le_rfl, by gcongr, le_rfl,
    Grades.priorBudget_mono le_rfl (Nat.add_le_add_right h _) le_rfl, by gcongr, le_rfl⟩

theorem raw_mono (p : Profile) {q q' : ℕ} (h : q ≤ q') : raw p q ≤ raw p q' := by
  have hc : (q : ℝ≥0∞) ≤ q' := by exact_mod_cast h
  have ht := CostLedger.total_mono (budget_mono p h)
  unfold raw lossBound
  gcongr

theorem raw_le_envelope (p : Profile) (q : ℕ) {σ : ℝ≥0∞}
    (hσ : Grades.priorBudget p.limit (q + 2 ^ 46) (limit p) ≤ σ) :
    raw p q ≤ envelope q σ ^ 2 := by
  unfold raw
  gcongr
  refine (add_le_add_left (total_root_le_amp _) _).trans ?_
  dsimp only [amp, budget, lossBound, envelope]
  rw [root_inv_pow' 29 58 rfl, root_inv_pow' 35 70 rfl, root_inv_pow' 60 120 rfl,
    ENNReal.zero_rpow_of_pos (by norm_num), add_zero, add_zero]
  gcongr

/-- The envelope with the scan term bounded by one integer inequality. -/
theorem raw_le_num (p : Profile) (q a : ℕ)
    (h : 4 * (q + 2 ^ 46) * limit p * (2 ^ 100) ^ 2 ≤ a ^ 2 * 2 ^ 160) :
    raw p q ≤ envelope q (p.limit * a / 2 ^ 100) ^ 2 :=
  raw_le_envelope p q (priorBudget_le_div h)

theorem raw_top (p : Profile) : raw p (2 ^ 65) ≤ 2⁻¹ := by
  cases p
  · refine (raw_le_num .standard _ 13043830264880898479 (by norm_num [limit])).trans ?_
    simp only [envelope, Profile.limit]
    ennreal_num
  · refine (raw_le_num .automated _ 12738115493047753 (by norm_num [limit])).trans ?_
    simp only [envelope, Profile.limit]
    ennreal_num

theorem raw_le_half (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : raw p q ≤ 2⁻¹ :=
  (raw_mono p h).trans (raw_top p)

/-- **Both profiles, `q ≤ 2^65`.** -/
theorem curve_le_half (p : Profile) {q : ℕ} (h : q ≤ 2 ^ 65) : curve p q ≤ 2⁻¹ := by
  rw [curve_eq p h]
  exact raw_le_half p h

theorem curve_le_one (p : Profile) (q : ℕ) : curve p q ≤ 1 := by
  unfold curve
  split_ifs with h
  · exact (raw_le_half p h).trans (by norm_num)
  · exact le_rfl

/-- **Transfer.** A win whose square root is within `d` of a private win `P` bounded by a ledger
below the budget. -/
theorem win_le_raw (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ 4 * q / 2 ^ 128) : W ≤ raw p q :=
  le_sq_of_root_le (hW.trans (add_le_add (ENNReal.rpow_le_rpow (hP.trans
    (CostLedger.total_mono hl)) (by norm_num)) hd))

theorem win_le_half (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ 4 * q / 2 ^ 128) (hq : q ≤ 2 ^ 65) : W ≤ 2⁻¹ :=
  (win_le_raw p hP hl hW hd).trans (raw_le_half p hq)

theorem win_le_curve (p : Profile) {q : ℕ} {W P d : ℝ≥0∞} {l : CostLedger} (hP : P ≤ l.total)
    (hl : l.Le (budget p q)) (hW : W ^ (2⁻¹ : ℝ) ≤ P ^ (2⁻¹ : ℝ) + d)
    (hd : d ≤ 4 * q / 2 ^ 128) (hW1 : W ≤ 1) : W ≤ curve p q := by
  unfold curve
  split_ifs
  · exact win_le_raw p hP hl hW hd
  · exact hW1

end Qrom

end leanSphincs.QuantumGame.Curves
