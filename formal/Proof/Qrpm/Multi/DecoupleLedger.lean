module

public import Proof.Qrpm.Multi.Decouple
public import Proof.Qrpm.Multi.FloorSwitch

@[expose] public section

/-!
# The joint switches at the ledger row

The proved loss of both joint switches and of the public-field split (`decouple`) is at most the
numerical switch row `switchRow p n B P q (edgeBound n) (requestBound n)` at the total signing
budget `attempts p n B = min B (n * 2^27)` and the physical width `P`: the SHAKE cells number at most
`n 2^184` (`cells_le_edgeBound`), the PRF cells exactly `n 2^320`, and each hop's
`cost + √β` is one `H(δ, β)` (`cost_add_le_switchAmp`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Curves
open scoped ENNReal

variable {n P : ℕ}

/-- One hop's comparison cost plus its bad-pair root is one `H(δ, β)`. -/
theorem cost_add_le_switchAmp (n P q t : ℕ) {δ δ' β β' : ℝ≥0∞} (hδ : δ ≤ δ') (hβ : β ≤ β') :
    cost n P q t δ + β ^ (2⁻¹ : ℝ) ≤ switchAmp n t P q δ' β' := by
  calc cost n P q t δ + β ^ (2⁻¹ : ℝ) = switchAmp n t P q δ β := by
        unfold cost switchAmp
        rw [mul_assoc (n : ℝ≥0∞), mul_assoc (t : ℝ≥0∞)]
        ring
    _ ≤ _ := switchAmp_mono le_rfl le_rfl le_rfl le_rfl hδ hβ

theorem cells_le_edgeBound (n : ℕ) : cells n ≤ (edgeBound n : ℝ≥0∞) := by
  have h : Fintype.card QuantumGame.Qrpm.Edge ≤ 2 ^ 184 := QuantumGame.Qrpm.edge_bound
  unfold cells QuantumGame.Qrpm.M edgeBound
  push_cast
  gcongr
  exact_mod_cast h

theorem requests_eq (n : ℕ) : requests n = (requestBound n : ℝ≥0∞) := by
  rw [requests, requestBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem shakeHitN_le (n : ℕ) : shakeHitN n ≤ deltaS n (edgeBound n) := by
  have := cells_le_edgeBound n
  unfold shakeHitN deltaS
  gcongr

theorem shakeBadN_le (n : ℕ) : shakeBadN n ≤ betaS n (edgeBound n) := by
  have := cells_le_edgeBound n
  unfold shakeBadN betaS pairCount
  rw [← add_assoc]
  gcongr

theorem prfHitN_eq (n : ℕ) : prfHitN n = deltaR (requestBound n) := by
  rw [prfHitN, deltaR, requests_eq]

theorem prfBadN_eq (n : ℕ) : prfBadN n = betaR (requestBound n) := by
  rw [prfBadN, betaR, requests_eq]

theorem fieldBad_root (n : ℕ) : fieldBad n ^ (2⁻¹ : ℝ) = fieldAmp n := rfl

/-- The proved loss is at most the ledger's switch row. -/
theorem loss_le_switchRow (p : Profile) (n B P q : ℕ) :
    loss n P q (attempts p n B) ≤ switchRow p n B P q (edgeBound n) (requestBound n) := by
  unfold loss switchRow
  calc _ ≤ switchAmp n (attempts p n B) P q (deltaR (requestBound n)) (betaR (requestBound n)) +
        fieldAmp n +
        switchAmp n (attempts p n B) P q (deltaS n (edgeBound n)) (betaS n (edgeBound n)) :=
        add_le_add (add_le_add (cost_add_le_switchAmp n P q _ (prfHitN_eq n).le
          (prfBadN_eq n).le) (fieldBad_root n).le)
          (cost_add_le_switchAmp n P q _ (shakeHitN_le n) (shakeBadN_le n))
    _ = _ := by ring

/-- **Both joint switches at the ledger row.** -/
theorem decouple_row (p : Profile) {q B : ℕ} {a : Adversary n P Parallel.Rpm}
    (ha : Capped a q B p.limit) :
    rpmWin p a ^ (2⁻¹ : ℝ) ≤
      privateWin p a ^ (2⁻¹ : ℝ) + switchRow p n B P q (edgeBound n) (requestBound n) :=
  (decouple p ha.tighten).trans (add_le_add le_rfl (loss_le_switchRow p n B P q))

end leanSphincs.QuantumGame.Multi.Qrpm
