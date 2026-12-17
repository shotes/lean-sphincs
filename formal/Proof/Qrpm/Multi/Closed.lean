module

public import Proof.Qrpm.Multi.Polynomial
public import Proof.Qrpm.Multi.Ledger

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec
open scoped ENNReal

/-- Above the usual population cap, charge every possible signing request to the depth term. -/
theorem counted_closed (p : Profile) {P q : ℕ} (hP : 1 ≤ P) (hw : 2 * P * q ≤ 2^151) :
    amendedRaw p (2^40) q (2*P) q (forecastPrice p (2^40) q) ≤ countedBound p P q := by
  have hd := (forecastPrice_le_certPrice p (2^40) q).trans (certPrice_le_tierPrice p 3 le_rfl q)
  rw [amendedRaw, ite_eq_right (by decide : (2 : ℕ)^40 ≠ 0),
    ite_eq_right (not_or.mpr ⟨lt_irrefl _, not_lt.mpr hw⟩)]
  refine le_trans (pow_le_pow_left' (add_le_add le_rfl ?_) 2) (counted_poly p hP hd)
  unfold extraFee
  split <;> [exact zero_le; exact le_rfl]

end leanSphincs.QuantumGame.Multi.Qrpm
