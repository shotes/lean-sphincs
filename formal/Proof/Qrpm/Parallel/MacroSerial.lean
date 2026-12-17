module

public import Proof.Quantum.Parallel.Weights

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Parallel
open scoped ENNReal

variable {I : Type} {P : ℕ} (R : I → QReg) (d : Fin P → I) (O : QuantumRuntime (directSpec R))
  (w : ∀ i, Matrix (R i × O.D) (R i × O.D) ℂ → ℝ≥0∞)

private theorem wire_tail (j : Fin P) (t : Block R (reg P R d))
    (σ : Matrix (reg P R d × O.D) (reg P R d × O.D) ℂ) :
    O.totalWeight .instruments w ((wireCall R d j).bind fun _ ↦ t) σ =
      w (d j) (callInput (split R d j) O.D σ) + O.totalWeight .instruments w t
        ((O.run₂ .instruments (wireCall R d j)).branch () σ) := by
  rw [run₂_wireCall, SubInstrument.bind, DSubInstrument.branch_bind_unit, LinearMap.comp_apply,
    wireCall, QuantumComp₂.bind_assoc, QuantumComp₂.query_bind]
  erw [totalWeight_queryBind, tsum_eq_single () (fun b hb ↦ absurd (Subsingleton.elim b ()) hb),
    QComp.act_bind, totalWeight_primBind, tsum_eq_single () (fun b hb ↦ absurd (Subsingleton.elim b ()) hb)]
  rfl

/-- Each wire contributes exactly one term, from the full joint state after its predecessors.
Unit outcomes make this valid without any additivity assumption on the cost of a wire. -/
private theorem prefix_tail (k : ℕ) (hk : k ≤ P) (t : Block R (reg P R d))
    (σ : Matrix (reg P R d × O.D) (reg P R d × O.D) ℂ) :
    O.totalWeight .instruments w ((serialPrefix R d k hk).bind fun _ ↦ t) σ =
      (∑ j : Fin k, w (d (Fin.castLE hk j)) (callInput (split R d (Fin.castLE hk j)) O.D
        ((O.run₂ .instruments (serialPrefix R d j.val (j.isLt.le.trans hk))).branch () σ))) +
      O.totalWeight .instruments w t ((O.run₂ .instruments (serialPrefix R d k hk)).branch () σ) := by
  induction k generalizing t with
  | zero =>
    rw [serialPrefix_zero, QuantumComp₂.pure_bind, run₂_pure, SubInstrument.branch_pure_self,
      LinearMap.id_apply, Fin.sum_univ_zero, zero_add]
  | succ k ih =>
    rw [run₂_serialPrefix_succ, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      LinearMap.comp_apply, serialPrefix_succ, QuantumComp₂.bind_assoc, ih, wire_tail,
      Fin.sum_univ_castSucc, add_assoc]
    rfl

theorem totalWeight_serialPrefix (k : ℕ) (hk : k ≤ P)
    (σ : Matrix (reg P R d × O.D) (reg P R d × O.D) ℂ) :
    O.totalWeight .instruments w (serialPrefix R d k hk) σ =
      ∑ j : Fin k, w (d (Fin.castLE hk j)) (callInput (split R d (Fin.castLE hk j)) O.D
        ((O.run₂ .instruments (serialPrefix R d j.val (j.isLt.le.trans hk))).branch () σ)) := by
  have h := prefix_tail R d O w k hk (QuantumComp₂.pure ()) σ
  erw [totalWeight_pure, add_zero] at h
  exact (congrArg (fun y ↦ O.totalWeight .instruments w y σ)
    (QuantumComp₂.bind_pure (serialPrefix R d k hk))).symm.trans h

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
