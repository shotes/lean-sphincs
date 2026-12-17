module

public import Proof.Qrpm.Parallel.MacroCylinder
public import Proof.Qrpm.Parallel.MacroExpansion

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Round
open scoped ENNReal ComplexOrder Kronecker

theorem diagMass_eq_cnt {α : Type} [Fintype α] (T : Set α) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) : diagMass T σ = cntMass (T.indicator 1) σ := by
  rw [cntMass, ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Complex.nonneg_iff.mp (hσ.diag_nonneg (i := a))).1, diagMass]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ T <;> simp [ha]

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (Hh : Set Z) (Hk Hk' : Set X)

/-- A physical sponge input counts once when hidden and not hardwired. -/
noncomputable def hidMp (p : SpongePort) : (Addr X Z p × Round.Resp X Z p) × HwReg X Z M → ℕ :=
  Set.indicator {a | hidAt Hh Hk Hk' p a.1.1 a.2.2.1} 1

variable (S M) in
noncomputable def mixCnt (P : ℕ) (i : (mixSpec X Z S M P).Port) :
    (mixSpec X Z S M P).In i × HwReg X Z (Finset S × M) → ℕ :=
  ∑ c, (laneC S M P Hh Hk Hk' c i).indicator 1

variable (S M) in
theorem mixCnt_layer {P : ℕ} (c : Fin P → SpongePort)
    (a : Lane X Z c × HwReg X Z (Finset S × M)) :
    mixCnt S M Hh Hk Hk' P (.inr c) a =
      ∑ j, hidMp Hh Hk Hk' (c j) ((a.1.1 j, a.1.2 j), a.2) := by
  erw [mixCnt, Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
  simp only [laneC, Set.indicator_empty, zero_add]
  rfl

variable (S M) in
theorem mixLaneMass_eq_cnt (P : ℕ) (i : (mixSpec X Z S M P).Port)
    (σ : St X Z S M ((mixSpec X Z S M P).In i)) (hσ : σ.PosSemidef) :
    mixLaneMass S M P Hh Hk Hk' i σ = cntMass (mixCnt S M Hh Hk Hk' P i) σ := by
  rw [mixLaneMass_eq, mixCnt, cntMass_finset_sum _ hσ]
  exact Finset.sum_congr rfl fun _ _ ↦ diagMass_eq_cnt _ hσ

variable (S M) in
noncomputable def directSet : ∀ i, Set ((QuantumGame.spec (spongeIn X Z)).In i × HwReg X Z (Finset S × M))
  | .direct i => hidSet Hh Hk Hk' (.inl (.inl i))
  | .sign _ => ∅

variable [AddCommGroup X] [AddCommGroup Z]

theorem directWeight_as_diag (m₀ : Finset S × M) :
    directWeight (runtimeR m₀) (spongeMass Hh Hk Hk') = fun i ↦ diagMass (directSet S M Hh Hk Hk' i) := by
  funext i σ
  cases i with
  | sign m => exact (Round.diagMass_empty σ).symm
  | direct i =>
    unfold directWeight spongeMass
    rw [portMass_eq_diagMass]
    rfl

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
