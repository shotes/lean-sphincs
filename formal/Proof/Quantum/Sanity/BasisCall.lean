module

public import Model.Quantum.RandomPermutationModel
import VCVio.Quantum.Oracle.Emulated

/-! # A basis call of `π` at a fixed permutation

Against `permutationRuntime width σ`, preparing a basis input on the superposition port of `π`
and `π⁻¹`, calling it and measuring the port register returns the reading of the permuted
input with certainty, and leaves the held register untouched. -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum Matrix Model.Quantum
open scoped Kronecker

variable {width : ℕ}

/-- The register of the superposition port, as the specification names it. -/
abbrev PortReg (width : ℕ) : QReg := (QuantumRandomPermutationOracles width).In (.inl ())

/-- The basis matrix of the slot permutation beside the runtime register, with the indices named
by the specification. -/
noncomputable def portMatrix (σ : Equiv.Perm Model.KeccakState) :
    Matrix ((QuantumRandomPermutationOracles width).Out (.inl ()) × (permutationRuntime width σ).D)
      ((QuantumRandomPermutationOracles width).In (.inl ()) × (permutationRuntime width σ).D) ℂ :=
  basisMatrix ((permutationOracle width σ).prodCongr (Equiv.refl Unit))

/-- The slot permutation, from the input register of the port to its output register. -/
def portPerm (σ : Equiv.Perm Model.KeccakState) :
    PortReg width ≃ (QuantumRandomPermutationOracles width).Out (.inl ()) :=
  permutationOracle width σ

/-- The unique classical result of a call of the superposition port. -/
def portResult : (QuantumRandomPermutationOracles width).Result (.inl ()) := ()

/-- The step of the superposition port is the Kraus map of the basis matrix of the slot
permutation, beside the runtime register. -/
theorem permutationRuntime_step_branch (σ : Equiv.Perm Model.KeccakState) (r : Unit) :
    ((permutationRuntime width σ).step (.inl ())).branch r = MatrixMap.conj (portMatrix σ) := by
  change ((SubInstrument.relabel (permutationOracle width σ)).frame Unit).branch r = _
  rw [SubInstrument.frame_relabel, SubInstrument.branch_relabel]
  rfl

theorem branch_run₂_callBasis_eq_sum {β : Type} [DecidableEq β] (σ : Equiv.Perm Model.KeccakState)
    (B : QReg) (a : PortReg width)
    (read : (QuantumRandomPermutationOracles width).Out (.inl ()) →
      (QuantumRandomPermutationOracles width).Result (.inl ()) → β) (c : β) :
    ((permutationRuntime width σ).run₂ .instruments
      (QComp.callBasis (spec := QuantumRandomPermutationOracles width) (.inl ()) B a read)).branch c =
      ∑ o, if read o () = c then MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ
        (portMatrix σ).submatrix (fun d ↦ (o, d)) fun d ↦ (a, d))
        else 0 := by
  rw [QComp.run₂_callBasis, DSubInstrument.branch_bind_unit]
  erw [DSubInstrument.branch_bind_unit]
  rw [SubInstrument.bind_pure,
    (permutationRuntime width σ).queryStep_branch_eq_conj (permutationRuntime_step_branch σ ())]
  simp only [QComp.callBasisPrep, QComp.callBasisMeasure, DSubInstrument.branch_bind_unit,
    DSubInstrument.branch_bind_bind_unit_ret, DSubInstrument.classical,
    DSubInstrument.branch_map_apply_univ, cast_eq, dite_eq_ite,
    DSubInstrument.branch_frame_apply,
    DSubInstrument.branch_ofKraus_apply, SubInstrument.branch_relabel, ite_true,
    Fintype.sum_unique, ← Finset.sum_filter, MatrixMap.amplify_sum, MatrixMap.amplify_comp,
    MatrixMap.amplify_conj, ← MatrixMap.conj_mul]
  refine LinearMap.ext fun ρ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  simp only [← LinearMap.comp_apply, ← MatrixMap.conj_mul]
  refine congrArg (MatrixMap.conj · ρ) ?_
  have hR : ((single a (default : Unit) (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) *
      basisMatrix (Equiv.uniqueProd B Unit).symm) ⊗ₖ (1 : Matrix (permutationRuntime width σ).D (permutationRuntime width σ).D ℂ) =
      basisMatrix fun x : B × (permutationRuntime width σ).D ↦ ((a, x.1), x.2) := by
    ext ⟨⟨i, b⟩, d⟩ ⟨b', d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply]
    split_ifs <;> simp_all
  have hL : (basisMatrix (Equiv.uniqueProd B Unit) ⊗ₖ (1 : Matrix (permutationRuntime width σ).D (permutationRuntime width σ).D ℂ)) *
      ((single () o (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix (permutationRuntime width σ).D (permutationRuntime width σ).D ℂ)) =
      (basisMatrix fun x : B × (permutationRuntime width σ).D ↦ ((o, x.1), x.2))ᴴ := by
    ext ⟨b, d⟩ ⟨⟨i, b'⟩, d'⟩
    simp only [kroneckerMap_apply, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type, basisMatrix_apply, conjTranspose_apply]
    split_ifs <;>
      simp_all only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, not_and,
        and_imp, Finset.univ_unique, PUnit.default_eq_unit, Equiv.coe_uniqueProd, mul_ite,
        mul_one, mul_zero, ↓reduceIte, Finset.sum_ite_eq', Finset.sum_ite_irrel,
        Finset.sum_const, Finset.card_singleton, one_smul, smul_zero,
        star_zero, star_one, ite_eq_right_iff, one_ne_zero, imp_false, ite_self,
        not_true_eq_false]
    tauto
  rw [hR, ← Matrix.mul_assoc, hL]
  simp only [Matrix.mul_assoc]
  rw [← basisMatrix_comp, basisMatrix_equiv_eq_conjTranspose (QuantumRuntime.queryEquivOut _ _ _),
    ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← basisMatrix_comp, ← Matrix.mul_assoc,
    conjTranspose_basisMatrix_mul_mul_basisMatrix]
  ext ⟨b, d⟩ ⟨b', d'⟩
  simp [QuantumRuntime.queryEquivOut, Matrix.one_apply]

/-- The block of the port matrix at the output `o` and the input `a` is one where `o` is the
permuted input and zero elsewhere. -/
theorem portMatrix_submatrix [DecidableEq ((QuantumRandomPermutationOracles width).Out (.inl ()))]
    (σ : Equiv.Perm Model.KeccakState) (o a : PortReg width) :
    (portMatrix σ).submatrix (fun d ↦ (o, d)) (fun d ↦ (a, d)) =
      if portPerm σ a = o then 1 else 0 := by
  have key : ((permutationOracle width σ).prodCongr (Equiv.refl Unit) (a, ()) = (o, ())) ↔
      portPerm σ a = o :=
    ⟨fun h' ↦ congrArg Prod.fst h', fun h' ↦ Prod.ext h' rfl⟩
  ext ⟨⟩ ⟨⟩
  change (basisMatrix ((permutationOracle width σ).prodCongr (Equiv.refl Unit)) :
      Matrix ((Fin width → Slot) × Unit) ((Fin width → Slot) × Unit) ℂ) (o, ()) (a, ()) = _
  rw [basisMatrix_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (key.mp h1.symm)).elim
  · exact (h1 (key.mpr h2).symm).elim
  · rfl

/-- **A basis call of the superposition port at a fixed permutation** returns the reading of
the permuted basis input with certainty and leaves the held register untouched. -/
theorem run₂_callBasis_inl {β : Type} (σ : Equiv.Perm Model.KeccakState) (B : QReg)
    (a : PortReg width)
    (read : (QuantumRandomPermutationOracles width).Out (.inl ()) →
      (QuantumRandomPermutationOracles width).Result (.inl ()) → β) :
    (permutationRuntime width σ).run₂ .instruments
      (QComp.callBasis (spec := QuantumRandomPermutationOracles width) (.inl ()) B a read) =
      SubInstrument.pure (read (portPerm σ a) portResult) := by
  classical
  refine DSubInstrument.ext (funext fun c ↦ ?_)
  rw [branch_run₂_callBasis_eq_sum, SubInstrument.branch_pure,
    Finset.sum_eq_single (portPerm σ a)]
  · rw [portMatrix_submatrix]
    simp only [↓reduceIte]
    rw [Matrix.one_kronecker_one, MatrixMap.conj_one]
    have hr : read (portPerm σ a) () = read (portPerm σ a) portResult := rfl
    by_cases h : read (portPerm σ a) portResult = c
    · simp only [hr, h, ↓reduceIte, Pi.single_eq_same]
    · simp only [hr, h, ↓reduceIte]
      rw [Pi.single_eq_of_ne (Ne.symm h)]
  · intro o _ ho
    rw [portMatrix_submatrix]
    simp only [Ne.symm ho, ↓reduceIte, Matrix.kronecker_zero, MatrixMap.conj_zero, ite_self]
  · simp

end leanSphincs.QuantumSanity
