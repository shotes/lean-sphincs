module

public import Proof.Qrpm.Parallel.MacroBridge
public import Proof.Qrpm.Parallel.MacroConj
public import Proof.Qrpm.Parallel.Weights

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open Matrix _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Round
open scoped ComplexOrder Kronecker ENNReal

variable {A X Z M : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M]
  [AddCommGroup X] [AddCommGroup Z]

/-- The compression transform acts on the database only. Any diagonal observable of the
caller and classical labels commutes with the transform, even off the positive cone. -/
theorem trace_diagonal_compress (f : A × HwReg X Z M → ℂ)
    (hf : ∀ a D D' w, f (a, D, w) = f (a, D', w))
    (σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) :
    (diagonal f * MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) σ).trace =
      (diagonal f * σ).trace := by
  let C := (1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M
  have hc : diagonal f * C = C * diagonal f := by
    ext ⟨a,D,w⟩ ⟨a',D',w'⟩
    rw [diagonal_mul, mul_diagonal]
    by_cases ha : a = a'
    · subst a'
      by_cases hw : w = w'
      · subst w'
        rw [hf a D D' w, mul_comm]
      · simp [C, compressReg, hw]
    · simp [C, ha]
  have ht : Cᴴ * C = 1 := by
    unfold C
    rw [conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_compressReg, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self,
      one_kronecker_one]
  change (diagonal f * MatrixMap.conj C σ).trace = _
  rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.trace_mul_comm _ Cᴴ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.one_mul]

theorem diagMass_compress (T : Set (A × HwReg X Z M))
    (hT : ∀ a D D' w, (a, D, w) ∈ T ↔ (a, D', w) ∈ T)
    (σ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ) (hσ : σ.PosSemidef) :
    diagMass T (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) σ) = diagMass T σ := by
  have hc : (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) σ).PosSemidef :=
    hσ.mul_mul_conjTranspose_same _
  rw [← ofReal_trace_setProj_mul T hc,
    ← ofReal_trace_setProj_mul T hσ, setProj, trace_diagonal_compress]
  intro a D D' w
  by_cases h : (a, D, w) ∈ T
  · simp [h, (hT a D D' w).mp h]
  · simp [h, mt (hT a D D' w).mpr h]

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem spongeMass_compress (Hh : Set Z) (Hk Hk' : Set X) (i : (recHwSpec X Z S M).Port)
    (σ : St X Z S M ((recHwSpec X Z S M).In i)) (hσ : σ.PosSemidef) :
    spongeMass (S := S) (M' := M) Hh Hk Hk' i (MatrixMap.conj
      ((1 : Matrix ((recHwSpec X Z S M).In i) ((recHwSpec X Z S M).In i) ℂ) ⊗ₖ
        compressReg X Z (Finset S × M)) σ) = spongeMass Hh Hk Hk' i σ := by
  rw [spongeMass, portMass_eq_diagMass]
  refine diagMass_compress _ ?_ σ hσ
  split
  · rcases i with (((p | r) | j) | l)
    · cases p <;> exact fun _ _ _ _ ↦ Iff.rfl
    · cases r <;> exact fun _ _ _ _ ↦ Iff.rfl
    · exact fun _ _ _ _ ↦ Iff.rfl
    · exact fun _ _ _ _ ↦ Iff.rfl
  · exact fun _ _ _ _ ↦ Iff.rfl

variable (S M) in
theorem mixLaneMass_compress (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) (i : (mixSpec X Z S M P).Port)
    (σ : St X Z S M ((mixSpec X Z S M P).In i)) (hσ : σ.PosSemidef) :
    mixLaneMass S M P Hh Hk Hk' i (MatrixMap.conj
      ((1 : Matrix ((mixSpec X Z S M P).In i) ((mixSpec X Z S M P).In i) ℂ) ⊗ₖ
        compressReg X Z (Finset S × M)) σ) = mixLaneMass S M P Hh Hk Hk' i σ := by
  cases i with
  | inl i => exact spongeMass_compress Hh Hk Hk' i σ hσ
  | inr b =>
    exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin P)) = _) fun j _ ↦
      diagMass_compress (laneSet Hh Hk Hk' b j)
      (fun _ _ _ _ ↦ Iff.rfl) σ hσ

theorem directWeight_compress (m₀ : Finset S × M) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (QuantumGame.spec (spongeIn X Z)).Port) (σ : St X Z S M ((QuantumGame.spec (spongeIn X Z)).In i))
    (hσ : σ.PosSemidef) :
    directWeight (runtimeR m₀) (spongeMass Hh Hk Hk') i (MatrixMap.conj
      ((1 : Matrix ((QuantumGame.spec (spongeIn X Z)).In i) ((QuantumGame.spec (spongeIn X Z)).In i) ℂ) ⊗ₖ
        compressReg X Z (Finset S × M)) σ) = directWeight (runtimeR m₀) (spongeMass Hh Hk Hk') i σ := by
  cases i with
  | sign => rfl
  | direct p => exact spongeMass_compress Hh Hk Hk' (.inl (.inl (.inl p))) σ hσ

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
