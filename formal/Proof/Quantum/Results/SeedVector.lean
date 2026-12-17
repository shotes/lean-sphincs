module

public import Proof.Quantum.Results.Pack
import Proof.Quantum.Games.Average

/-! # Independent uniform seed draws in the quantum forgery game -/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open _root_.Quantum MeasureTheory OracleComp OracleSpec
open scoped ENNReal

variable {n P : ℕ} {α β : Type}

/-- A seed branch scales the joint state by the seed mass, so the continuation need not be
lossless. -/
private theorem seed_bind (σ : Equiv.Perm Model.KeccakState) (p : Spec.Profile)
    (k : Seed → Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) β)
    [MeasurableSpace β] (E : Set β) (hE : MeasurableSet E) :
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        ((Model.Quantum.runProb (Spec.scheme p).sampleSeed).bind k) (SubState.basis ()) E =
      avg (fun z ↦ (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        (k z) (SubState.basis ()) E) := by
  have coin (z : Seed) :
      ((Model.Quantum.permutationRuntime P σ).run₂ .instruments
        (Model.Quantum.runProb (B := Model.Quantum.UnitRegister) (Spec.scheme p).sampleSeed)).branch z =
        (((Fintype.card Seed : ℝ≥0∞)⁻¹).toReal : ℂ) • LinearMap.id := by
    have h := branch_run₂_toQuantumAt_coinImpl (Model.Quantum.permutationRuntime P σ)
      (B := Model.Quantum.UnitRegister) ($ᵗ Seed) z
    rw [SampleableType.prEvent_uniformSample_eq_singleton] at h
    exact h
  unfold QuantumRuntime.evalDist₂ avg
  rw [QuantumRuntime.run₂_bind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hE,
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [DSubInstrument.outcomeMeasure_apply _ _ hE, DSubInstrument.outcomeMeasure_apply _ _ hE,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [DSubInstrument.matrix_post, coin, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    mul_assoc]

/-- Sequencing one deterministic key computation per uniform seed has the uniform vector law,
including when distinct users draw equal seeds. -/
theorem seed_vector (σ : Equiv.Perm Model.KeccakState) (p : Spec.Profile)
    (g : Seed → Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) α)
    (f : Seed → α)
    (hg : ∀ z, (Model.Quantum.permutationRuntime P σ).run₂ .instruments (g z) =
      SubInstrument.pure (f z))
    (k : (Fin n → α) →
      Model.Quantum.QuantumOracleComp (Model.Quantum.QuantumRandomPermutationOracles P) β)
    (E : Set β) :
    letI : MeasurableSpace β := ⊤
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        ((QComp.pi fun _ : Fin n ↦ do
          let z ← Model.Quantum.runProb (Spec.scheme p).sampleSeed
          g z).bind k) (SubState.basis ()) E =
      avg (fun seeds : Fin n → Seed ↦ (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
        (k (fun i ↦ f (seeds i))) (SubState.basis ()) E) := by
  let : MeasurableSpace β := ⊤
  induction n with
  | zero =>
    rw [QComp.pi_zero, QuantumComp₂.pure_bind]
    refine (avg_const (T := Fin 0 → Seed) _).symm.trans ?_
    refine avg_congr fun seeds ↦ ?_
    rw [show (fun i : Fin 0 ↦ f (seeds i)) = (fun i ↦ i.elim0) from Subsingleton.elim _ _]
  | succ n ih =>
    rw [← avg_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Seed), avg_prod, QComp.pi_succ]
    simp only [QuantumComp₂.bind_eq, QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]
    rw [seed_bind σ p _ E MeasurableSpace.measurableSet_top]
    refine avg_congr fun z ↦ ?_
    rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_bind, hg, SubInstrument.pure_bind]
    refine (ih (fun xs ↦ k (Fin.cons (f z) xs))).trans ?_
    refine avg_congr fun seeds ↦ ?_
    have h : (Fin.cons (f z) (fun i ↦ f (seeds i)) : Fin (n + 1) → α) =
        (fun i ↦ f (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Seed) (z, seeds) i)) := by
      funext i
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> rfl
    rw [h]

end leanSphincs.QuantumGame.ModelBridge
