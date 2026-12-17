module

public import Proof.Quantum.Read.Sqrt

@[expose] public section

/-!
# The graded event bound with the refined read cost

ReadCost's refined read cost `readCost S c σ` is valid on states with no decompressed `⊥` at the
read cell; its total form `readCostT` is `⊤` elsewhere. Along every run of the hardwired runtime
from `(∅, W₀, m₀)` no call is presented such a state (`forallQueries_noBot_of_steps`), so the
summed costs agree (`totalWeight_hwCost_readCostT_eq`), and the graded event bound holds with
`readCost` (`eventWeight_spongeHardwiredRuntime_le_readCost`):

  `w ≤ (∑ₙ √(6 εₙ) + √(∑ readCost + ∑ dP))²`.

* **Only the presented operators matter** (`queryWeight_eq_of_forallQueries`,
  `totalWeight_eq_of_forallQueries`, `totalWeight_le_of_forallQueries`).
-/

open Matrix IPFunctor
open scoped ENNReal Kronecker ComplexOrder

universe u v w u₁ v₁

namespace Quantum.Sponge

open Quantum QuantumRuntime

/-! ## Weights on the presented operators -/

section congr

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **Only the presented operators matter for the weights**: two weights that agree on the
inputs of the calls satisfying `P` give the same weights to a program whose calls all satisfy
`P`. -/
theorem queryWeight_eq_of_forallQueries
    {P : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i E σ, P i E σ →
      w i (MatrixMap.traceRight (spec.In i × R.D) E σ) =
        w' i (MatrixMap.traceRight (spec.In i × R.D) E σ))
    (x : QuantumComp L spec Ω A) (ρ : Matrix (A × R.D) (A × R.D) ℂ)
    (hx : R.ForallQueries I P x ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w' x ρ j := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => rfl
  | primBind _ o k ih =>
    simp only [queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b _ (hx b) j
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero =>
      simp only [queryWeight_queryBind_zero]
      exact hw i E _ hx.1
    | succ j =>
      simp only [queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦ ih r _ (hx.2 r) j

/-- `queryWeight_eq_of_forallQueries` summed over the calls. -/
theorem totalWeight_eq_of_forallQueries
    {P : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i E σ, P i E σ →
      w i (MatrixMap.traceRight (spec.In i × R.D) E σ) =
        w' i (MatrixMap.traceRight (spec.In i × R.D) E σ))
    (x : QuantumComp L spec Ω A) (ρ : Matrix (A × R.D) (A × R.D) ℂ)
    (hx : R.ForallQueries I P x ρ) :
    R.totalWeight I w x ρ = R.totalWeight I w' x ρ :=
  tsum_congr fun j ↦ queryWeight_eq_of_forallQueries R I hw x ρ hx j

/-- **Weights compared on the presented operators**: if every operator a call satisfying `P` is
presented has (after tracing out the rest) the property `Ok`, and `w ≤ w'` on the positive
semidefinite operators with `Ok`, the total weights compare along a program whose calls all
satisfy `P`. -/
theorem totalWeight_le_of_forallQueries
    (Ok : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → Prop)
    {P : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    (hP : ∀ i E σ, P i E σ → Ok i (MatrixMap.traceRight (spec.In i × R.D) E σ))
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i σ, σ.PosSemidef → Ok i σ → w i σ ≤ w' i σ)
    (x : QuantumComp L spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hx : R.ForallQueries I P x ρ) :
    R.totalWeight I w x ρ ≤ R.totalWeight I w' x ρ := by
  classical
  calc R.totalWeight I w x ρ
      = R.totalWeight I (fun i σ ↦ if Ok i σ then w i σ else w' i σ) x ρ :=
        totalWeight_eq_of_forallQueries R I
          (fun i E σ hσ ↦ (ite_eq_left (hP i E σ hσ)).symm) x ρ hx
    _ ≤ R.totalWeight I w' x ρ :=
        tsum_le_tsum fun j ↦ R.queryWeight_mono I (fun i σ hσ ↦ by
          split_ifs with h
          · exact hw i σ hσ h
          · exact le_rfl) x hρ j

end congr

/-! ## The refined read cost along the hardwired runtime -/

section refined

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **The total refined read cost is finite along the runs**: from an operator with no
decompressed `⊥`, the read ports of the hardwired runtime are never presented a state with a
decompressed `⊥`, so the summed costs `readCostT` and `readCost` agree. -/
theorem totalWeight_hwCost_readCostT_eq (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (W₀ : Hw X Z) (m₀ : M)
    (dP : HwProg X Z → Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ → ℝ≥0∞)
    (I : L.Interp) (x : QuantumComp L (hwSpec X Z M) W A)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hρ : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    (spongeHardwiredRuntime X Z W₀ m₀).totalWeight I (hwCost (readCostT S) dP) x ρ =
      (spongeHardwiredRuntime X Z W₀ m₀).totalWeight I (hwCost (readCost S) dP) x ρ := by
  refine totalWeight_eq_of_forallQueries _ I (fun i E σ hσ ↦ ?_) x ρ
    (forallQueries_noBot_of_steps I W₀ m₀ _ (stepsKeepNoBot_spongeHardwiredRuntime W₀ m₀) x hρ)
  rcases i with (i | c) | c
  · rfl
  · exact ite_eq_left_of_eq_true _ _ (eq_true (readNoBot_of_noBot c hσ))
  · rfl

/-- **The graded event bound for the hardwired runtime with the refined read cost.** Under the
hypotheses of `eventWeight_spongeHardwiredRuntime_le`, the read ports cost `readCost S`: a read
port's cost has no term for the recorded cells whose value does not flip the event. -/
theorem eventWeight_spongeHardwiredRuntime_le_readCost (S : Set (HwReg X Z M))
    [DecidablePred (· ∈ S)] (hup : ∀ W m, UpClosed (slice S W m)) (W₀ : Hw X Z) (m₀ : M)
    (hempty : ((Database.empty, Database.empty, Database.empty), W₀, m₀) ∉ S) {q K : ℕ}
    (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < q, ε n ≠ ⊤)
    (hε : ∀ n < q, ∀ W m, FreshBound (slice S W m) (n + K + 1) (ε n))
    (dP : HwProg X Z → Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ → ℝ≥0∞)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, QuantumRuntime.potential (hwProjector S)
      (MatrixMap.conj (hwProgKraus c r) σ) ≤ QuantumRuntime.potential (hwProjector S) σ + dP c σ)
    (I : L.Interp) (x : QuantumComp L (hwSpec X Z M) W A)
    (hxq : IFreeM.IsChargeBound x (portCharge fun i ↦ if hwCls i then 0 else 1) q)
    (hxK : IFreeM.IsChargeBound x (portCharge fun i ↦ if hwCls i then 1 else 0) K)
    (ρ : SubState A) :
    (spongeHardwiredRuntime X Z W₀ m₀).eventWeight I (hwProjector S) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime X Z W₀ m₀).init.matrix) ≤
      (∑ n ∈ Finset.range q, (6 * ε n) ^ (2⁻¹ : ℝ) +
        (spongeHardwiredRuntime X Z W₀ m₀).totalWeight I (hwCost (readCost S) dP) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime X Z W₀ m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h := eventWeight_spongeHardwiredRuntime_le S hup W₀ m₀ hempty ε hεtop hε (readCostT S) dP
    (fun c σ hσ ↦ potential_hwReadKraus_le_refinedT S c σ hσ) hdP I x hxq hxK ρ
  refine h.trans_eq (congrArg
    (fun t ↦ (∑ n ∈ Finset.range q, (6 * ε n) ^ (2⁻¹ : ℝ) + t ^ (2⁻¹ : ℝ)) ^ 2) ?_)
  exact totalWeight_hwCost_readCostT_eq S W₀ m₀ dP I x (noBot_init W₀ m₀ ρ.matrix)

end refined

end Quantum.Sponge

end
