module

public import Proof.Qrpm.Assembly.MassPrior
public import Proof.Qrom.Assembly.MassBudget
public import Proof.Quantum.StaticWave.Support

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Mass

open IPFunctor StaticWave _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]

private theorem read_le (h : Set Z) (k k' : Set X) (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M)))
      ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M))) ℂ) :
    readMass h k k' i σ ≤ portMass (fun i ↦ Qrom.Mass.readPort i = true) h k k' i σ := by
  rcases i with (((_ | _ | _) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)) | c) | T
  all_goals exact le_rfl

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type} [MeasurableSpace β]
  (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
  (hy : Disc y ∅) (q c : ℕ)
  (hq : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
    if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) (6*q))
  (hc : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
    if Qrom.Mass.readPort (X := X) (Z := Z) (S := S) (M' := M) i then 1 else 0) c)
  (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
  (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments (invSupp (runtimeR m₀) Support.observe (inv v))
    (realizeT v y) ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
  (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
  (src : Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
include hy hs src

private theorem mass_bound (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q]
    (ho : ∀ i, Q i → Support.observe i) {n : ℕ}
    (hN : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦ if Q i then 1 else 0) n) :
    uavg (fun v ↦ (runtimeR m₀).totalWeight .instruments (portMass Q (H v) (K v) (K' v))
      (realizeT v y) ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤
      n * κ := by
  let ρ := (SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init
  let e : ((s : S) → D s) ≃ Unit × ((s : S) → D s) := (Equiv.punitProd _).symm
  unfold uavg
  refine avg_le_of_sum_le e _ _ fun _ ↦ ?_
  have hv := fun j ↦ (viewBy_runtimeR_of_disc .instruments m₀ y ∅ hy (fun _ ↦ ρ.matrix)
    (lazy_const (D := D) _ ρ.matrix) (fun _ ↦ suppAt_empty _ _) j).viewByOn (fun i ↦ i.isLeft = true)
  exact (sum_totalWeight_portMass_runtimeR_le_inv .instruments Q m₀ (fun r ↦ r.2.2.1)
    (fun v ↦ realizeT v y) (fun _ ↦ ρ.matrix) (fun _ ↦ ρ.posSemidef) hv inv
    (fun v ↦ (hs v).mono _ fun i _ _ h hi ↦ h (ho i hi)) H K K' κ src hN).trans
      (Qrom.Mass.sum_mul_trace_le _ _ (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one) _)

include hq hc

/-- With the records and the hidden values in the same coordinates, the graded
comparison needs only the actual sponge and read ports. Programs are free. -/
theorem single_hybrid (L : ((s : S) → D s) → Hw X Z)
    (hL : ∀ v, Covers (L v) (H v) (K v) (K' v)) (E : Set β) (hE : MeasurableSet E) :
    uavg (fun v ↦ (runtime1R X Z (L v) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E) ≤
    (uavg (fun v ↦ (runtimeR (X := X) (Z := Z) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E) ^ (2⁻¹ : ℝ) + hybTermS q κ (c * κ))^2 := by
  have hμ := mass_bound m₀ y hy inv hs H K K' κ src (SpongeQ X Z S M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h)
    (n := 6*q) (fun v ↦ by rw [← spongeCharge_eq]; exact hq v)
  have hν := mass_bound m₀ y hy inv hs H K K' κ src (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h) hc
  have hread := (uavg_mono fun v ↦ totalWeight_le_totalWeight (runtimeR m₀) .instruments
    (fun i σ _ ↦ read_le (H v) (K v) (K' v) i σ) (realizeT v y)
    ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef).trans hν
  have h := uavg_win_runtime1R_le_graded_total .instruments L H K K' hL m₀
    (fun v ↦ realizeT v y) (fun _ ↦ SubState.basis ()) (fun _ ↦ (QuantumComp₂.leafEquiv B β).symm)
    hE (6*q) hq _ _ hμ hread
  have he (R : ((s : S) → D s) → QuantumRuntime (recHwSpec X Z S M)) :
      uavg (fun v ↦ (R v).evalDist₂ .instruments (realizeT v y) (SubState.basis ()) E) =
      uavg (fun v ↦ (R v).evalDistMap .instruments (realizeT v y) (SubState.basis ())
        (QuantumComp₂.leafEquiv B β).symm E) :=
    congrArg uavg (funext fun _ ↦ congrArg (· E) (QuantumRuntime.evalDist₂_eq_evalDistMap _ _ _ _))
  rw [he (fun v ↦ runtime1R X Z (L v) m₀), he (fun _ ↦ runtimeR m₀), hybTermS, ← add_assoc]
  exact h

end leanSphincs.QuantumGame.Qrpm.Mass
