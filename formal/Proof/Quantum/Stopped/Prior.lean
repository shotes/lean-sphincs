module

public import VCVio.Quantum.Comp.GradedRuntime
public import Proof.Quantum.Hybrid.Graded

@[expose] public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Stopped.Prior

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
open _root_.Quantum.Sponge

/-- A per-port record charge. In particular the cost of an entire stopped read can be
zero when its newly visited cells are excluded from the grade at the next request. -/
def Growth {S : QuantumOracleSpec.{0,0}} (R : QuantumRuntime S) (g : R.D → ℕ)
    (cost : S.Port → ℕ) : Prop :=
  ∀ i r t (σ : Matrix (S.In i × R.D) (S.In i × R.D) ℂ),
    QuerySupportedOn (fun a ↦ g a.2) (Set.Iic t) σ →
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic (t + cost i)) ((R.step i).branch r σ)

variable {S : QuantumOracleSpec.{0,0}} {R : QuantumRuntime S} {g : R.D → ℕ}
  {cost : S.Port → ℕ} {A : QReg}

theorem Growth.query (h : Growth R g cost) {t : ℕ} (i : S.Port) (E : QReg)
    (ℓ : A ≃ S.In i × E) (r : S.Result i) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hs : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic t) ρ) :
    QuerySupportedOn (fun a ↦ g a.2) (Set.Iic (t + cost i)) ((R.queryStep i E ℓ).branch r ρ) := by
  rw [queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (hs.branch_relabel (queryEquivIn ℓ R.D)).imp
    (q' := fun a : (S.In i × R.D) × E ↦ g a.1.2) (S' := Set.Iic t) fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (queryEquivIn ℓ R.D).surjective a
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  have h₂ := QuerySupportedOn.amplify_fst (q := fun a : S.In i × R.D ↦ g a.2)
    (q' := fun a : S.Out i × R.D ↦ g a.2) (h i r t) h₁
  refine (h₂.branch_relabel (queryEquivOut _ R.D E)).imp fun a ha ↦ ?_
  obtain ⟨_, rfl⟩ := (queryEquivOut _ R.D E).surjective a
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha

variable {L : LocalSig.{0,0}} {X : QReg → Type} (I : L.Interp)

/-- Only *reachable* grades need a trace inequality. `n` counts compared calls,
independently of the charge `cost` that controls the support of the database. -/
theorem nth_le (growth : Growth R g cost) (cls : S.Port → Bool)
    (w : ∀ i, Matrix (S.In i × R.D) (S.In i × R.D) ℂ → ℝ≥0∞) {δ : ℝ≥0∞} {T : ℕ}
    (localBound : ∀ i, cls i = false → ∀ σ, σ.PosSemidef →
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic T) σ → w i σ ≤ δ * ENNReal.ofReal σ.trace.re)
    (x : QuantumComp L S X A) {q : ℕ} (hx : IFreeM.IsChargeBound x (portCharge cost) q)
    {t : ℕ} (ht : t + q ≤ T) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hs : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic t) ρ) (n : ℕ) :
    kindWeight R I cls w x ρ n ≤ δ * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp.inductionOn generalizing n q t with
  | pure _ _ => rw [kindWeight_pure]; exact zero_le
  | primBind _ o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at hx
    rw [kindWeight_primBind]
    refine (tsum_le_tsum fun b ↦ ih b (hx b) ht (((I o).frame R.D).posSemidef_branch_apply b hρ)
      (QuerySupportedOn.amplify_snd (q := g) hs _) n).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((((I o).frame R.D).isCPTNIFamily).tsum_ofReal_trace_re_le hρ) _
  | queryBind _ i E ℓ k ih =>
    rw [isChargeBound_portCharge_queryBind_iff] at hx
    have go (j : ℕ) := (tsum_le_tsum fun r ↦ ih r (hx.2 r)
      (show t + cost i + (q - cost i) ≤ T by omega)
      ((R.queryStep i E ℓ).posSemidef_branch_apply r hρ) (growth.query i E ℓ r hs) j)
    have cont (j : ℕ) : (∑' r, kindWeight R I cls w (k r) ((R.queryStep i E ℓ).branch r ρ) j) ≤
        δ * ENNReal.ofReal ρ.trace.re := by
      refine (go j).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right ((R.queryStep i E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ) _
    cases hi : cls i with
    | true => rw [kindWeight_queryBind_cls R I cls i hi]; exact cont _
    | false =>
      cases n with
      | succ n => rw [kindWeight_queryBind_succ R I cls i hi]; exact cont _
      | zero =>
        rw [kindWeight_queryBind_zero R I cls i hi]
        simpa using localBound i hi _ (posSemidef_callInput ℓ hρ)
          ((hs.callInput ℓ).mono (Set.Iic_subset_Iic.mpr (by omega)))

end leanSphincs.QuantumGame.Stopped.Prior
