module

public import Proof.Qrpm.Parallel.Block
public import Proof.Qrpm.Parallel.Round

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime Round
open scoped ENNReal Classical ComplexOrder

variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {P C : ℕ} {r : ℝ≥0∞}

/-- Growth is linear on the whole grade subspace, including its off-diagonal blocks.
The mass assertion needs only positive inputs. -/
def BareRule {M : Type} [Fintype M] [DecidableEq M] (P C : ℕ)
    (B : Set (HwReg X Z M)) (r : ℝ≥0∞) : Prop :=
  ∀ (b : Fin P → SpongePort) (n : ℕ), n + P ≤ C →
    ∀ ρ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ,
    QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic n) ρ →
    let σ := MatrixMap.conj (layerKraus2 X Z M P b ()) ρ
    QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic (n+P)) σ ∧
    (ρ.PosSemidef → potential (hwProjector B) σ ^ (2⁻¹ : ℝ) ≤
      potential (hwProjector B) ρ ^ (2⁻¹ : ℝ) + (P * r * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ))

private theorem framed_grade {ψ : QuantumOracleSpec.{0,0}} (R : QuantumRuntime ψ)
    (g : R.D → ℕ) {A : QReg} {n k : ℕ} (i : ψ.Port) (E : QReg) (e : A ≃ ψ.In i × E)
    (ρ : SubState (A × R.D)) (b : ψ.Result i)
    (h : ∀ τ : Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ,
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) τ →
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic k) ((R.step i).branch b τ))
    (hs : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) ρ.matrix) :
    QuerySupportedOn (fun a ↦ g a.2) (Set.Iic k) ((R.queryStep i E e).post ρ b).matrix := by
  rw [DSubInstrument.matrix_post, queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₁ := (hs.branch_relabel (queryEquivIn e R.D)).imp
    (q' := fun a : (ψ.In i × R.D) × E ↦ g a.1.2) (S' := Set.Iic n) fun a ha ↦ by
      obtain ⟨_, rfl⟩ := (queryEquivIn e R.D).surjective a
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  have h₂ := QuerySupportedOn.amplify_fst (q := fun a : ψ.In i × R.D ↦ g a.2)
    (q' := fun a : ψ.Out i × R.D ↦ g a.2) h h₁
  refine (h₂.branch_relabel (queryEquivOut _ R.D E)).imp fun a ha ↦ ?_
  obtain ⟨_, rfl⟩ := (queryEquivOut _ R.D E).surjective a
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha

private theorem framed_cost {ψ : QuantumOracleSpec.{0,0}} (R : QuantumRuntime ψ)
    (g : R.D → ℕ) (Q : Matrix R.D R.D ℂ) {A : QReg} {n : ℕ} (i : ψ.Port) (E : QReg)
    (e : A ≃ ψ.In i × E) (ρ : SubState (A × R.D)) (b : ψ.Result i)
    (h : ∀ τ : Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ,
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) τ → τ.PosSemidef →
      potential Q ((R.step i).branch b τ) ^ (2⁻¹ : ℝ) ≤
        potential Q τ ^ (2⁻¹ : ℝ) + (r * ENNReal.ofReal τ.trace.re) ^ (2⁻¹ : ℝ))
    (hs : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic n) ρ.matrix) :
    potential Q ((R.queryStep i E e).post ρ b).matrix ^ (2⁻¹ : ℝ) ≤
      potential Q ρ.matrix ^ (2⁻¹ : ℝ) + (r * wt ρ) ^ (2⁻¹ : ℝ) := by
  have ht := h _ (QuerySupportedOn.callInput (g := g) hs e) (posSemidef_callInput e ρ.posSemidef)
  rw [potential_callInput, trace_callInput] at ht
  rw [DSubInstrument.matrix_post, potential_queryStep]
  exact ht

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  [Nonempty X] [Nonempty Z] (m₀ : Finset S × M)

theorem BareRule.frame {B : Set (HwReg X Z (Finset S × M))} (h : BareRule P C B r)
    {disabled : (mixSpec X Z S M P).Port → ℕ} (hd : ∀ i, disabled (.inl i) ≠ 0) :
    LayerRule (mixR X Z P m₀) (hwProjector B) (fun a ↦ dbGrade a.1) disabled P C (P * r) := by
  intro A i E e ρ n hi hn hg
  cases i with
  | inl i => exact (hd i hi).elim
  | inr b =>
    constructor
    · intro u
      cases u
      exact framed_grade (mixR X Z P m₀) (fun a ↦ dbGrade a.1) (.inr b) E e ρ ()
        (fun τ ht ↦ (h b n hn τ ht).1) hg
    · let v : (mixSpec X Z S M P).Result (.inr b) := ()
      rw [tsum_eq_single v (fun u hu ↦ by cases u; exact (hu rfl).elim)]
      exact framed_cost (mixR X Z P m₀) (fun a ↦ dbGrade a.1) (hwProjector B)
        (.inr b) E e ρ v (fun τ ht ↦ (h b n hn τ ht).2) hg

end leanSphincs.QuantumGame.Parallel.Qrpm
