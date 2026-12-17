module

public import Proof.Quantum.Parallel.Operator
public import Proof.Quantum.Parallel.Backward
public import Proof.Quantum.StaticWave.Exposure

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

private theorem potential_pre {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] (K : Matrix D D ℂ)
    (e : A ≃ B) (ρ : SubState (A × D)) :
    potential K (((SubInstrument.relabel e).frame D).post ρ ()).matrix ≤ potential K ρ.matrix := by
  have h := tsum_potential_frame_le K (SubInstrument.relabel e) ρ.posSemidef
  rw [tsum_fintype, Fintype.sum_unique] at h
  exact h

variable {X Z S M V : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [Fintype V] [Nonempty V]
  [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  {A : QReg} {N : ℕ} (m₀ : Finset S × M) (i : Fin N → Unit) (E : QReg)
  (e : A ≃ Parallel.reg N (Parallel.wiresOf Z X) i × E) (ρ : SubState (A × Reg X Z S M))

/-- The target remains fixed during the whole layer. Mix the resulting inequalities
only after the post-state has been identified with the joint matrix action. -/
theorem forecast_layer (B : Multiset V → Set (Reg X Z S M)) (d : Multiset V) (s : ℕ)
    (r : Multiset V → ℝ≥0∞)
    (hg : ∀ (t : Multiset V) (σ : SubState (Lane N Z X E × Reg X Z S M)),
      potential (hwProjector (B t)) (MatrixMap.conj
        (serialOp (P := N) (E := E) ((spongeHardwired X Z (hwEmpty X Z) m₀).U .h) N)
        σ.matrix) ^ (2⁻¹ : ℝ) ≤ potential (hwProjector (B t)) σ.matrix ^ (2⁻¹ : ℝ) +
          ((N : ℝ≥0∞) * r t * ENNReal.ofReal σ.matrix.trace.re) ^ (2⁻¹ : ℝ)) :
    predicted (A := QReg.of (Parallel.reg N (Parallel.wiresOf Z X) i × E)) B d s
        (flow (fun _ : Unit ↦ .h) (runtimeR m₀)
          (Parallel.callMacro (R := Parallel.wiresOf Z X) i E e) ρ ()) ^ (2⁻¹ : ℝ) ≤
      predicted B d s ρ ^ (2⁻¹ : ℝ) +
        (N : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (forecast r d s * wt ρ) ^ (2⁻¹ : ℝ) := by
  let O := directOf (fun _ : Unit ↦ .h) (runtimeR (X := X) (Z := Z) m₀)
  have he := Parallel.layer_matrix (Z := Z) (X := X) O i
    ((spongeHardwired X Z (hwEmpty X Z) m₀).U .h)
    (fun _ ↦ spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ .h ()) E e ρ
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2⁻¹),
    mul_comm (N : ℝ≥0∞), ← forecast_mul, ← forecast_mul]
  refine forecast_two fun t ↦ ?_
  let u := d + (List.ofFn t : Multiset V)
  let σ := ((SubInstrument.relabel e).frame (Reg X Z S M)).post ρ ()
  have ht : σ.matrix.trace = ρ.matrix.trace := by
    dsimp only [σ]
    rw [DSubInstrument.matrix_post, SubInstrument.frame_relabel,
      SubInstrument.trace_relabel_branch_apply]
  refine (congrArg (fun m ↦ potential (hwProjector (B u)) m ^ (2⁻¹ : ℝ)) he).trans_le ?_
  refine (hg u σ).trans (add_le_add (ENNReal.rpow_le_rpow
    (potential_pre (hwProjector (B u)) e ρ) (by positivity)) ?_)
  rw [ht, mul_assoc, mul_comm (N : ℝ≥0∞)]
  exact le_rfl

end leanSphincs.QuantumGame.StaticWave.Cut
