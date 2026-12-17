module

public import Proof.Quantum.Parallel.Backward
public import Proof.Qrpm.Assembly.BookKeep

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open IPFunctor Paths Core Spec Private Stopped StaticWave QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (m₀ : M) {A B : QReg}

/-- Direct macros leave the entire decompressed support invariant, not just the registry. -/
theorem keepsD_flow (x : QComp (spec (spongeIn X Z)) A B Unit)
    (hs : IFreeM.IsChargeBound x (charge signing) 0) (ρ : SubState (A × Store p M)) :
    KeepsD p (B := B) ρ (Cut.flow id (oracle p m₀) x ρ ()) := by
  intro G hG
  exact Cut.flow_preserve id (oracle p m₀) (Q := fun σ ↦ Qrom.Assembly.Trial.DSupp G σ)
    (fun _ hf ↦ Qrom.Assembly.Trial.DSupp.tsum hf)
    (fun o b σ h ↦ keepsD_prim p o σ b G h)
    (fun i E e σ h ↦ keepsD_sponge p (∅, m₀) i E e σ G h) x hs ρ hG

/-- The live grade pays the scalar charge of the macro, independently of its search cost. -/
theorem graded_flow (π : Equiv.Perm (X × Z)) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) (x : QComp (spec (spongeIn X Z)) A B Unit)
    {k n : ℕ} (hs : IFreeM.IsChargeBound x (charge signing) 0)
    (hd : IFreeM.IsChargeBound x (charge direct) k) (ρ : SubState (A × Store p M))
    (hρ : Trial.Graded π p (material p P T) y f n ρ) :
    Trial.Graded π p (material p P T) y f (n+k) (B := B) (Cut.flow id (oracle p m₀) x ρ ()) := by
  let _ := p.params
  induction x using QuantumComp₂.inductionOn generalizing k n with
  | pure A a =>
    cases a
    rw [SubState.ext (Cut.flow_matrix_pure id (oracle p m₀) ρ)]
    exact Trial.graded_mono π p (material p P T) y f (Nat.le_add_right ..) hρ
  | primBind A B o g ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hs hd
    unfold Trial.Graded
    erw [Cut.flow_matrix_prim id (oracle p m₀) o g ρ ()]
    refine QuerySupportedOn.tsum fun b ↦ ?_
    have hb := graded_prim π p P T y f o b (M := M) (ρ := ρ) hρ
    exact ih b (k := k) (n := n) (hs.2 (ULift.up b)) (hd.2 (ULift.up b))
      (((LocalSig.Interp.instruments o).frame (oracle p m₀).D).post ρ b) hb
  | queryBind A B i E e g ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hs hd
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 hs.1).elim
    | direct i =>
      have hk : 1 ≤ k := hd.1
      have hg := graded_sponge π p P T y f (∅,m₀) i E e hρ
      rw [show n+k = n+1+(k-1) by omega]
      unfold Trial.Graded
      erw [Cut.flow_matrix_direct id (oracle p m₀) i E e g ρ ()]
      refine QuerySupportedOn.tsum fun r ↦ ?_
      cases r
      exact ih () (hs.2 (ULift.up ())) (hd.2 (ULift.up ())) _ hg

section forecast

variable {V : Type} [Fintype V] [Nonempty V]

/-- Average over a common future stream only after fixing its current target. -/
theorem predicted_macro (C : Multiset V → Set (Store p M)) (rate : Multiset V → ℝ≥0∞)
    (d : Multiset V) (n : ℕ) (c : ℝ≥0∞) (ρ : SubState (A × Store p M))
    (σ : SubState (B × Store p M))
    (h : ∀ v, Cut.mass (C v) σ ^ (2⁻¹ : ℝ) ≤ Cut.mass (C v) ρ ^ (2⁻¹ : ℝ) +
      c * (rate v * Cut.wt ρ) ^ (2⁻¹ : ℝ)) :
    Cut.predicted C d n σ ^ (2⁻¹ : ℝ) ≤ Cut.predicted C d n ρ ^ (2⁻¹ : ℝ) +
      c * (Cut.forecast rate d n * Cut.wt ρ) ^ (2⁻¹ : ℝ) := by
  have hm (z : ℝ≥0∞) : c * z ^ (2⁻¹ : ℝ) = (z * c^2) ^ (2⁻¹ : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Grades.rpow_inv_two_sq, mul_comm]
  rw [hm, ← Cut.forecast_mul, ← Cut.forecast_mul]
  exact Cut.forecast_two fun t ↦ (h _).trans_eq (congrArg (_ + ·) (hm _))

end forecast
end leanSphincs.QuantumGame.Qrpm.Book
