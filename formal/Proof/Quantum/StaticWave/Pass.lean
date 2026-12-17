module

public import Proof.Quantum.StaticWave.Project
public import Proof.Quantum.Stopped.TranslateCost
public import Proof.Quantum.Stopped.Bytes

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable {S : QuantumOracleSpec.{0,0}} {R : QuantumRuntime S} {g : R.D → ℕ}
  {κ : S.Port → ℕ} {A B : QReg} {α : Type}

/-- Weighted growth for each individual output, even when the computation uses
arbitrarily many weight-zero operations. -/
theorem growth_run (h : Prior.Growth R g κ) {x : QComp S A B α} {n t : ℕ}
    (hx : IFreeM.IsChargeBound x (portCharge κ) n) {ρ : SubState (A × R.D)}
    (hs : QuerySupportedOn (fun m ↦ g m.2) (Set.Iic t) ρ.matrix) (a : α) :
    QuerySupportedOn (fun m ↦ g m.2) (Set.Iic (t+n))
      (((R.run₂ .instruments x).post ρ a).matrix) := by
  classical
  rw [DSubInstrument.matrix_post]
  induction x using QuantumComp₂.inductionOn generalizing n t with
  | pure _ b =>
    rw [run₂_pure]
    by_cases he : a = b
    · subst b
      rw [SubInstrument.branch_pure_self, LinearMap.id_apply]
      exact hs.mono (Set.Iic_subset_Iic.mpr (Nat.le_add_right _ _))
    · rw [SubInstrument.branch_pure_of_ne he]
      exact querySupportedOn_zero _ _
  | primBind _ _ o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    rw [run₂_primBind, DSubInstrument.branch_bind_apply]
    exact QuerySupportedOn.tsum fun b ↦ ih b (hx.2 (ULift.up b))
      (ρ := ((LocalSig.Interp.instruments o).frame R.D).post ρ b)
      (QuerySupportedOn.amplify_snd (q := g) hs _)
  | queryBind _ _ i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    rw [run₂_queryBind, DSubInstrument.branch_bind_apply]
    refine QuerySupportedOn.tsum fun r ↦ ?_
    have hb : κ i ≤ n := hx.1
    have hi := ih r (hx.2 (ULift.up r)) (ρ := (R.queryStep i E e).post ρ r) (h.query i E e r hs)
    exact hi.mono (Set.Iic_subset_Iic.mpr (show t + κ i + (n - κ i) ≤ t+n by omega))

variable {ι : Type} {Θ : Type} [Fintype Θ] [Nonempty Θ]

theorem avg_tsum (f : Θ → ι → ℝ≥0∞) :
    avg (fun θ ↦ ∑' i, f θ i) = ∑' i, avg (fun θ ↦ f θ i) := by
  simp only [avg]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]

theorem root_shift (f j : Θ → ℝ≥0∞) (d : ℝ≥0∞)
    (h : ∀ θ, f θ ^ (2⁻¹ : ℝ) ≤ j θ ^ (2⁻¹ : ℝ) + d) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg j ^ (2⁻¹ : ℝ) + d := by
  have ha := Compare.avg_two f j (fun _ ↦ d^2) (fun θ ↦ by rw [Grades.rpow_inv_two_sq]; exact h θ)
  rwa [avg_const (T := Θ) (d^2), Grades.rpow_inv_two_sq] at ha

theorem through {J : Type} [Fintype J] {Y : ι → Type} [∀ i, Fintype (Y i)]
    (d : DSubInstrument J ι Y) (ρ : SubState J) (f : Θ → ι → ℝ≥0∞) (j : ι → ℝ≥0∞)
    (c : ℝ≥0∞) (h : ∀ r, avg (fun θ ↦ f θ r) ^ (2⁻¹ : ℝ) ≤ j r ^ (2⁻¹ : ℝ) +
        c * wt (d.post ρ r) ^ (2⁻¹ : ℝ)) :
    avg (fun θ ↦ ∑' i, f θ i) ^ (2⁻¹ : ℝ) ≤ (∑' i, j i) ^ (2⁻¹ : ℝ) + c * wt ρ ^ (2⁻¹ : ℝ) := by
  rw [avg_tsum]
  have k := Costs.rpow_inv_two_tsum_le_mul_add (F := fun i ↦ avg fun θ ↦ f θ i)
    (τ := fun i ↦ wt (d.post ρ i)) (t := j) c (fun i ↦ (h i).trans_eq (add_comm _ _))
  rw [add_comm] at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_right (Compare.root_mono (sumPost d ρ)) _))

abbrev Memo := Req → Option Word

/-- Resample only on a miss. `k` may depend on the entire completed table, including
all future choices the adversary might make. -/
theorem miss (t : Memo) (m : Req) (hm : t m = none) (k : Bases → ℝ≥0∞) :
    avg (fun r ↦ k (memoFill t r)) =
      avg fun v ↦ avg fun r ↦ k (memoFill (Function.update t m (some v)) r) := by
  rw [avg_memo_update m, avg_comm]
  simp only [memoFill_update t hm]

/-- Projection for a new message, before any dependent signing reads. A fresh
uniform word controls both the continuation and the prior-window projector. -/
theorem first {J C : Type} [Fintype J] [DecidableEq J] [Fintype C]
    (t : Memo) (m : Req) (hm : t m = none) (ρ : SubState J)
    (G : Word → Set J) (d : Bases → SubInstrument J C ι)
    [MeasurableSpace ι] (E : Set ι) (hE : MeasurableSet E) (j : Word → ℝ≥0∞)
    (c δ : ℝ≥0∞) (hδ : avg (fun v ↦ diagMass (G v)ᶜ ρ.matrix) ≤ δ * wt ρ)
    (h : ∀ v, avg (fun r ↦ (d (memoFill (Function.update t m (some v)) r)).outcomeMeasure
        (retain (G v) ρ) E) ^ (2⁻¹ : ℝ) ≤ j v ^ (2⁻¹ : ℝ) + c * wt (retain (G v) ρ) ^ (2⁻¹ : ℝ)) :
    avg (fun r ↦ (d (memoFill t r)).outcomeMeasure ρ E) ^ (2⁻¹ : ℝ) ≤
      avg j ^ (2⁻¹ : ℝ) + (c + δ ^ (2⁻¹ : ℝ)) * wt ρ ^ (2⁻¹ : ℝ) := by
  rw [miss t m hm (fun r ↦ (d r).outcomeMeasure ρ E)]
  let f := fun v r ↦ d (memoFill (Function.update t m (some v)) r)
  let a := fun v ↦ avg fun r ↦ (f v r).outcomeMeasure (retain (G v) ρ) E
  have hp := Compare.avg_two (fun v ↦ avg fun r ↦ (f v r).outcomeMeasure ρ E) a
    (fun v ↦ diagMass (G v)ᶜ ρ.matrix) fun v ↦ root_shift _ _ _ fun r ↦ split (f v r) (G v) ρ hE
  have ha := root_shift a j (c * wt ρ ^ (2⁻¹ : ℝ)) fun v ↦
    (h v).trans (add_le_add le_rfl (mul_le_mul_right (Compare.root_mono (retain_le _ _)) _))
  refine hp.trans ((add_le_add ha (Compare.root_mono hδ)).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), add_mul, add_assoc]

end leanSphincs.QuantumGame.StaticWave.Cut
