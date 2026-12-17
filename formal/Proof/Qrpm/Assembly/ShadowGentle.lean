module

public import Proof.Qrpm.Assembly.ShadowResidual
public import Proof.Quantum.StaticWave.Gentle

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid FullPrior
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports) {q : ℕ}

/-- Only the live databases enter the contact estimate. The stopped request projections
can add their prior masses, even when later choices depend on the entire transcript. -/
theorem residual_gentle (h : Good π p P T y f) (hb : Bounded b q p.limit) :
    residual π p P T y f us uv m₀ b (clear π p P y f M) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) ≤
      residual π p P T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) +
      (p.limit * Grades.priorRate (108*q + 2^53) (limit p)) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  have hb' := bounded_simulate π hb pk
  have hq : IFreeM.IsChargeBound (user π p P T y b) (charge direct) (6*q) :=
    charge_logSigns _ [] hb'.1
  have hsign : IFreeM.IsChargeBound (user π p P T y b) (charge signing) p.limit :=
    charge_logSigns _ [] hb'.2
  have hl : 0 + 1*(6*q) + (3*(limit p + numLayers * 2^19))*p.limit ≤ 6*q + graphReads p := by
    rw [Nat.zero_add, one_mul, graphReads, Nat.mul_assoc 3 _ p.limit, Nat.mul_comm _ p.limit]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ 920)) _
  have hz := free_path π (material p P T) y f M
  have hg := FullPrior.growth (hwH (material p P T) π (keys f).1 (keys f).2 y) (hwK (material p P T) y)
      (hwK' (material p P T) π (keys f).1 (keys f).2 y) ((∅ : Finset Paths.Joint.Coord),m₀)
  have hentry := Cut.growth_run (ρ := (SubState.basis ()).prod (oracle p m₀).init)
    (t := 0) hg (setup_cost π p P T y f M)
    (supportedOn_init _ _ _ (∅,m₀) (SubState.basis ()).matrix) ()
  let ρ := entry π p P T y f m₀
  have hpay (o : Output) (ρ σ : SubState (U × Store p M)) (e : ℝ≥0∞) (hh : Cut.Twin ρ σ e) :
      contactPay π p P T y f uv m₀ o σ ^ (2⁻¹ : ℝ) ≤
      contactPay π p P T y f uv m₀ o ρ ^ (2⁻¹ : ℝ) + e ^ (2⁻¹ : ℝ) :=
    Cut.twin_final ((oracle p m₀).run₂ .instruments (judge π p P T y f uv o))
      {x | x.2 ∈ contactJ (M := M) π p P T y f} hh
  have H := Cut.gentle id (oracle p m₀) (world p T y f) (issue π p P T us)
    (clear π p P y f M) (contactPay π p P T y f uv m₀) hpay hg (d := 1) (fun _ ↦ le_rfl)
    (fun u m B ↦ publish_path_cost π p P T (fun _ ↦ u) us B y f hz (fun _ ↦ le_rfl) m)
    (clear_bound π p P T y f (root_length p y) h.1 h.2.1 h.2.2 q)
    (user π p P T y b) hq hsign hl (fun _ ↦ none) ρ ρ hentry (.refl _)
  refine H.trans (add_le_add le_rfl (Compare.root_mono ?_))
  rw [zero_add]
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)

noncomputable def uncutContact : ℝ≥0∞ :=
  avg fun R : Bases ↦ Joint.contactWeight π p P R us uv m₀ b (world p T y f)

/-- Resampling neither the assignment nor the world: this is a change of coordinates
on the uniform product, with the verifier kept inside the contact measurement. -/
theorem avg_uncutContact_le (hb : Bounded b q p.limit) :
    (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦
      uncutContact π p w.1 w.2 y f us uv m₀ b) ^ (2⁻¹ : ℝ) ≤
      12 * q / 2^80 + (2^42 : ℝ≥0∞)⁻¹ := by
  let _ := p.params
  refine le_trans ?_ (Joint.rpow_inv_two_avg_contactWeight_le p us uv m₀ b hb)
  refine Compare.root_mono (le_of_eq ?_)
  rw [avg_prod]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  refine avg_congr fun π ↦ ?_
  rw [avg_comm (f := fun (R : Bases) w ↦ Joint.contactWeight π p P R us uv m₀ b w)]
  exact Joint.avg_world_assign fun w ↦ avg fun R ↦ Joint.contactWeight π p P R us uv m₀ b w

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
