module

public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.FullPrior

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid FullPrior
open scoped Classical ENNReal

section path
variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)

noncomputable def cost (M : Type) : (recHwSpec X Z Paths.Joint.Coord M).Port → ℕ :=
  fullCost (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y) (hwK' mat π (keys f).1 (keys f).2 y)

noncomputable def grade {N : Type} : HwReg X Z N → ℕ :=
  fullGrade (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y) (hwK' mat π (keys f).1 (keys f).2 y)

private theorem free {A : Type} [DecidableEq A] (g : Round → A) (r : Round) :
    Qrom.Assembly.PriorGrade.cellCost (Finset.univ.image g) (g r) = 0 := by
  unfold Qrom.Assembly.PriorGrade.cellCost
  exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- A program is free only on the three structural address sets of the actual path. -/
theorem free_path (M : Type) : ZeroOnPath M (cost π mat y f M) π mat y f := by
  refine ⟨fun _ ↦ rfl, fun r _ ↦ ?_, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · exact free (capAt mat π y f) r
  · exact free (xp mat y) r
  · exact free (fun r ↦ (midAt mat π y f r).1) r

end path

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) {b : Adversary Ports} {q : ℕ}

theorem setup_cost (M : Type) [Fintype M] [DecidableEq M] :
    letI := p.params
    IFreeM.IsChargeBound (setup π p P T y f M) (portCharge (cost π (material p P T) y f M)) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_path_cost π p P T U y f (free_path _ _ _ _ M) none)
      fun _ ↦ ?_
  all_goals exact fetchAt_charge _ _ (fun _ ↦ rfl) _ (IFreeM.isChargeBound_pure _ _)

variable (hr : (rootBytes p y).length = N)
  (hs : HStatic18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π)
  (ha : SelfLoad36 P.toList (rootBytes p y) (keys f).1 (keys f).2 π)
  (hw : letI := p.params; HwLoad2 (material p P T) P.toList π (keys f).1 (keys f).2 y)
include hr hs ha hw

theorem clear_bound (q : ℕ) (B : QReg) (m : Req) (ρ : SubState (B × Store p M))
    (h : letI := p.params; QuerySupportedOn (fun a ↦ grade π (material p P T) y f a.2)
      (Set.Iic (6*q + graphReads p)) ρ.matrix) :
    avg (fun u ↦ diagMass (clear π p P y f M B m u)ᶜ ρ.matrix) ≤
      Grades.priorRate (108*q + 2^53) (limit p) * Cut.wt ρ := by
  let _ := p.params
  let H := touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π
  let L := aliasLabels P.toList (rootBytes p y) (keys f).1 (keys f).2 π m
  let F (u : Base) := diagMass {a : B × Store p M | ∃ d ∈ H a.2.1 ∪ H a.2.2.1 ∪ L,
    d ∈ window (Prod.mk m) u (limit p)} ρ.matrix
  simp only [clear, compl_compl]
  refine (avg_equiv base F).trans_le ?_
  exact prior_window_filtered p (fun _ ↦ m) Vector.length_toList hr hs ha
    (graphReads_add_le p) ρ.posSemidef h (hload_of_hwLoad2 _ hw hr)

/-- A single projection on a fresh request, with the full six-call compiler and
both monitors. The eighteenfold capacity load multiplies the mass inside the root. -/
theorem pruned_at_bound (hb : Bounded b q p.limit) :
    avg (compressed π p P T y f us uv m₀ b) ^ (2⁻¹ : ℝ) ≤
      prunedAt π p P T y f us uv m₀ b ^ (2⁻¹ : ℝ) +
        p.limit * Grades.priorRate (108*q + 2^53) (limit p) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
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
  have he := avg_congr (fun R ↦ law_factor π p P T y f us uv m₀ b R)
  refine (Compare.root_mono he.le).trans ?_
  exact Cut.from_setup id (oracle p m₀) (world p T y f) (issue π p P T us) (judge π p P T y f uv)
    Won (clear π p P y f M) MeasurableSpace.measurableSet_top
    (growth (hwH (material p P T) π (keys f).1 (keys f).2 y) (hwK (material p P T) y)
      (hwK' (material p P T) π (keys f).1 (keys f).2 y) (∅,m₀)) (d := 1) (fun _ ↦ le_rfl)
    (fun u m B ↦ publish_path_cost π p P T (fun _ ↦ u) us B y f hz (fun _ ↦ le_rfl) m)
    (clear_bound π p P T y f hr hs ha hw q) (setup π p P T y f M)
    (setup_cost π p P T y f M) (user π p P T y b) hq hsign hl
    ((SubState.basis ()).prod (oracle p m₀).init)
    (supportedOn_init _ _ _ (∅,m₀) (SubState.basis ()).matrix)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
