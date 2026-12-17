module

public import Proof.Qrom.Assembly.Coordinates
public import Proof.Qrom.Assembly.MassBudget
public import Proof.Qrom.Assembly.StagedGame

@[expose] public section

/-!
# The graded hybrid of the private structural table in the QROM budget

For a template `y` over the coordinates of the private structural table (`Coordinates.Coord`,
`Coordinates.Val`) that reveals before it programs (`Disc y ∅`), runtime 1 with the actual hardwires
of the private game at the combined value `w` (`(Graph.Tg p P (tab w)).toLazy.hwOf (rows w)`),
averaged over `w`, wins at most

  `(√(E runtimeR) + 2q / 2^80 + (budget p q).reads)²`

given at most `q` sponge calls and `2^60` read calls on every path, and the cell invariant
`CellInv` (a position whose reads are all disclosed has its cell hardwired) on the inputs of the
sponge and read calls.

* `CellInv`: the invariant of the register states;
* `uavg_win_le_budget`: the bound with the invariant asked separately at the sponge ports and at
  the read ports;
* `uavg_win_le_budget_all`: the same with the invariant asked at every port.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.JointHybrid

open IPFunctor Private StaticWave GraphSigner Chunks Coordinates QuantumBridge Spec _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

section params

variable [Params] (P : Word) (hsb : shakeBytes = 20480)

/-- **The cell invariant**: in the register state `r`, every position whose reads are all
disclosed (in the memory label) has its cell at `w` hardwired. -/
def CellInv (w : (s : Coord) → Val s)
    (r : HwReg DigestResponse Address (Finset Coord × Selector.Memory)) : Prop :=
  ∀ s, rd hsb s ⊆ r.2.2.1 → r.2.1.1 (cellOf P w s) ≠ none

/-- On the invariant, a cell that is not hardwired has an undisclosed read. -/
theorem exists_rd_not_mem (w : (s : Coord) → Val s)
    (r : HwReg DigestResponse Address (Finset Coord × Selector.Memory)) (s : Graph.Act)
    (hI : CellInv P hsb w r) (hn : r.2.1.1 (cellOf P w s) = none) :
    ∃ t ∈ rd hsb s, t ∉ r.2.2.1 := by
  by_contra h
  push Not at h
  exact hI s h hn

end params

variable (p : Profile) (P : Word)

/-- **The graded hybrid of the private structural table in the QROM budget.** -/
theorem uavg_win_le_budget (m₀ : letI := p.params; Finset Coord × Selector.Memory)
    (y : letI := p.params; QComp (Staged.Circuit Val) U U (Output × Bool))
    (hy : letI := p.params; Disc y ∅) (q : ℕ)
    (hq : letI := p.params; ∀ w : (s : Coord) → Val s, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Coord × Selector.Memory)
        (recSpec Coord Selector.Memory) i then 0 else 1) q)
    (hc : letI := p.params; ∀ w : (s : Coord) → Val s, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address) (S := Coord)
        (M' := Selector.Memory) i = true then 1 else 0) (2 ^ 60))
    (hS : letI := p.params; ∀ w : (s : Coord) → Val s,
      (runtimeR (X := DigestResponse) (Z := Address) m₀).ForallQueries .instruments
        (Mass.invSupp (runtimeR (X := DigestResponse) (Z := Address) m₀)
          (fun i ↦ extCls DigestResponse Address (Finset Coord × Selector.Memory)
            (recSpec Coord Selector.Memory) i = false)
          (CellInv P (shakeBytes_profile p) w))
        (realizeT w y)
        ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix))
    (hR : letI := p.params; ∀ w : (s : Coord) → Val s,
      (runtimeR (X := DigestResponse) (Z := Address) m₀).ForallQueries .instruments
        (Mass.invSupp (runtimeR (X := DigestResponse) (Z := Address) m₀)
          (fun i ↦ Mass.readPort (X := DigestResponse) (Z := Address) (S := Coord)
            (M' := Selector.Memory) i = true)
          (CellInv P (shakeBytes_profile p) w))
        (realizeT w y)
        ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix)) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    uavg (fun w : (s : Coord) → Val s ↦
      (runtime1R DigestResponse Address ((Graph.Tg p P (tab w)).toLazy.hwOf (rows w)) m₀).evalDist₂
        .instruments (realizeT w y) (SubState.basis ()) Won) ≤
      (uavg (fun w : (s : Coord) → Val s ↦
        (runtimeR (X := DigestResponse) (Z := Address) m₀).evalDist₂ .instruments (realizeT w y)
          (SubState.basis ()) Won) ^ (2⁻¹ : ℝ) +
        2 * q / 2^80 + (Curves.Qrom.budget p q).reads) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have hsb := shakeBytes_profile p
  let L : ((s : Coord) → Val s) → Hw DigestResponse Address :=
    fun w ↦ (Graph.Tg p P (tab w)).toLazy.hwOf (rows w)
  let Hh : ((s : Coord) → Val s) → Set Address := fun w ↦ {z | (L w).1 z ≠ none}
  have hL : ∀ w, _root_.Quantum.Xmss.Hybrid.Covers (L w) (Hh w) ∅ ∅ := fun _ ↦
    ⟨fun _ hz ↦ hz, fun _ h ↦ (h rfl).elim, fun _ h ↦ (h rfl).elim⟩
  have hH : ∀ w z, z ∈ Hh w → ∃ s, cellOf P w s = z := fun w z hz ↦ by
    by_contra h
    push Not at h
    exact hz ((Graph.Tg p P (tab w)).toLazy.tableDb_of_forall_ne h)
  let src := sources P hsb (X := DigestResponse) (S := Coord) (M' := Selector.Memory)
    (fun r ↦ r.2.2.1) (CellInv P hsb) Hh hH (exists_rd_not_mem P hsb)
  let e : ((s : Coord) → Val s) ≃ Unit × ((s : Coord) → Val s) := (Equiv.punitProd _).symm
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ
    (runtimeR (X := DigestResponse) (Z := Address) (S := Coord) (M := Selector.Memory) m₀).init.matrix
  have hview := fun (_ : Unit) j ↦ (viewBy_runtimeR_of_disc .instruments m₀ y ∅ hy
    (fun _ ↦ ρ₀) (lazy_const (D := Val) _ ρ₀) (fun _ ↦ suppAt_empty _ _) j).viewByOn
      (fun i ↦ i.isLeft = true)
  have hμ := Mass.uavg_spongeMass_le .instruments e m₀ (fun r ↦ r.2.2.1) (fun w ↦ realizeT w y)
    (SubState.basis ()) hview (fun _ ↦ CellInv P hsb) (fun _ ↦ hS) Hh Mass.hiddenRate
    (fun _ ↦ src) hq
  have hν := Mass.uavg_readMass_le_reads .instruments e m₀ (fun r ↦ r.2.2.1)
    (fun w ↦ realizeT w y) (SubState.basis ()) hview (fun _ ↦ CellInv P hsb) (fun _ ↦ hR) Hh
    Mass.hiddenRate (fun _ ↦ src) hc
  have h := uavg_win_runtime1R_le_graded_total .instruments L Hh (fun _ ↦ ∅) (fun _ ↦ ∅) hL m₀
    (fun w ↦ realizeT w y) (fun _ ↦ SubState.basis ())
    (fun _ ↦ (QuantumComp₂.leafEquiv U (Output × Bool)).symm) (E := Won)
    (MeasurableSpace.measurableSet_top) q hq _ _ hμ hν
  have h₁ : ∀ w : (s : Coord) → Val s,
      (runtime1R DigestResponse Address (L w) m₀).evalDist₂ .instruments (realizeT w y)
        (SubState.basis ()) Won =
      (runtime1R DigestResponse Address (L w) m₀).evalDistMap .instruments (realizeT w y)
        (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output × Bool)).symm Won := fun _ ↦
    congrArg (· Won) (QuantumRuntime.evalDist₂_eq_evalDistMap _ _ _ _)
  have h₂ : ∀ w : (s : Coord) → Val s,
      (runtimeR (X := DigestResponse) (Z := Address) m₀).evalDist₂ .instruments (realizeT w y)
        (SubState.basis ()) Won =
      (runtimeR (X := DigestResponse) (Z := Address) m₀).evalDistMap .instruments (realizeT w y)
        (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output × Bool)).symm Won := fun _ ↦
    congrArg (· Won) (QuantumRuntime.evalDist₂_eq_evalDistMap _ _ _ _)
  refine (le_of_eq (congrArg uavg (funext h₁))).trans (h.trans ?_)
  rw [congrArg uavg (funext h₂)]
  gcongr
  · rw [Mass.hidden_amp_eq, Mass.hiddenRate, Curves.root_inv_pow' 80 160 rfl, div_eq_mul_inv]
  · exact Mass.read_amp_le_budget p q le_rfl

/-- **The graded hybrid in the QROM budget, with the invariant at every port.** -/
theorem uavg_win_le_budget_all (m₀ : letI := p.params; Finset Coord × Selector.Memory)
    (y : letI := p.params; QComp (Staged.Circuit Val) U U (Output × Bool))
    (hy : letI := p.params; Disc y ∅) (q : ℕ)
    (hq : letI := p.params; ∀ w : (s : Coord) → Val s, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if extCls DigestResponse Address (Finset Coord × Selector.Memory)
        (recSpec Coord Selector.Memory) i then 0 else 1) q)
    (hc : letI := p.params; ∀ w : (s : Coord) → Val s, IFreeM.IsChargeBound (realizeT w y)
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address) (S := Coord)
        (M' := Selector.Memory) i = true then 1 else 0) (2 ^ 60))
    (hA : letI := p.params; ∀ w : (s : Coord) → Val s,
      (runtimeR (X := DigestResponse) (Z := Address) m₀).ForallQueries .instruments
        (Mass.invSupp (runtimeR (X := DigestResponse) (Z := Address) m₀) (fun _ ↦ True)
          (CellInv P (shakeBytes_profile p) w))
        (realizeT w y)
        ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := DigestResponse) (Z := Address) m₀).init.matrix)) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    uavg (fun w : (s : Coord) → Val s ↦
      (runtime1R DigestResponse Address ((Graph.Tg p P (tab w)).toLazy.hwOf (rows w)) m₀).evalDist₂
        .instruments (realizeT w y) (SubState.basis ()) Won) ≤
      (uavg (fun w : (s : Coord) → Val s ↦
        (runtimeR (X := DigestResponse) (Z := Address) m₀).evalDist₂ .instruments (realizeT w y)
          (SubState.basis ()) Won) ^ (2⁻¹ : ℝ) +
        2 * q / 2^80 + (Curves.Qrom.budget p q).reads) ^ 2 :=
  uavg_win_le_budget p P m₀ y hy q hq hc
    (fun w ↦ (hA w).mono .instruments fun _ _ _ h _ ↦ h trivial)
    (fun w ↦ (hA w).mono .instruments fun _ _ _ h _ ↦ h trivial)

end leanSphincs.QuantumGame.Qrom.Assembly.JointHybrid

end
