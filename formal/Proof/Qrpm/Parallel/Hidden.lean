module

public import Proof.Qrpm.Parallel.Transfer
public import Proof.Qrpm.Assembly.SingleBound

@[expose] public section

/-!
# The grouped hybrid of the parallel QRPM game

The clean hardware comparison of the scalar proof (`Staged.Joint.hybrid`) at the serial expansion
`b = serial P a` of a parallel adversary with `q` layers. The scalar program makes `6 P q` sponge
calls; charging each at the single-source weight `u = 2^-160` gives the total sponge mass
`μ ≤ 6 W u` with `W = P q`, and the read mass `ν ≤ Kp u` with `Kp = graphReads p`
(`uavg_portMass_le`, on the **uncut** scalar program, before any pruning or static projection).
The grouped witness (`grouped_program`) has the same channel in both runtimes, total lane mass at
most `μ` and read mass at most `ν`, with at most `6 q` quantum calls on every path. Cauchy-Schwarz
over the `6 q` sublayers only (`uavg_win_mix1R_le_total`) gives

  `√(4 · 6q · μ) + √ν = 12 q √P / 2^80 + √(Kp u) = 12 x + √(Kp u)`

(`hiddenAmp`, `hiddenAmp_search`), instead of the scalar `12 P q / 2^80`; `hiddenAmp_le` rounds
`√(Kp u)` up to `2^-56`.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphCost Spec
  Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint Round

/-! ## Scalar masses from a single source -/

section scalar

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]

/-- The read mass is the port mass of the read ports. -/
theorem readMass_le_readPort (h : Set Z) (k k' : Set X) (i : (recHwSpec X Z S M).Port)
    (σ : Matrix ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M)))
      ((recHwSpec X Z S M).In i × QReg.of (HwReg X Z (Finset S × M))) ℂ) :
    readMass h k k' i σ ≤ portMass (fun i ↦ Qrom.Mass.readPort i = true) h k k' i σ := by
  rcases i with (((_ | _ | _) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩)) | c) | T
  all_goals exact le_rfl

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type}

/-- **Scalar masses from one source.** With at most `n` calls at the ports `Q` on every path, all
of them observed by the invariant, a source of weight `κ` bounds the averaged port mass by
`n κ`. -/
theorem uavg_portMass_le (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
    (src : Qrpm.Mass.Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q]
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
  exact (Qrpm.Mass.sum_totalWeight_portMass_runtimeR_le_inv .instruments Q m₀ (fun r ↦ r.2.2.1)
    (fun v ↦ realizeT v y) (fun _ ↦ ρ.matrix) (fun _ ↦ ρ.posSemidef) hv inv
    (fun v ↦ (hs v).mono _ fun i _ _ h hi ↦ h (ho i hi)) H K K' κ src hN).trans
      (Qrom.Mass.sum_mul_trace_le _ _ (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one) _)

end scalar

/-! ## The hybrid term -/

/-- **The grouped hybrid term** `√(4 · 6q · μ) + √ν` at `μ = 6 W u`, `ν = Kp u`, `W = P q`,
`u = 2^-160`. -/
noncomputable def hiddenAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^ (2⁻¹ : ℝ) +
    (graphReads p * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- **The search term is `12 x`**, `x = q √P / 2^80`: the width enters under the square root. -/
theorem hiddenAmp_search (P q : ℕ) :
    (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^
      (2⁻¹ : ℝ) = 12 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80 := by
  have h : 4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) =
      (12 * q) ^ 2 * ((P : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    push_cast
    ring
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Qrpm.Mass.sqrt_sq,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Curves.root_inv_pow' 80 160 rfl, div_eq_mul_inv,
    mul_assoc (12 * (q : ℝ≥0∞))]

theorem hiddenAmp_le (p : Profile) (P q : ℕ) :
    hiddenAmp p P q ≤ 12 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80 + (2 ^ 56 : ℝ≥0∞)⁻¹ := by
  rw [hiddenAmp, hiddenAmp_search]
  have h : (graphReads p : ℝ≥0∞) ≤ 2 ^ 48 := by
    exact_mod_cast (Nat.le_add_right _ 38).trans (graphReads_add_le p)
  refine add_le_add le_rfl (Curves.root_le_of_le_sq ((mul_le_mul_left h _).trans ?_))
  ennreal_num

/-! ## The grouped hybrid -/

open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (Pw : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m : M)
  {P : ℕ}

/-- **The grouped clean hardware comparison** at the serial expansion of a parallel adversary with
`q` layers, for layer blocks satisfying `Grouping`. -/
theorem hybrid_of (blk : Blocks X Z (@Joint.Coord p.params) M P)
    (hg : Grouping (@Values p.params) (fun _ ↦ True) π
      ((∅ : Finset (@Joint.Coord p.params)), m) blk)
    {a : Parallel.Adversary P Ports} {q : ℕ} (ha : Parallel.Bounded a q p.limit) :
    avg (restricted π p Pw R us uv m (Parallel.serial P a)) ≤
      (avg (bare π p Pw R us uv m (Parallel.serial P a)) ^ (2⁻¹ : ℝ) + hiddenAmp p P q) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let m₀ : Finset Joint.Coord × M := (∅, m)
  let κ : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 160)⁻¹
  let b := Parallel.serial P a
  have hb := Parallel.bounded_serial ha
  choose z hz hc using fun w ↦ grouped_program π p Pw R us uv m₀ blk hg ha w
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix
  have hρ₀ : ρ₀.PosSemidef := ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef
  have hs : ∀ w, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (valid π p Pw w))
      (realizeT w (programmed π p Pw R us uv b)) ρ₀ := by
    intro w
    refine (programmed_witnessed π p Pw R us uv b m w (SubState.basis ()).matrix).mono _ ?_
    exact fun _ _ _ h hi a hn ↦ Classical.byContradiction fun ha ↦ hn (h hi a ha)
  have hdisc := (programmed_legal π p Pw R us uv b).disc
  have hμ := uavg_portMass_le m₀ (programmed π p Pw R us uv b) hdisc (valid π p Pw) hs _ _ _ _
    (sources π p Pw M) (Mass.SpongeQ X Z Joint.Coord M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h)
    (n := 6 * (P * q)) (fun w ↦ by
      rw [← Mass.spongeCharge_eq]; exact programmed_sponge π p Pw R us uv hb w)
  have hν := uavg_portMass_le m₀ (programmed π p Pw R us uv b) hdisc (valid π p Pw) hs _ _ _ _
    (sources π p Pw M) (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h)
    (programmed_reads π p Pw R us uv hb)
  have hμ' : uavg (fun w ↦ (mixR X Z P m₀).totalWeight .instruments
      (mixLaneMass Joint.Coord M P (absentH π p Pw w) (absentK π p Pw w) (absentK' π p Pw w))
        (z w) ((SubState.basis ()).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤
      ((6 * (P * q) : ℕ) : ℝ≥0∞) * κ :=
    (uavg_mono fun w ↦ (hz w).lane _ _ _ ρ₀ hρ₀).trans hμ
  have hν' : uavg (fun w ↦ (mixR X Z P m₀).totalWeight .instruments
      (mixReadMass P (absentH π p Pw w) (absentK π p Pw w) (absentK' π p Pw w))
        (z w) ((SubState.basis ()).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤
      (graphReads p : ℝ≥0∞) * κ :=
    (uavg_mono fun w ↦ ((hz w).read _ _ _ ρ₀ hρ₀).trans (totalWeight_le_totalWeight
      (runtimeR m₀) .instruments (fun i σ _ ↦ readMass_le_readPort _ _ _ i σ) _ hρ₀)).trans hν
  have h := uavg_win_mix1R_le_total .instruments P (layer π p Pw) (absentH π p Pw) (absentK π p Pw)
    (absentK' π p Pw) (covers π p Pw) m₀ z (fun _ ↦ SubState.basis ())
    (fun _ ↦ (QuantumComp₂.leafEquiv U (Output × Bool)).symm)
    (MeasurableSpace.measurableSet_top (s := Pruning.Won)) (6 * q) hc _ _ hμ' hν'
  have hr : ∀ w, restricted π p Pw R us uv m b w =
      (mix1R X Z P (layer π p Pw w) m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won := by
    intro w
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold restricted QuantumRuntime.evalDist₂
    rw [(hz w).run1]
    rfl
  have hb' : ∀ w, bare π p Pw R us uv m b w =
      (mixR X Z P m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won := by
    intro w
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold bare QuantumRuntime.evalDist₂
    rw [(hz w).run2]
    rfl
  have hl : avg (restricted π p Pw R us uv m b) = uavg (fun w ↦
      (mix1R X Z P (layer π p Pw w) m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won) :=
    congrArg avg (funext hr)
  have hr' : avg (bare π p Pw R us uv m b) = uavg (fun w ↦
      (mixR X Z P m₀).evalDistMap .instruments (z w) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output × Bool)).symm Pruning.Won) :=
    congrArg avg (funext hb')
  rw [hl, hr', hiddenAmp, ← add_assoc]
  exact h

end leanSphincs.QuantumGame.Parallel.Qrpm

end
