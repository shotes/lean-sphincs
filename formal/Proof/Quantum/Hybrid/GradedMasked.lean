module

public import Proof.Quantum.Hybrid.Mismatch

@[expose] public section

/-!
# The graded hybrid masked by a good set

* **Masked graded hybrid** (`uavg_win_runtime1R_le_graded_total_masked`, padded good sets:
  `uavg_win_runtime1R_le_graded_total_masked_pad`): Graded's `uavg_win_runtime1R_le_graded_total`
  with the masses averaged over a good set `G` only (`0` off `G`), the bad fraction of `G` paid once,
  additively, instead of once per call inside the masses. The sponge (quantum) calls keep the
  per-call `√(4 q μ)` term; the classical read calls stay under one square root `√ν`.
* **Sequencing** (`totalWeight_diagMass_bind₂`): diagonal masses (hence port masses) of `x.bind k`
  are those of `x` plus those of `k a` from the branches of the run of `x`.
* **Runs of realized templates** (`branch_run_realizeT`, `lazy_run`, `lazy_run_realizeT`): the run
  of `realizeT v y` against `runtimeR` is the run of `y` against the template runtime at `v`, and
  its branches are lazy in the hidden values (ViewBy's `Lazy`) from lazy initial states, for a
  template that reveals before it programs.
* **Masked averages** (`uavg_mask_le_of_injOn`): an average through an injection on a good set,
  masked to `0` off the good set, so that no bad fraction appears.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace Quantum.Xmss.Hybrid

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Assembly

/-! ## The masked graded hybrid -/

section masked

/-- Observations of runs are subprobabilities. -/
theorem evalDistMap_apply_le_one {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg} {β : Type*}
    [MeasurableSpace β] (x : QuantumComp L spec W A) (ρ : SubState A) (f : (Σ u, W u) → β)
    (s : Set β) : R.evalDistMap I x ρ f s ≤ 1 := by
  let : MeasurableSpace (Σ u, W u) := ⊤
  calc _ ≤ R.evalDistMap I x ρ f Set.univ := measure_mono (Set.subset_univ s)
    _ = R.evalDistMap I x ρ (fun p ↦ p) Set.univ := by
        rw [QuantumRuntime.evalDistMap_apply_univ, QuantumRuntime.evalDistMap_apply_univ]
    _ ≤ 1 := DSubInstrument.outcomeMeasure_apply_univ_le_one _ _

variable {Θ : Type*} [Fintype Θ]

/-- The average of the indicator of the complement of `G` is the bad fraction. -/
theorem uavg_ite_zero_one (G : Θ → Prop) [DecidablePred G] :
    uavg (fun θ ↦ if G θ then (0 : ℝ≥0∞) else 1) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun θ ↦ ¬G θ).card := by
  unfold uavg
  congr 1
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun θ _ ↦ by by_cases h : G θ <;> simp [h]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ]

/-- **Runtime 1 against `runtimeR`, averaged, the masses masked by a good set.** If the averaged
hidden mass at the sponge ports over the good set `G` (`0` off `G`) is at most `μ` and that at the
read ports at most `ν`, then `E P₁ ≤ (√(E P₂) + √(4 q μ) + √ν)² + |θ ∉ G| / |Θ|`: the bad fraction
is paid once, not per call. -/
theorem uavg_win_runtime1R_le_graded_total_masked (L : Θ → Hw X Z)
    (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X) (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q)
    (G : Θ → Prop) [DecidablePred G] (μ ν : ℝ≥0∞)
    (hμ : uavg (fun θ ↦ if G θ then (runtimeR m₀).totalWeight I
      (spongeMass (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ μ)
    (hν : uavg (fun θ ↦ if G θ then (runtimeR m₀).totalWeight I
      (readMass (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ ν) :
    uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (q * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun θ ↦ ¬G θ).card := by
  set P₁ : Θ → ℝ≥0∞ := fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E
    with hP₁
  set P₂ : Θ → ℝ≥0∞ := fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E with hP₂
  set T : Θ → ℝ≥0∞ := fun θ ↦ (runtimeR m₀).totalWeight I (spongeMass (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (x θ) ((ρ θ).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) with hT
  set V : Θ → ℝ≥0∞ := fun θ ↦ (runtimeR m₀).totalWeight I (readMass (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (x θ) ((ρ θ).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) with hV
  have h0 : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  have hz : ∀ (c : ℝ≥0∞), ∑' n : ℕ, (4 * if n = 0 then c else 0) ^ (2⁻¹ : ℝ) =
      (4 * c) ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn, h0]]
    simp
  have hθ : ∀ θ, P₁ θ ^ (2⁻¹ : ℝ) ≤ P₂ θ ^ (2⁻¹ : ℝ) +
      ∑' n : ℕ, (4 * if n = 0 then (q : ℝ≥0∞) * T θ else 0) ^ (2⁻¹ : ℝ) + V θ ^ (2⁻¹ : ℝ) := by
    intro θ
    rw [hz]
    refine (sqrt_win_runtime1R_le_graded I (L θ) m₀ (hL θ) (x θ) (ρ θ) (f θ) hE).trans
      (add_le_add (add_le_add le_rfl ((tsum_rpow_kindWeight_le (runtimeR m₀) I _ (x θ) (hq θ)
        _ 4).trans_eq ?_)) le_rfl)
    simp only [hT, spongeMass_eq]
    rw [mul_left_comm]
    rfl
  have hm : ∀ θ, (if G θ then P₁ θ else 0) ^ (2⁻¹ : ℝ) ≤ (if G θ then P₂ θ else 0) ^ (2⁻¹ : ℝ) +
      ∑' n : ℕ, (4 * (fun θ n ↦ if n = 0 then (q : ℝ≥0∞) * (if G θ then T θ else 0) else 0) θ n) ^
        (2⁻¹ : ℝ) + (if G θ then V θ else 0) ^ (2⁻¹ : ℝ) := by
    intro θ
    by_cases hG : G θ
    · simp only [hG, ↓reduceIte]
      exact hθ θ
    · simp only [hG, ↓reduceIte, h0]
      exact zero_le
  have h1 := uavg_le_of_hybrid_graded _ _ _ _ hm
  have hu : ∀ n : ℕ, uavg (fun θ ↦ if n = 0 then (q : ℝ≥0∞) * (if G θ then T θ else 0) else 0) =
      if n = 0 then (q : ℝ≥0∞) * uavg (fun θ ↦ if G θ then T θ else 0) else 0 := fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, uavg_const_mul]
    · simp [hn, uavg]
  simp only [hu, hz] at h1
  have hsplit : uavg P₁ ≤ uavg (fun θ ↦ if G θ then P₁ θ else 0) +
      uavg (fun θ ↦ if G θ then (0 : ℝ≥0∞) else 1) := by
    rw [← uavg_add]
    refine uavg_mono fun θ ↦ ?_
    by_cases hG : G θ
    · simp [hG]
    · simp only [hG, ↓reduceIte, zero_add]
      exact evalDistMap_apply_le_one _ I _ _ _ _
  refine hsplit.trans (add_le_add (h1.trans ?_) (uavg_ite_zero_one G).le)
  refine pow_le_pow_left₀ zero_le (add_le_add (add_le_add ?_ ?_) ?_) 2
  · refine ENNReal.rpow_le_rpow (uavg_mono fun θ ↦ ?_) (by norm_num)
    by_cases hG : G θ <;> simp [hG]
  · exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ zero_le)
      zero_le) (by norm_num)
  · exact ENNReal.rpow_le_rpow hν (by norm_num)

/-- **The masked graded hybrid with a padded good set**: the good set `G` lives on the table padded
by `E` (as the reparametrizations' good sets do), the masses are averaged over the padded table
(as for `uavg_mask_le_of_injOn`), and the bad fraction is that of the padded table. -/
theorem uavg_win_runtime1R_le_graded_total_masked_pad {E' : Type*} [Fintype E'] [Nonempty E']
    (L : Θ → Hw X Z) (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X)
    (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q)
    (G : Θ × E' → Prop) [DecidablePred G] (μ ν : ℝ≥0∞)
    (hμ : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ μ)
    (hν : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (readMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ ν) :
    uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (q * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 +
        (Fintype.card (Θ × E') : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun t ↦ ¬G t).card := by
  have h1 : uavg (fun t : Θ × E' ↦ (runtime1R X Z (L t.1) m₀).evalDistMap I (x t.1) (ρ t.1)
      (f t.1) E) = uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) :=
    uavg_pad (P := E') fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E
  have h2 : uavg (fun t : Θ × E' ↦ (runtimeR m₀).evalDistMap I (x t.1) (ρ t.1) (f t.1) E) =
      uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) :=
    uavg_pad (P := E') fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E
  have h := uavg_win_runtime1R_le_graded_total_masked I (fun t : Θ × E' ↦ L t.1)
    (fun t ↦ Hhθ t.1) (fun t ↦ Hkθ t.1) (fun t ↦ Hk'θ t.1) (fun t ↦ hL t.1) m₀ (fun t ↦ x t.1)
    (fun t ↦ ρ t.1) (fun t ↦ f t.1) hE q (fun t ↦ hq t.1) G μ ν hμ hν
  rw [h1, h2] at h
  exact h

end masked

/-! ## Diagonal masses add under sequencing -/

section bind

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp)

/-- The diagonal mass of `C` is the trace weight of the projector on `C`, on positive
semidefinite operators. -/
theorem diagMass_eq_ofReal_trace_conj {n : Type} [Fintype n] [DecidableEq n] (C : Set n)
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    diagMass C σ = ENNReal.ofReal (MatrixMap.conj (setProj C) σ).trace.re := by
  rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
    ofReal_trace_setProj_mul C hσ]

/-- Total diagonal masses are total trace weights of the projectors, from positive semidefinite
states. -/
theorem totalWeight_diagMass_eq_conj (C : ∀ i, Set (spec.In i × R.D)) {Ω : QReg → Type w}
    {A : QReg} (x : QuantumComp L spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight I (fun i ↦ diagMass (C i)) x ρ =
      R.totalWeight I (fun i σ ↦ ENNReal.ofReal (MatrixMap.conj (setProj (C i)) σ).trace.re) x
        ρ :=
  le_antisymm
    (totalWeight_le_totalWeight R I (fun i _ hσ ↦ (diagMass_eq_ofReal_trace_conj (C i) hσ).le) x
      hρ)
    (totalWeight_le_totalWeight R I (fun i _ hσ ↦ (diagMass_eq_ofReal_trace_conj (C i) hσ).ge) x
      hρ)

/-- **Diagonal masses add under sequencing of fixed-register programs**: the total diagonal mass
of `x.bind k` is that of `x` plus, for every return value `a` of `x`, that of `k a` from the
branch of the run of `x` at `a` (VCVio's `totalWeight_bind`). -/
theorem totalWeight_diagMass_bind₂ (C : ∀ i, Set (spec.In i × R.D)) {A B B' : QReg} {α β : Type}
    (x : QuantumComp₂ L spec A B α) (k : α → QuantumComp₂ L spec B B' β)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I (fun i ↦ diagMass (C i)) (x.bind k) ρ =
      R.totalWeight I (fun i ↦ diagMass (C i)) x ρ +
        ∑' a, R.totalWeight I (fun i ↦ diagMass (C i)) (k a) ((R.run₂ I x).branch a ρ) := by
  have hb := R.totalWeight_bind I (Φ := fun i ↦ MatrixMap.conj (setProj (C i)))
    (fun i ↦ MatrixMap.isCP_conj _) x
    (fun u (p : QuantumComp₂.Leaf B α u) ↦ p.casesOn fun h a ↦ h ▸ k a) hρ
  refine (totalWeight_diagMass_eq_conj R I C (Ω := QuantumComp₂.Leaf B' β) (x.bind k) hρ).trans
    (hb.trans (congrArg₂ (· + ·)
      (totalWeight_diagMass_eq_conj R I C (Ω := QuantumComp₂.Leaf B α) x hρ).symm ?_))
  rw [← (QuantumComp₂.leafEquiv B α).tsum_eq]
  exact tsum_congr fun a ↦ (totalWeight_diagMass_eq_conj R I C (Ω := QuantumComp₂.Leaf B' β) (k a)
    ((R.run I x).posSemidef_branch_apply _ hρ)).symm

end bind

/-! ## Lazy families along a run -/

section lazyRun

variable {S : Type} [DecidableEq S] {D : S → Type}
  {spec : QuantumOracleSpec.{0, 0}} {L : LocalSig.{u, v}} (I : L.Interp)
  {Ω : QReg → Type w} {Dr : QReg} (init : SubState Dr)
  (step : ((s : S) → D s) → ∀ i, SubInstrument (spec.In i × Dr) (spec.Out i × Dr) (spec.Result i))
  {lab : Dr → Finset S} {need : spec.Port → Finset S}

/-- **The branches of a lazy runtime's run are lazy**: from a lazy family of initial states whose
calls are presented operators supported above `need i`, every branch of the run is lazy. -/
theorem lazy_run (hstep : StepLazy step lab need) {A : QReg} (y : QuantumComp L spec Ω A)
    (ρ : ((s : S) → D s) → Matrix (A × Dr) (A × Dr) ℂ) (hρ : Lazy (fun p ↦ lab p.2) ρ)
    (hsupp : ∀ v, (famRuntime init step v).ForallQueries I (CallSupp lab need) y (ρ v))
    (p : Σ u, Ω u) :
    Lazy (fun q : p.1 × Dr ↦ lab q.2)
      fun v ↦ ((famRuntime init step v).run I y).branch p (ρ v) := by
  classical
  induction y using QuantumComp.inductionOn with
  | pure _ y =>
    intro a b v v' h
    simp only [QuantumRuntime.run_pure]
    by_cases hp : p = ⟨_, y⟩
    · subst hp
      simp only [DSubInstrument.branch_ret_self, LinearMap.id_apply]
      exact hρ a b v v' h
    · rw [DSubInstrument.branch_ret_of_ne _ hp]
      rfl
  | primBind _ o k ih =>
    intro a b v v' h
    simp only [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
    have hs : ∀ u, Summable fun c ↦
        ((famRuntime init step u).run I (k c)).branch p (((I o).frame Dr).branch c (ρ u)) :=
      fun u ↦ (((I o).frame Dr).isCPTNIFamily.comp_eval
        (fun c ↦ ((famRuntime init step u).run I (k c)).isCPTNIFamily) p).summable_apply (ρ u)
    rw [Matrix.tsum_apply_apply (hs v), Matrix.tsum_apply_apply (hs v')]
    exact tsum_congr fun c ↦ ih c _ (lazy_amplify _ hρ)
      (fun u ↦ (forallQueries_primBind_iff I o k _).mp (hsupp u) c) a b v v' h
  | queryBind _ i E ℓ k ih =>
    intro a b v v' h
    simp only [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
    have hs : ∀ u, Summable fun r ↦ ((famRuntime init step u).run I (k r)).branch p
        (((famRuntime init step u).queryStep i E ℓ).branch r (ρ u)) :=
      fun u ↦ (((famRuntime init step u).queryStep i E ℓ).isCPTNIFamily.comp_eval
        (fun r ↦ ((famRuntime init step u).run I (k r)).isCPTNIFamily) p).summable_apply (ρ u)
    rw [Matrix.tsum_apply_apply (hs v), Matrix.tsum_apply_apply (hs v')]
    exact tsum_congr fun r ↦ ih r _
      (lazy_queryStep hstep i E ℓ r hρ
        fun u ↦ ((forallQueries_queryBind_iff I i E ℓ k _).mp (hsupp u)).1)
      (fun u ↦ ((forallQueries_queryBind_iff I i E ℓ k _).mp (hsupp u)).2 r) a b v v' h

end lazyRun

end Quantum.Xmss.Hybrid

/-! ## Runs of realized templates -/

namespace Quantum.Xmss.Assembly

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid

section runReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w}

/-- **Running the realized program** is running the template against the template runtime at
the hidden values (a reveal's branches at other values are zero), branch by branch. -/
theorem branch_run_realizeT (m₀ : Finset S × M) (v : (s : S) → D s) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A)
    (ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M))) ℂ)
    (p : Σ u, Ω u) :
    ((runtimeR m₀).run I (realizeT v y)).branch p ρ =
      ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I y).branch p ρ := by
  induction y using QuantumComp.inductionOn with
  | pure _ y => rfl
  | primBind _ o k ih =>
    show (((I o).frame _).bind fun b ↦ (runtimeR m₀).run I (realizeT v (k b))).branch p ρ = _
    exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun b ↦ ih b _).trans
      (DSubInstrument.branch_bind_apply ((I o).frame _)
        (fun b ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k b))
        p ρ).symm)
  | queryBind _ i E ℓ k ih =>
    rcases i with ((i | c) | ⟨p', hp⟩) | T
    · show (DSubInstrument.bind ((runtimeR m₀).queryStep (.inl (.inl (.inl i))) E ℓ)
        fun r ↦ (runtimeR m₀).run I (realizeT v (k r))).branch p ρ = _
      exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun r ↦ ih r _).trans
        (DSubInstrument.branch_bind_apply
          ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep _ E ℓ)
          (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
          p ρ).symm)
    · show (DSubInstrument.bind ((runtimeR m₀).queryStep (.inl (.inl (.inr c.1))) E ℓ)
        fun r ↦ (runtimeR m₀).run I (realizeT v (k r))).branch p ρ = _
      exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun r ↦ ih r _).trans
        (DSubInstrument.branch_bind_apply
          ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep _ E ℓ)
          (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
          p ρ).symm)
    · cases p' with
      | programH T₀ c =>
        show (DSubInstrument.bind ((runtimeR m₀).queryStep
          (.inl (.inr ((LazyProg.programH T₀ c).realize v))) E ℓ)
          fun r ↦ (runtimeR m₀).run I (realizeT v (k r))).branch p ρ = _
        exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun r ↦ ih r _).trans
          (DSubInstrument.branch_bind_apply
            ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep _ E ℓ)
            (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
            p ρ).symm)
      | programK T₀ c =>
        show (DSubInstrument.bind ((runtimeR m₀).queryStep
          (.inl (.inr ((LazyProg.programK T₀ c).realize v))) E ℓ)
          fun r ↦ (runtimeR m₀).run I (realizeT v (k r))).branch p ρ = _
        exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun r ↦ ih r _).trans
          (DSubInstrument.branch_bind_apply
            ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep _ E ℓ)
            (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
            p ρ).symm)
      | programK' T₀ c =>
        show (DSubInstrument.bind ((runtimeR m₀).queryStep
          (.inl (.inr ((LazyProg.programK' T₀ c).realize v))) E ℓ)
          fun r ↦ (runtimeR m₀).run I (realizeT v (k r))).branch p ρ = _
        exact (DSubInstrument.branch_bind_apply _ _ p ρ).trans ((tsum_congr fun r ↦ ih r _).trans
          (DSubInstrument.branch_bind_apply
            ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep _ E ℓ)
            (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
            p ρ).symm)
    · have he : ∀ m, ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep
          (.inr T) E ℓ).branch (restrictTo T v, m) ρ =
            ((runtimeR m₀).queryStep (.inr T) E ℓ).branch m ρ := fun m ↦ by
        refine (queryStep_branch_apply (R := famRuntime (initHw X Z m₀)
          (tmplStep (good := good) m₀) v) (.inr T) E ℓ (restrictTo T v, m) ρ).trans
          (Eq.trans ?_ (queryStep_branch_apply (R := runtimeR m₀) (.inr T) E ℓ m ρ).symm)
        change (SubInstrument.relabel _).branch ()
          (((revealStep (X := X) (Z := Z) T v).branch (restrictTo T v, m)).amplify E _) = _
        rw [revealStep_branch_self]
        rfl
      have hz : ∀ (w : RevealVals D T) m, w ≠ restrictTo T v →
          ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep
            (.inr T) E ℓ).branch (w, m) ρ = 0 := fun w m hw ↦ by
        refine (queryStep_branch_apply (R := famRuntime (initHw X Z m₀)
          (tmplStep (good := good) m₀) v) (.inr T) E ℓ (w, m) ρ).trans ?_
        change (SubInstrument.relabel _).branch ()
          (((revealStep (X := X) (Z := Z) T v).branch (w, m)).amplify E _) = _
        rw [revealStep_branch_of_ne T v hw m]
        simp only [MatrixMap.amplify_zero]
        exact map_zero _
      set F : RevealVals D T × (Finset S × M) → Matrix
          (QReg.of ((tmplSpec X Z S D M good).Out (.inr T) × E) × QReg.of (HwReg X Z (Finset S × M)))
          (QReg.of ((tmplSpec X Z S D M good).Out (.inr T) × E) × QReg.of (HwReg X Z (Finset S × M)))
          ℂ → Matrix (p.1 × QReg.of (HwReg X Z (Finset S × M)))
            (p.1 × QReg.of (HwReg X Z (Finset S × M))) ℂ :=
        fun r ↦ ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r)).branch p
      have key : ∑' r : RevealVals D T × (Finset S × M), F r
          (((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep
            (.inr T) E ℓ).branch r ρ) =
          ∑' m : Finset S × M, F (restrictTo T v, m)
            (((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep
              (.inr T) E ℓ).branch (restrictTo T v, m) ρ) := by
        rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
          Finset.sum_eq_single (restrictTo T v)
            (fun w _ hw ↦ Finset.sum_eq_zero fun m _ ↦ by rw [hz w m hw]; exact map_zero _)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
      refine (DSubInstrument.branch_bind_apply ((runtimeR m₀).queryStep (.inr T) E ℓ)
        (fun m ↦ (runtimeR m₀).run I (realizeT v (k (restrictTo T v, m)))) p ρ).trans
        (Eq.trans ?_ (key.symm.trans (DSubInstrument.branch_bind_apply
          ((famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).queryStep (.inr T) E ℓ)
          (fun r ↦ (famRuntime (initHw X Z m₀) (tmplStep (good := good) m₀) v).run I (k r))
          p ρ).symm))
      exact tsum_congr fun m ↦ (ih _ _).trans (congrArg _ (he m).symm)

/-- **The branches of a realized template's run are lazy**, from a lazy family of initial states,
for a template that reveals before it programs. -/
theorem lazy_run_realizeT (m₀ : Finset S × M) {A : QReg}
    (y : QuantumComp L (tmplSpec X Z S D M good) Ω A) (T : Finset S) (hy : Disc y T)
    (ρ : ((s : S) → D s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M)))
      (A × QReg.of (HwReg X Z (Finset S × M))) ℂ)
    (hρ : Lazy (fun p ↦ p.2.2.2.1) ρ)
    (hT : ∀ v, SuppAt (fun p : A × QReg.of (HwReg X Z (Finset S × M)) ↦ p.2.2.2.1) T (ρ v))
    (p : Σ u, Ω u) :
    Lazy (fun q : p.1 × QReg.of (HwReg X Z (Finset S × M)) ↦ q.2.2.2.1)
      fun v ↦ ((runtimeR m₀).run I (realizeT v y)).branch p (ρ v) := by
  simp only [branch_run_realizeT]
  exact lazy_run I (initHw X Z m₀) (tmplStep m₀) (stepLazy_tmplStep m₀) y ρ hρ
    (fun v ↦ forallQueries_of_disc I m₀ v y T hy (ρ v) (hT v)) p

end runReal

/-! ## Masked averages through a reparametrization -/

section maskAvg

/-- **The masked table average through an injection on a good set**: an average through an
injection `e` on the good set `G`, with `f` masked to `0` off `G`, so that no bad fraction
appears. -/
theorem uavg_mask_le_of_injOn {Θ E P V : Type*} [Fintype Θ] [Fintype E] [Fintype P] [Fintype V]
    (e : Θ × E → P × V) (G : Θ × E → Prop) [DecidablePred G] (hinj : Set.InjOn e {t | G t})
    (hcard : Fintype.card P * Fintype.card V ≤ Fintype.card (Θ × E))
    (f : Θ × E → ℝ≥0∞) (g : P → V → ℝ≥0∞) (hfg : ∀ t, G t → f t ≤ g (e t).1 (e t).2)
    (κ : ℝ≥0∞) (hg : ∀ p, ∑ v, g p v ≤ κ * Fintype.card V) :
    uavg (fun t ↦ if G t then f t else 0) ≤ κ := by
  classical
  set N : ℝ≥0∞ := (Fintype.card (Θ × E) : ℝ≥0∞)
  have hgood : ∑ t ∈ Finset.univ.filter G, g (e t).1 (e t).2 ≤ κ * N := by
    have himg : ∑ t ∈ Finset.univ.filter G, g (e t).1 (e t).2 =
        ∑ y ∈ (Finset.univ.filter G).image e, g y.1 y.2 := by
      refine (Finset.sum_image (f := fun y : P × V ↦ g y.1 y.2) ?_).symm
      intro a ha b hb h
      exact hinj (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 h
    calc ∑ t ∈ Finset.univ.filter G, g (e t).1 (e t).2
        ≤ ∑ y : P × V, g y.1 y.2 := by
          rw [himg]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ p, ∑ v, g p v := Fintype.sum_prod_type _
      _ ≤ ∑ _p : P, κ * Fintype.card V := Finset.sum_le_sum fun p _ ↦ hg p
      _ = κ * ((Fintype.card P : ℝ≥0∞) * Fintype.card V) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ κ * N := mul_le_mul_of_nonneg_left (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hcard)
          zero_le
  unfold uavg
  rw [← Finset.sum_filter]
  calc N⁻¹ * ∑ t ∈ Finset.univ.filter G, f t
      ≤ N⁻¹ * (κ * N) := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t ht ↦
          hfg t (Finset.mem_filter.mp ht).2).trans hgood) zero_le
    _ = κ * (N⁻¹ * N) := by ring
    _ ≤ κ := by
        by_cases h0 : N = 0
        · simp [h0]
        · rw [ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), mul_one]

end maskAvg

end Quantum.Xmss.Assembly

end
