module

public import Proof.Qrpm.Parallel.Hidden

@[expose] public section

/-!
# The grouped hybrid from hidden sources of bounded multiplicity

The clean hardware comparison of the parallel QRPM proof (`Parallel.Qrpm.hybrid_of`) does not use
the scalar program: it needs only a program `y` over a template signature with

* `Disc y ∅` and an invariant `inv v` on every observed query (the support witness),
* independent hidden sources of weight `κ` for the absent sets (`Mass.Sources`),
* at most `W` scalar sponge calls and `r` reads on every path, and
* a grouped witness (`Round.Groups`) with at most `g` quantum calls on every path.

Then (`grouped_hybrid`), for every extra layer `L v` covered by the absent sets,

  `E restricted ≤ (√(E bare) + √(4 g (W κ)) + √(r κ))²`.

This is instantiated at the linked tagged program of all users in `Multi.Qrpm.Hidden`. The term
of the multi-user game (`hiddenAmpₙ`) has `g = 6 q`, `W = 6 P q`, `r = Kp` and `κ = 2u`,
`u = 2^-160`: a masked capacity names at most two candidate labels (`Sources`), so
`hiddenAmpₙ_eq`: `√(4 · 6q · 6Pq · 2u) + √(2 Kp u) = 12 √2 q √P / 2^80 + √(2 Kp u)`. The leading
coefficient is `12 √2`, not `12` and not `12 √n`.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open _root_.leanSphincs.QuantumGame.StaticWave (Support.observe)
open _root_.leanSphincs.QuantumGame.Parallel.Qrpm (uavg_portMass_le readMass_le_readPort)
open _root_.leanSphincs.QuantumGame.Parallel.Qrpm.Round (Groups mixR mix1R mixLaneMass
  mixReadMass uavg_win_mix1R_le_total)

section generic

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)] [∀ s, Nonempty (D s)]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {good : LazyProg X Z S D → Prop} {B : QReg} {β : Type} [MeasurableSpace β]

/-- **The grouped hybrid from independent hidden sources.** A program with a support witness,
sources of weight `κ`, at most `W` sponge calls, `r` reads and a grouped witness with at most `g`
quantum calls: the averaged win against any covered extra layer exceeds the bare win by at most
`√(4 g (W κ)) + √(r κ)` in amplitude. -/
theorem grouped_hybrid (P : ℕ) (m₀ : Finset S × M) (y : QComp (tmplSpec X Z S D M good) U B β)
    (hy : Disc y ∅) (inv : ((s : S) → D s) → HwReg X Z (Finset S × M) → Prop)
    (hs : ∀ v, (runtimeR m₀).ForallQueries .instruments
      (Qrpm.Mass.invSupp (runtimeR m₀) Support.observe (inv v)) (realizeT v y)
      ((SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : ((s : S) → D s) → Set Z) (K K' : ((s : S) → D s) → Set X) (κ : ℝ≥0∞)
    (src : Qrpm.Mass.Sources X Z S M S D (fun r ↦ r.2.2.1) inv H K K' κ)
    (L : ((s : S) → D s) → Hw X Z) (hL : ∀ v, Covers (L v) (H v) (K v) (K' v))
    {g W r : ℕ}
    (hW : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
      if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) W)
    (hr : ∀ v, IFreeM.IsChargeBound (realizeT v y) (portCharge fun i ↦
      if Qrom.Mass.readPort (X := X) (Z := Z) (S := S) (M' := M) i then 1 else 0) r)
    (hg : ∀ v, Groups P m₀ g v y) (E : Set β) (hE : MeasurableSet E) :
    uavg (fun v ↦ (runtime1R X Z (L v) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E) ≤
    (uavg (fun v ↦ (runtimeR (X := X) (Z := Z) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E) ^ (2⁻¹ : ℝ) + (4 * ((g : ℝ≥0∞) * ((W : ℝ≥0∞) * κ))) ^ (2⁻¹ : ℝ) +
        ((r : ℝ≥0∞) * κ) ^ (2⁻¹ : ℝ)) ^ 2 := by
  choose z hz hc using hg
  let ρ₀ := (SubState.basis ()).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix
  have hρ₀ : ρ₀.PosSemidef :=
    ((SubState.basis ()).prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef
  have hμ := uavg_portMass_le m₀ y hy inv hs H K K' κ src (Qrpm.Mass.SpongeQ X Z S M)
    (by rintro (((i | i) | i) | i) h; exact True.intro; all_goals cases h)
    (n := W) (fun v ↦ by rw [← Qrpm.Mass.spongeCharge_eq]; exact hW v)
  have hν := uavg_portMass_le m₀ y hy inv hs H K K' κ src (fun i ↦ Qrom.Mass.readPort i = true)
    (by rintro (((i | i) | i) | i) h; cases h; exact True.intro; all_goals cases h) hr
  have hμ' : uavg (fun v ↦ (mixR X Z P m₀).totalWeight .instruments
      (mixLaneMass S M P (H v) (K v) (K' v)) (z v)
        ((SubState.basis ()).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤ (W : ℝ≥0∞) * κ :=
    (uavg_mono fun v ↦ (hz v).lane _ _ _ ρ₀ hρ₀).trans hμ
  have hν' : uavg (fun v ↦ (mixR X Z P m₀).totalWeight .instruments
      (mixReadMass P (H v) (K v) (K' v)) (z v)
        ((SubState.basis ()).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤ (r : ℝ≥0∞) * κ :=
    (uavg_mono fun v ↦ ((hz v).read _ _ _ ρ₀ hρ₀).trans (totalWeight_le_totalWeight
      (runtimeR m₀) .instruments (fun i σ _ ↦ readMass_le_readPort _ _ _ i σ) _ hρ₀)).trans hν
  have h := uavg_win_mix1R_le_total .instruments P L H K K' hL m₀ z (fun _ ↦ SubState.basis ())
    (fun _ ↦ (QuantumComp₂.leafEquiv B β).symm) hE g hc _ _ hμ' hν'
  have h1 : ∀ v, (runtime1R X Z (L v) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E = (mix1R X Z P (L v) m₀).evalDistMap .instruments (z v)
        (SubState.basis ()) (QuantumComp₂.leafEquiv B β).symm E := by
    intro v
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold QuantumRuntime.evalDist₂
    rw [(hz v).run1]
    rfl
  have h2 : ∀ v, (runtimeR (X := X) (Z := Z) m₀).evalDist₂ .instruments (realizeT v y)
      (SubState.basis ()) E = (mixR X Z P m₀).evalDistMap .instruments (z v)
        (SubState.basis ()) (QuantumComp₂.leafEquiv B β).symm E := by
    intro v
    rw [← QuantumRuntime.evalDist₂_eq_evalDistMap]
    unfold QuantumRuntime.evalDist₂
    rw [(hz v).run2]
    rfl
  simp only [h1, h2]
  exact h

end generic

/-! ## The term of the multi-user game -/

/-- **The grouped hybrid term of the multi-user game**: `√(4 · 6q · μ) + √ν` at `μ = 6 W κ`,
`ν = Kp κ`, `W = P q`, `κ = 2u`, `u = 2^-160`, for `Kp` reads in total over all users. -/
noncomputable def hiddenAmpₙ (Kp P q : ℕ) : ℝ≥0∞ :=
  (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)))) ^
      (2⁻¹ : ℝ) +
    ((Kp : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)

/-- **The search term is `12 √2 q √P / 2^80`**: neither the number of users nor the signing caps
enter it; the reads enter only through `√(2 Kp u)`. -/
theorem hiddenAmpₙ_eq (Kp P q : ℕ) :
    hiddenAmpₙ Kp P q = 12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 80 +
      ((Kp : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
  have h : 4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) *
      (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹))) =
      2 * (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * (P * q) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹))) := by
    ring
  rw [hiddenAmpₙ, h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Parallel.Qrpm.hiddenAmp_search]
  congr 1
  simp only [div_eq_mul_inv]
  ring

/-- The read term is monotone in the read budget. -/
theorem hiddenAmpₙ_mono {Kp Kp' : ℕ} (h : Kp ≤ Kp') (P q : ℕ) :
    hiddenAmpₙ Kp P q ≤ hiddenAmpₙ Kp' P q := by
  unfold hiddenAmpₙ
  gcongr

end leanSphincs.QuantumGame.Multi.Qrpm

end
