module

public import Proof.Qrpm.Assembly.MassMismatch

@[expose] public section

/-!
# The QRPM masked hybrid from joint sources and the first-meeting mass

`uavg_win_le_hybTermS_joint` composes the pieces of the hidden-mass side into one inequality.
Tables `Θ` (padded by `E'`) run the realized template `realizeT (w θ) (y (pOf θ))` of a datum
against runtime 1 (`L θ`, covered by `Hh θ`, `Hk θ`, `Hk' θ`). On the good set `G` an injection
`e` into data and hidden values `(p, v)` identifies the datum, the table values agree with `v` off
charged coordinates `B t`, and the cover sets lie in the union of two families of hidden cells
with sources of weights `κ₁` (e.g. structural, `structSources`) and `κ₂` (e.g. `H_msg` at load
eighteen, `hmSourcesKeccak`). With at most `6q` sponge calls on every path, a masked first-meeting
mass at most `c` (e.g. `uavg_mask_revW_le`) and a masked read mass at most `ν`:

  `E P₁ ≤ (√(E P₂) + hybTermS q (κ₁ + κ₂ + c) ν)² + bad(G)`,

with the three weights added as one per-call mass under **one** square root.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

section assembly

variable {Θ : Type*} [Fintype Θ] {E' : Type*} [Fintype E'] [Nonempty E'] {P : Type*} [Fintype P]
  {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {M' : Type} [Fintype M'] [DecidableEq M'] {good : LazyProg X Z Sv Dv → Prop}
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ]

/-- The sponge ports. -/
abbrev SpongeQ (X Z Sv M' : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] :
    (recHwSpec X Z Sv M').Port → Prop :=
  fun i ↦ extCls X Z (Finset Sv × M') (recSpec Sv M') i = false

omit [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] in
theorem spongeCharge_eq [Fintype Sv] [DecidableEq Sv] [Fintype M'] [DecidableEq M'] :
    (fun i ↦ if extCls X Z (Finset Sv × M') (recSpec Sv M') i then 0 else 1) =
      fun i ↦ if SpongeQ X Z Sv M' i then 1 else 0 := by
  funext i
  split_ifs with h1 h2 h2 <;> simp_all [SpongeQ]

/-- **The QRPM masked hybrid with the joint mass under one square root.** -/
theorem uavg_win_le_hybTermS_joint
    (m₀ : Finset Sv × M') (y : P → QuantumComp Λ (tmplSpec X Z Sv Dv M' good) Xf A)
    (hdisc : ∀ p, Disc (y p) ∅) (hy : ∀ p, KeepsLab (y p))
    (ρ : SubState A) (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ p v, IFreeM.IsChargeBound (realizeT v (y p)) (portCharge fun i ↦
      if extCls X Z (Finset Sv × M') (recSpec Sv M') i then 0 else 1) (6 * q))
    (pOf : Θ → P) (w : Θ → (s : Sv) → Dv s)
    (L : Θ → Hw X Z) (Hh : Θ → Set Z) (Hk Hk' : Θ → Set X)
    (hL : ∀ θ, Covers (L θ) (Hh θ) (Hk θ) (Hk' θ))
    (e : Θ × E' → P × ((s : Sv) → Dv s)) (G : Θ × E' → Prop) [DecidablePred G]
    (hinj : Set.InjOn e {t | G t})
    (hcard : Fintype.card P * Fintype.card ((s : Sv) → Dv s) ≤ Fintype.card (Θ × E'))
    (hp : ∀ t, G t → pOf t.1 = (e t).1)
    (B : Θ × E' → Finset Sv) (hB : ∀ t, Disjoint m₀.1 (B t))
    (hv : ∀ t, G t → Agree (Finset.univ \ B t) (w t.1) (e t).2)
    (lab : HwReg X Z (Finset Sv × M') → Finset Sv)
    (hview : ∀ p j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab
      (fun v ↦ realizeT v (y p)) (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) j)
    (Inv₁ Inv₂ : P → ((s : Sv) → Dv s) → HwReg X Z (Finset Sv × M') → Prop)
    (hinv₁ : ∀ p v, (runtimeR m₀).ForallQueries I
      (invSupp (runtimeR m₀) (SpongeQ X Z Sv M') (Inv₁ p v)) (realizeT v (y p))
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (hinv₂ : ∀ p v, (runtimeR m₀).ForallQueries I
      (invSupp (runtimeR m₀) (SpongeQ X Z Sv M') (Inv₂ p v)) (realizeT v (y p))
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H₁ H₂ : P → ((s : Sv) → Dv s) → Set Z) (K₁ K'₁ K₂ K'₂ : P → ((s : Sv) → Dv s) → Set X)
    (κ₁ κ₂ : ℝ≥0∞)
    (src₁ : ∀ p, Sources X Z Sv M' Sv Dv lab (Inv₁ p) (H₁ p) (K₁ p) (K'₁ p) κ₁)
    (src₂ : ∀ p, Sources X Z Sv M' Sv Dv lab (Inv₂ p) (H₂ p) (K₂ p) (K'₂ p) κ₂)
    (hcov : ∀ t, G t → Hh t.1 ⊆ H₁ (e t).1 (e t).2 ∪ H₂ (e t).1 (e t).2 ∧
      Hk t.1 ⊆ K₁ (e t).1 (e t).2 ∪ K₂ (e t).1 (e t).2 ∧
      Hk' t.1 ⊆ K'₁ (e t).1 (e t).2 ∪ K'₂ (e t).1 (e t).2)
    (c : ℝ≥0∞)
    (hc : uavg (fun t ↦ if G t then revW m₀ I (B t) (realizeT (e t).2 (y (e t).1))
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ c)
    (ν : ℝ≥0∞)
    (hν : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (readMass (Hh t.1) (Hk t.1) (Hk' t.1)) (realizeT (w t.1) (y (pOf t.1)))
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ ν) :
    uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (realizeT (w θ) (y (pOf θ))) ρ f E) ≤
      (uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (realizeT (w θ) (y (pOf θ))) ρ f E) ^
          (2⁻¹ : ℝ) + hybTermS q (κ₁ + κ₂ + c) ν) ^ 2 +
        (Fintype.card (Θ × E') : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun t ↦ ¬G t).card := by
  set ρ₀ := ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) (S := Sv) (M := M') m₀).init.matrix with hρ₀
  have hρ : ρ₀.PosSemidef := ρ.posSemidef.kronecker (runtimeR (X := X) (Z := Z) m₀).init.posSemidef
  have htr : ENNReal.ofReal ρ₀.trace.re ≤ 1 := by
    have h := (ρ.prod (runtimeR (X := X) (Z := Z) (S := Sv) (M := M') m₀).init).trace_re_le_one
    rw [SubState.matrix_prod] at h
    exact ENNReal.ofReal_le_one.mpr h
  have hqQ : ∀ p v, IFreeM.IsChargeBound (realizeT v (y p))
      (portCharge fun i ↦ if SpongeQ X Z Sv M' i then 1 else 0) (6 * q) := fun p v ↦ by
    rw [← spongeCharge_eq]
    exact hq p v
  -- the data-level joint mass
  have hdata : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (portMass (SpongeQ X Z Sv M') (H₁ (e t).1 (e t).2 ∪ H₂ (e t).1 (e t).2)
        (K₁ (e t).1 (e t).2 ∪ K₂ (e t).1 (e t).2) (K'₁ (e t).1 (e t).2 ∪ K'₂ (e t).1 (e t).2))
      (realizeT (e t).2 (y (e t).1)) ρ₀ else 0) ≤ ((6 * q : ℕ) : ℝ≥0∞) * (κ₁ + κ₂) :=
    uavg_mask_le_mass e G hinj hcard _
      (fun p v ↦ (runtimeR m₀).totalWeight I
        (portMass (SpongeQ X Z Sv M') (H₁ p v ∪ H₂ p v) (K₁ p v ∪ K₂ p v) (K'₁ p v ∪ K'₂ p v))
        (realizeT v (y p)) ρ₀) (fun _ _ ↦ le_rfl) (6 * q) (κ₁ + κ₂)
      (fun _ _ ↦ ENNReal.ofReal ρ₀.trace.re) (fun _ _ ↦ htr) fun p ↦
      sum_totalWeight_portMass_union_le_inv I (SpongeQ X Z Sv M') m₀ lab
        (fun v ↦ realizeT v (y p)) (fun _ ↦ ρ₀) (fun _ ↦ hρ) (hview p) (Inv₁ p) (Inv₂ p)
        (hinv₁ p) (hinv₂ p) (H₁ p) (H₂ p) (K₁ p) (K'₁ p) (K₂ p) (K'₂ p) κ₁ κ₂ (src₁ p) (src₂ p)
        (hqQ p)
  -- the table-level joint mass through the mismatch
  have htab := uavg_mask_portMass_le_joint m₀ I G (fun t ↦ y (e t).1) (fun t ↦ hdisc _)
    (fun t ↦ hy _) (fun _ ↦ ρ₀) (fun _ ↦ hρ) (fun _ ↦ querySupportedOn_initR m₀ ρ.matrix) B hB
    (SpongeQ X Z Sv M') (fun t ↦ H₁ (e t).1 (e t).2 ∪ H₂ (e t).1 (e t).2)
    (fun t ↦ K₁ (e t).1 (e t).2 ∪ K₂ (e t).1 (e t).2)
    (fun t ↦ K'₁ (e t).1 (e t).2 ∪ K'₂ (e t).1 (e t).2) (fun t ↦ w t.1) (fun t ↦ (e t).2) hv q
    (fun t ↦ hqQ _ _) (κ₁ + κ₂) c hdata hc
  have hμ : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (Hh t.1) (Hk t.1) (Hk' t.1)) (realizeT (w t.1) (y (pOf t.1))) ρ₀ else 0) ≤
      ((6 * q : ℕ) : ℝ≥0∞) * (κ₁ + κ₂ + c) := by
    refine le_trans (uavg_mono fun t ↦ ?_) htab
    by_cases hG : G t
    · simp only [hG, ↓reduceIte]
      rw [hp t hG]
      obtain ⟨h1, h2, h3⟩ := hcov t hG
      exact totalWeight_portMass_mono I (SpongeQ X Z Sv M') m₀ h1 h2 h3 _ hρ
    · simp [hG]
  exact uavg_win_le_hybTermS I L Hh Hk Hk' hL m₀ (fun θ ↦ realizeT (w θ) (y (pOf θ)))
    (fun _ ↦ ρ) (fun _ ↦ f) hE q (fun θ ↦ hq _ _) G (κ₁ + κ₂ + c) ν hμ hν

end assembly

end leanSphincs.QuantumGame.Qrpm.Mass

end
