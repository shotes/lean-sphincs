module

public import Proof.Qrpm.Assembly.MassAssembly
public import Proof.Quantum.Stopped.GradesPrior

@[expose] public section

/-!
# Structural-only masks: no digest cells in the static hybrid

The standard profile must not hide whole stopped windows in the static hybrid (the window charge
`18 L / 2^160` per cell is quadratic in `q`). The alternative proved here: the masked hybrid hides
**only structural cells** (weight `u`, one compatible secret chunk per cell), no `H_msg` cell; the
digest is read and programmed by the stopped scan at each first request, and the records meeting
the fresh window are paid separately by D's prior-window charge, at capacity load eighteen.

* `uavg_win_le_hybTermS_struct`: the masked hybrid with one (structural) source family and the
  first-meeting mass `c`, no digest family: `(√(E P₂) + hybTermS q (κ + c) ν)² + bad`.
* `hybTermS_struct_keccak`: at `u = 2^-160`, the hidden term is `12 q / 2^80`, independent of `L`
  (both profiles; `L` is not assumed `1`).
* `avg_diagMass_prior_load18`: D's prior-window mass with at most eighteen labels per transformed
  cell: `priorRate (18 t) L = 18 t L / 2^160` times the trace, for record grade `t`.
* `priorBudget_load18_eq`, `priorBudget_load18_ledger_lt`: the amplitude over `s = p.limit` fresh
  requests, `2 s √(18 T L / 2^160)`, with `L = Stopped.limit p` (`2^20` standard, `1` automated),
  is `< 1/16` for the ledger `T = 6 (2q + 920 + K + P)`, `q ≤ 2^64`, `K + P ≤ 2^70`.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

/-! ## The empty source family -/

section empty

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]

/-- **No hidden cells**: weight `0`. -/
def emptySources (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop) :
    Sources X Z S M' Sv Dv lab Inv (fun _ ↦ ∅) (fun _ ↦ ∅) (fun _ ↦ ∅) 0 where
  sh _ _ := ∅
  sk _ _ := ∅
  sk' _ _ := ∅
  Fh _ _ _ _ := ∅
  Fk _ _ _ _ := ∅
  Fk' _ _ _ _ := ∅
  hFh _ _ _ _ _ := rfl
  hFk _ _ _ _ _ := rfl
  hFk' _ _ _ _ _ := rfl
  hh _ _ _ _ hz _ := hz.elim
  hk _ _ _ _ hy _ := hy.elim
  hk' _ _ _ _ hy _ := hy.elim
  hκh _ _ _ := by simp
  hκk _ _ _ := by simp
  hκk' _ _ _ := by simp

end empty

/-! ## The structural-only masked hybrid -/

section struct

variable {Θ : Type*} [Fintype Θ] {E' : Type*} [Fintype E'] [Nonempty E'] {P : Type*} [Fintype P]
  {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {M' : Type} [Fintype M'] [DecidableEq M'] {good : LazyProg X Z Sv Dv → Prop}
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ]

/-- **The masked hybrid with structural masks only**: the cover sets lie in one family of hidden
cells with sources of weight `κ` (no digest cells), plus the first-meeting mass `c`. -/
theorem uavg_win_le_hybTermS_struct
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
    (Inv : P → ((s : Sv) → Dv s) → HwReg X Z (Finset Sv × M') → Prop)
    (hinv : ∀ p v, (runtimeR m₀).ForallQueries I
      (invSupp (runtimeR m₀) (SpongeQ X Z Sv M') (Inv p v)) (realizeT v (y p))
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (H : P → ((s : Sv) → Dv s) → Set Z) (K K' : P → ((s : Sv) → Dv s) → Set X) (κ : ℝ≥0∞)
    (src : ∀ p, Sources X Z Sv M' Sv Dv lab (Inv p) (H p) (K p) (K' p) κ)
    (hcov : ∀ t, G t → Hh t.1 ⊆ H (e t).1 (e t).2 ∧ Hk t.1 ⊆ K (e t).1 (e t).2 ∧
      Hk' t.1 ⊆ K' (e t).1 (e t).2)
    (c : ℝ≥0∞)
    (hc : uavg (fun t ↦ if G t then revW m₀ I (B t) (realizeT (e t).2 (y (e t).1))
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ c)
    (ν : ℝ≥0∞)
    (hν : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (readMass (Hh t.1) (Hk t.1) (Hk' t.1)) (realizeT (w t.1) (y (pOf t.1)))
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ ν) :
    uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (realizeT (w θ) (y (pOf θ))) ρ f E) ≤
      (uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (realizeT (w θ) (y (pOf θ))) ρ f E) ^
          (2⁻¹ : ℝ) + hybTermS q (κ + c) ν) ^ 2 +
        (Fintype.card (Θ × E') : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun t ↦ ¬G t).card := by
  have h := uavg_win_le_hybTermS_joint I m₀ y hdisc hy ρ f hE q hq pOf w L Hh Hk Hk' hL e G hinj
    hcard hp B hB hv lab hview Inv Inv hinv hinv H (fun _ _ ↦ ∅) K K' (fun _ _ ↦ ∅)
    (fun _ _ ↦ ∅) κ 0 src (fun p ↦ emptySources lab (Inv p))
    (fun t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := hcov t ht
      exact ⟨fun z hz ↦ Or.inl (h1 hz), fun x hx ↦ Or.inl (h2 hx), fun x hx ↦ Or.inl (h3 hx)⟩)
    c hc ν hν
  rwa [add_zero] at h

/-- **Structural masks only, at `u = 2^-160`**: the hidden term is `12 q / 2^80`, for every
cutoff `L` (no digest cell is hidden). -/
theorem hybTermS_struct_keccak (q : ℕ) (ν : ℝ≥0∞) :
    hybTermS q ((2 : ℝ≥0∞) ^ 160)⁻¹ ν = 12 * q * ((2 : ℝ≥0∞) ^ 80)⁻¹ + ν ^ (2⁻¹ : ℝ) := by
  rw [hybTermS_eq, sqrt_inv_two_pow_160]

/-- With a first-meeting mass `c` beside the structural weight: `12 q / 2^80 + 12 q √c + √ν`. -/
theorem hybTermS_struct_keccak_le (q : ℕ) (c ν : ℝ≥0∞) :
    hybTermS q (((2 : ℝ≥0∞) ^ 160)⁻¹ + c) ν ≤
      12 * q * ((2 : ℝ≥0∞) ^ 80)⁻¹ + 12 * q * c ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) := by
  refine (hybTermS_add_le q _ c ν).trans_eq ?_
  rw [hybTermS_struct_keccak]
  ring

/-- **The first-meeting mass under the same square root**: if `c ≤ 18 · 2^-160`, the joint term
`√(2^-160 + c)` is at most `√19 · 2^-80`, so the hidden term is at most `53 q / 2^80`
(splitting `√u + √c` would cost `12 (1 + √18) q / 2^80 > 62 q / 2^80`). -/
theorem hybTermS_struct_le_53 (q : ℕ) {c : ℝ≥0∞} (hc : c ≤ 18 * ((2 : ℝ≥0∞) ^ 160)⁻¹)
    (ν : ℝ≥0∞) :
    hybTermS q (((2 : ℝ≥0∞) ^ 160)⁻¹ + c) ν ≤ 53 * q * ((2 : ℝ≥0∞) ^ 80)⁻¹ + ν ^ (2⁻¹ : ℝ) :=
  (hybTermS_mono (add_le_add le_rfl hc) le_rfl).trans (hybTermS_load18_keccak q ν)

end struct

/-! ## The separate prior-window charge at load eighteen -/

section prior

open Stopped Stopped.Grades Spec

variable {X Y Λ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq Λ]

/-- **The prior-window mass at capacity load eighteen**: on record grade at most `t`, with at
most eighteen labels per transformed cell, the mass meeting a fresh window of length `L` averages
to at most `18 t L / 2^160` times the trace. -/
theorem avg_diagMass_prior_load18 {α : Type} [Fintype α] (db : α → Database X Y) {E : Finset X}
    {t : ℕ} {σ : Matrix α α ℂ} (hpsd : σ.PosSemidef)
    (hσ : QuerySupportedOn (fun a ↦ dbGrade E (db a)) (Set.Iic t) σ) (addr : α → Base → Λ)
    (haddr : ∀ a, Function.Injective (addr a)) (lab : X → Finset Λ)
    (hnull : ∀ a, Null (addr a) lab E) (h18 : ∀ x, (lab x).card ≤ 18) (L : ℕ) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ (supp (db a)).biUnion lab, d ∈ window (addr a) b L} σ) ≤
      priorRate (18 * t) L * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_prior_le db hpsd hσ addr haddr lab hnull h18 L

theorem priorRate_load18 (T L : ℕ) :
    priorRate (18 * T) L = 18 * T * L / 2 ^ 160 := by
  rw [priorRate]
  push_cast
  ring_nf

/-- The amplitude over `s` fresh requests at load eighteen: `2 s √(18 T L / 2^160)`. -/
theorem priorBudget_load18_eq (s T L : ℕ) :
    priorBudget s (18 * T) L = 2 * s * ((18 * T * L / 2 ^ 160 : ℝ≥0∞)) ^ (2⁻¹ : ℝ) := by
  rw [priorBudget_eq]
  push_cast
  ring_nf

/-- **Both profiles at load eighteen**: for `18 T ≤ 2^77`, `2 s √(18 T L / 2^160) < 1/16` with
`s = p.limit` and `L = Stopped.limit p`. -/
theorem priorBudget_load18_lt (p : Profile) {T : ℕ} (hT : 18 * T ≤ 2 ^ 77) :
    priorBudget p.limit (18 * T) (limit p) < 16⁻¹ :=
  priorBudget_lt p hT

/-- **The ledger at load eighteen**: `T = 6 (2q + 920 + K + P)` with `q ≤ 2^64` and
`K + P ≤ 2^70` (coherent choice `2q`, the verifier's `920` calls, honest reads `K`, programmed
points `P`). -/
theorem priorBudget_load18_ledger_lt (p : Profile) {q K P : ℕ} (hq : q ≤ 2 ^ 64)
    (hKP : K + P ≤ 2 ^ 70) :
    priorBudget p.limit (18 * (6 * (2 * q + 920 + K + P))) (limit p) < 16⁻¹ :=
  priorBudget_load18_lt p (by norm_num at hq hKP ⊢; omega)

/-- **The frozen scan budget**: with `q` the count passed to the budget (`2q` under coherent
choice), the load-eighteen ledger `18 · 6 (q + 920 + K + P)` is within `T = 108 q + 2^53` when
`108 (920 + K + P) ≤ 2^53`, and its amplitude is `< 1/16` for `q ≤ 2^65`. -/
theorem priorBudget_load18_frozen (p : Profile) {q K P : ℕ} (hq : q ≤ 2 ^ 65)
    (hKP : 108 * (920 + K + P) ≤ 2 ^ 53) :
    priorBudget p.limit (18 * (6 * (q + 920 + K + P))) (limit p) ≤
        priorBudget p.limit (108 * q + 2 ^ 53) (limit p) ∧
      priorBudget p.limit (108 * q + 2 ^ 53) (limit p) < 16⁻¹ :=
  ⟨priorBudget_mono le_rfl (by omega) le_rfl, priorBudget_lt p (by omega)⟩

end prior

end leanSphincs.QuantumGame.Qrpm.Mass

end
