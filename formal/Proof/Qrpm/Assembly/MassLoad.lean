module

public import Proof.Qrpm.Assembly.MassSources
public import Proof.Quantum.Stopped.Basic

@[expose] public section

/-!
# Load-weighted sources of the `H_msg` cells, and the joint structural + digest mass

The transformed cells read by one `H_msg` call are an `h`-cell (the capacity `capZ`), a `k`-cell
(the input block `blkX`) and a `k'`-cell (the rate `rateX`), as functions of a label `ℓ` (for P2:
a message and a randomizer, `Req × Base`) and of public context `γ`. A label is *hidden* at the
hidden values `v` when one of its sources `s` (for P2: the private base of its message) takes a
value in its bad set `bad ℓ s` (for P2: the bases whose stopped window visits the randomizer).

On a static good condition `good γ`:

* the capacity map has load at most `m` (`∀ z, |{ℓ | capZ γ ℓ = z}| ≤ m`, CapLoad's literal form),
* the block and rate maps are injective,

and each label weighs `∑ₛ |bad ℓ s| / |Dv s| ≤ β`. Then:

* `hmsgSources`: Sources' data for the hidden cells, with per-cell weight `m β`
  (`sum_cellSrc_le`: a cell names at most `m` labels, resp. one, and each weighs `β`).
* `structSources`: a unique undisclosed predecessor carried by each hidden structural cell weighs
  `u` (one source per cell, not a sum over chain ranks).
* `sum_totalWeight_joint_le` (**the joint transformed mass**): the structural and digest hidden
  cells together cost `(u + m β)` per call of the ports `Q`, as one mass.
* Windows (`windowBases`): a randomizer is visited by the stopped window `Stopped.window` of at
  most `L` bases, so `β ≤ L / 2^160` (`windowBases_weight_le`); for the automated profile
  (`Stopped.limit .automated = 1`) `β = 2^-160`.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

/-! ## The sources of a labelled cell -/

section cellSrc

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] {γ : Type}
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]
  (srcs : Lab → Finset Sv) (bad : Lab → (s : Sv) → Finset (Dv s)) (good : γ → Prop)
  [DecidablePred good] (ctx : ((s : Sv) → Dv s) → γ) {C : Type} [DecidableEq C]
  (c : γ → Lab → C)

/-- **The values of the source `s` putting the cell `y` in the hidden set**: the bad values of `s`
for the labels with cell `y` sourced at `s`, on the good condition (`∅` off it). -/
def cellSrc (y : C) (s : Sv) (v : (s : Sv) → Dv s) : Finset (Dv s) :=
  if good (ctx v) then
    (Finset.univ.filter fun ℓ ↦ c (ctx v) ℓ = y ∧ s ∈ srcs ℓ).biUnion fun ℓ ↦ bad ℓ s
  else ∅

/-- The cell sources do not depend on the value of the source itself, when the context does not
depend on any source value. -/
theorem cellSrc_update
    (hctx : ∀ ℓ s v (d : Dv s), s ∈ srcs ℓ → ctx (Function.update v s d) = ctx v)
    (y : C) (s : Sv) (v : (s : Sv) → Dv s) (d : Dv s) :
    cellSrc srcs bad good ctx c y s (Function.update v s d) = cellSrc srcs bad good ctx c y s v := by
  by_cases h : ∃ ℓ, s ∈ srcs ℓ
  · obtain ⟨ℓ, hℓ⟩ := h
    unfold cellSrc
    rw [hctx ℓ s v d hℓ]
  · push Not at h
    have he : ∀ v', (Finset.univ.filter fun ℓ ↦ c (ctx v') ℓ = y ∧ s ∈ srcs ℓ) = ∅ := fun v' ↦
      Finset.filter_eq_empty_iff.mpr fun ℓ _ hℓ ↦ h ℓ hℓ.2
    unfold cellSrc
    simp only [he, Finset.biUnion_empty, ite_self]

theorem mem_cellSrc {v : (s : Sv) → Dv s} (hg : good (ctx v)) {ℓ : Lab} {y : C}
    (hc : c (ctx v) ℓ = y) {s : Sv} (hs : s ∈ srcs ℓ) (hb : v s ∈ bad ℓ s) :
    v s ∈ cellSrc srcs bad good ctx c y s v := by
  unfold cellSrc
  simp only [hg, ↓reduceIte]
  exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hs⟩, hb⟩

/-- **A cell weighs at most its load times the label weight**: if at most `n` labels share a cell
on the good condition and each label weighs at most `β`, the cell's sources weigh at most
`n β`. -/
theorem sum_cellSrc_le (n : ℕ)
    (hload : ∀ g, good g → ∀ y, (Finset.univ.filter fun ℓ ↦ c g ℓ = y).card ≤ n) (β : ℝ≥0∞)
    (hβ : ∀ ℓ, ∑ s ∈ srcs ℓ, ((bad ℓ s).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ β)
    (y : C) (v : (s : Sv) → Dv s) :
    ∑ s, ((cellSrc srcs bad good ctx c y s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤
      n * β := by
  by_cases hg : good (ctx v)
  · set w : Lab → Sv → ℝ≥0∞ := fun ℓ s ↦
      ((bad ℓ s).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ with hw
    have hcell : ∀ s, ((cellSrc srcs bad good ctx c y s v).card : ℝ≥0∞) *
        (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤
          ∑ ℓ, if c (ctx v) ℓ = y ∧ s ∈ srcs ℓ then w ℓ s else 0 := fun s ↦ by
      unfold cellSrc
      simp only [hg, ↓reduceIte]
      rw [← Finset.sum_filter]
      simp only [hw]
      rw [← Finset.sum_mul]
      gcongr
      exact_mod_cast Finset.card_biUnion_le
    calc _ ≤ ∑ s, ∑ ℓ, (if c (ctx v) ℓ = y ∧ s ∈ srcs ℓ then w ℓ s else 0) :=
          Finset.sum_le_sum fun s _ ↦ hcell s
      _ = ∑ ℓ, ∑ s, (if c (ctx v) ℓ = y ∧ s ∈ srcs ℓ then w ℓ s else 0) := Finset.sum_comm
      _ = ∑ ℓ, if c (ctx v) ℓ = y then ∑ s ∈ srcs ℓ, w ℓ s else 0 := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          by_cases hℓ : c (ctx v) ℓ = y
          · simp only [hℓ, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
          · simp [hℓ]
      _ ≤ ∑ ℓ, if c (ctx v) ℓ = y then β else 0 :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            split_ifs
            · exact hβ ℓ
            · exact le_rfl
      _ = ((Finset.univ.filter fun ℓ ↦ c (ctx v) ℓ = y).card : ℝ≥0∞) * β := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * β := by
          gcongr
          exact_mod_cast hload _ hg y
  · unfold cellSrc
    simp [hg]

/-- An injective cell map has load one. -/
theorem card_filter_le_one_of_injective {Lab C : Type} [Fintype Lab] [DecidableEq C]
    {f : Lab → C} (hf : Function.Injective f) (y : C) :
    (Finset.univ.filter fun ℓ ↦ f ℓ = y).card ≤ 1 :=
  Finset.card_le_one.mpr fun _a ha _b hb ↦
    hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

end cellSrc

/-! ## The `H_msg` sources -/

section hmsg

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {γ : Type}

/-- The cells read by the `H_msg` calls of a labelled family: capacity, block and rate. -/
structure LabCells (X Z Lab γ : Type) where
  /-- The `h`-cell (capacity) of a label. -/
  capZ : γ → Lab → Z
  /-- The `k`-cell (input block) of a label. -/
  blkX : γ → Lab → X
  /-- The `k'`-cell (rate) of a label. -/
  rateX : γ → Lab → X

variable (cells : LabCells X Z Lab γ) (srcs : Lab → Finset Sv) (bad : Lab → (s : Sv) → Finset (Dv s))
  (good : γ → Prop) [DecidablePred good] (ctx : ((s : Sv) → Dv s) → γ)

/-- A label is hidden at `v` when one of its sources takes a bad value. -/
def LabHidden (ℓ : Lab) (v : (s : Sv) → Dv s) : Prop :=
  ∃ s ∈ srcs ℓ, v s ∈ bad ℓ s

/-- The hidden capacity cells, on the good condition. -/
def hidH (v : (s : Sv) → Dv s) : Set Z :=
  {z | good (ctx v) ∧ ∃ ℓ, LabHidden srcs bad ℓ v ∧ cells.capZ (ctx v) ℓ = z}

/-- The hidden block cells, on the good condition. -/
def hidK (v : (s : Sv) → Dv s) : Set X :=
  {x | good (ctx v) ∧ ∃ ℓ, LabHidden srcs bad ℓ v ∧ cells.blkX (ctx v) ℓ = x}

/-- The hidden rate cells, on the good condition. -/
def hidK' (v : (s : Sv) → Dv s) : Set X :=
  {x | good (ctx v) ∧ ∃ ℓ, LabHidden srcs bad ℓ v ∧ cells.rateX (ctx v) ℓ = x}

/-- **The `H_msg` sources with capacity load `m`** on an invariant `Inv` under which a disclosed
source of a hidden label has its three cells hardwired (`hdisc`): per cell the weight is `m β`. -/
def hmsgSources (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hctx : ∀ ℓ s v (d : Dv s), s ∈ srcs ℓ → ctx (Function.update v s d) = ctx v)
    (hdisc : ∀ v r ℓ s, Inv v r → good (ctx v) → s ∈ srcs ℓ → v s ∈ bad ℓ s → s ∈ lab r →
      r.2.1.1 (cells.capZ (ctx v) ℓ) ≠ none ∧ r.2.1.2.1 (cells.blkX (ctx v) ℓ) ≠ none ∧
        r.2.1.2.2 (cells.rateX (ctx v) ℓ) ≠ none)
    (m : ℕ) (hm : 1 ≤ m)
    (hload : ∀ g, good g → ∀ z, (Finset.univ.filter fun ℓ ↦ cells.capZ g ℓ = z).card ≤ m)
    (hblk : ∀ g, good g → Function.Injective (cells.blkX g))
    (hrate : ∀ g, good g → Function.Injective (cells.rateX g)) (β : ℝ≥0∞)
    (hβ : ∀ ℓ, ∑ s ∈ srcs ℓ, ((bad ℓ s).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ β) :
    Sources X Z S M' Sv Dv lab Inv (hidH cells srcs bad good ctx) (hidK cells srcs bad good ctx)
      (hidK' cells srcs bad good ctx) (m * β) where
  sh _ _ := Finset.univ
  sk _ _ := Finset.univ
  sk' _ _ := Finset.univ
  Fh z _ s v := cellSrc srcs bad good ctx cells.capZ z s v
  Fk y _ s v := cellSrc srcs bad good ctx cells.blkX y s v
  Fk' y _ s v := cellSrc srcs bad good ctx cells.rateX y s v
  hFh z _ s v d := cellSrc_update srcs bad good ctx cells.capZ hctx z s v d
  hFk y _ s v d := cellSrc_update srcs bad good ctx cells.blkX hctx y s v d
  hFk' y _ s v d := cellSrc_update srcs bad good ctx cells.rateX hctx y s v d
  hh v z r hI hz hn := by
    obtain ⟨hg, ℓ, ⟨s, hs, hb⟩, rfl⟩ := hz
    exact ⟨s, Finset.mem_univ _, fun hl ↦ (hdisc v r ℓ s hI hg hs hb hl).1 hn,
      mem_cellSrc srcs bad good ctx cells.capZ hg rfl hs hb⟩
  hk v y r hI hy hn := by
    obtain ⟨hg, ℓ, ⟨s, hs, hb⟩, rfl⟩ := hy
    exact ⟨s, Finset.mem_univ _, fun hl ↦ (hdisc v r ℓ s hI hg hs hb hl).2.1 hn,
      mem_cellSrc srcs bad good ctx cells.blkX hg rfl hs hb⟩
  hk' v y r hI hy hn := by
    obtain ⟨hg, ℓ, ⟨s, hs, hb⟩, rfl⟩ := hy
    exact ⟨s, Finset.mem_univ _, fun hl ↦ (hdisc v r ℓ s hI hg hs hb hl).2.2 hn,
      mem_cellSrc srcs bad good ctx cells.rateX hg rfl hs hb⟩
  hκh z _ v := sum_cellSrc_le srcs bad good ctx cells.capZ m hload β hβ z v
  hκk y _ v := (sum_cellSrc_le srcs bad good ctx cells.blkX 1
      (fun g hg y ↦ card_filter_le_one_of_injective (hblk g hg) y) β hβ y v).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le)
  hκk' y _ v := (sum_cellSrc_le srcs bad good ctx cells.rateX 1
      (fun g hg y ↦ card_filter_le_one_of_injective (hrate g hg) y) β hβ y v).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) zero_le)

end hmsg

/-! ## Unique structural sources -/

section structural

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)]

/-- **Unique structural sources**: every hidden structural cell not hardwired on the invariant has
at most one designated predecessor (`pZ`, `pK`, `pK'`, read off the cell by its address), which is
undisclosed and whose value the cell carries literally (`cZ`, `cK`, `cK'`). A predecessor's value
space has at least `1/u` points. Per cell the weight is `u`: one source per cell, for all ranks at
once. -/
def structSources (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (Hh : ((s : Sv) → Dv s) → Set Z) (Hk Hk' : ((s : Sv) → Dv s) → Set X)
    (pZ : Z → Option Sv) (pK pK' : X → Option Sv)
    (cZ : Z → (s : Sv) → Dv s) (cK cK' : X → (s : Sv) → Dv s)
    (hZ : ∀ v z r, Inv v r → z ∈ Hh v → r.2.1.1 z = none →
      ∃ s, pZ z = some s ∧ s ∉ lab r ∧ v s = cZ z s)
    (hK : ∀ v y r, Inv v r → y ∈ Hk v → r.2.1.2.1 y = none →
      ∃ s, pK y = some s ∧ s ∉ lab r ∧ v s = cK y s)
    (hK' : ∀ v y r, Inv v r → y ∈ Hk' v → r.2.1.2.2 y = none →
      ∃ s, pK' y = some s ∧ s ∉ lab r ∧ v s = cK' y s)
    (u : ℝ≥0∞)
    (hu : ∀ s, ((∃ z, pZ z = some s) ∨ (∃ y, pK y = some s) ∨ (∃ y, pK' y = some s)) →
      (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ u) :
    Sources X Z S M' Sv Dv lab Inv Hh Hk Hk' u where
  sh z _ := (pZ z).toFinset
  sk y _ := (pK y).toFinset
  sk' y _ := (pK' y).toFinset
  Fh z _ s _ := {cZ z s}
  Fk y _ s _ := {cK y s}
  Fk' y _ s _ := {cK' y s}
  hFh _ _ _ _ _ := rfl
  hFk _ _ _ _ _ := rfl
  hFk' _ _ _ _ _ := rfl
  hh v z r hI hz hn := by
    obtain ⟨s, hp, hl, hv⟩ := hZ v z r hI hz hn
    exact ⟨s, by simp [hp], hl, by simp [hv]⟩
  hk v y r hI hy hn := by
    obtain ⟨s, hp, hl, hv⟩ := hK v y r hI hy hn
    exact ⟨s, by simp [hp], hl, by simp [hv]⟩
  hk' v y r hI hy hn := by
    obtain ⟨s, hp, hl, hv⟩ := hK' v y r hI hy hn
    exact ⟨s, by simp [hp], hl, by simp [hv]⟩
  hκh z _ _ := by
    cases h : pZ z with
    | none => simp
    | some s => simpa using hu s (Or.inl ⟨z, h⟩)
  hκk y _ _ := by
    cases h : pK y with
    | none => simp
    | some s => simpa using hu s (Or.inr (Or.inl ⟨y, h⟩))
  hκk' y _ _ := by
    cases h : pK' y with
    | none => simp
    | some s => simpa using hu s (Or.inr (Or.inr ⟨y, h⟩))

end structural

/-! ## The joint transformed mass -/

section joint

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {γ : Type}
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg}

/-- **The joint transformed mass of the structural and `H_msg` cells.** Structural hidden cells
with unique sources (weight `u`) together with the `H_msg` cells of a labelled family of
capacity load `m` (weight `m β`): over at most `q` calls of the ports `Q`, the hidden mass of the
union is at most `(u + m β) q` times the traces. One mass, to be put under one square root. -/
theorem sum_totalWeight_joint_le (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef)
    (hview : ∀ j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv v)) (x v) (ρ v))
    {Hh : ((s : Sv) → Dv s) → Set Z} {Hk Hk' : ((s : Sv) → Dv s) → Set X} {uS : ℝ≥0∞}
    (str : Sources X Z S M' Sv Dv lab Inv Hh Hk Hk' uS)
    (cells : LabCells X Z Lab γ) (srcs : Lab → Finset Sv) (bad : Lab → (s : Sv) → Finset (Dv s))
    (good : γ → Prop) [DecidablePred good] (ctx : ((s : Sv) → Dv s) → γ) {m : ℕ} {β : ℝ≥0∞}
    (hm : Sources X Z S M' Sv Dv lab Inv (hidH cells srcs bad good ctx)
      (hidK cells srcs bad good ctx) (hidK' cells srcs bad good ctx) (m * β)) {q : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (x v) (portCharge fun i ↦ if Q i then 1 else 0) q) :
    ∑ v, (runtimeR m₀).totalWeight I
        (portMass Q (Hh v ∪ hidH cells srcs bad good ctx v) (Hk v ∪ hidK cells srcs bad good ctx v)
          (Hk' v ∪ hidK' cells srcs bad good ctx v)) (x v) (ρ v) ≤
      (uS + m * β) * (q * ∑ v, ENNReal.ofReal (ρ v).trace.re) :=
  sum_totalWeight_portMass_union_le_inv I Q m₀ lab x ρ hρ hview Inv Inv hinv hinv Hh _ Hk Hk' _ _
    uS (m * β) str hm hq

end joint

/-! ## Window incidence -/

section window

open Stopped

/-- The bases whose stopped window of length `L` starts at most `L - 1` randomizers before `R`. -/
def windowBases (R : Base) (L : ℕ) : Finset Base :=
  (Finset.range L).image fun i ↦ R - BitVec.ofNat 160 i

theorem card_windowBases_le (R : Base) (L : ℕ) : (windowBases R L).card ≤ L :=
  Finset.card_image_le.trans (Finset.card_range L).le

/-- **Window incidence**: an injective address `addr R` lies in the window of `b` exactly when `b`
is one of `windowBases R L`. -/
theorem mem_window_iff {D : Type} {addr : Base → D} (haddr : Function.Injective addr) (R b : Base)
    (L : ℕ) : addr R ∈ window addr b L ↔ b ∈ windowBases R L := by
  unfold window windowBases
  simp only [List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [← haddr h]
    simp
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp⟩

theorem card_base : Fintype.card Base = 2 ^ 160 := by
  simp [Base]

/-- **The label weight of a window**: at most `L / 2^160`. -/
theorem windowBases_weight_le (R : Base) (L : ℕ) :
    ((windowBases R L).card : ℝ≥0∞) * (Fintype.card Base : ℝ≥0∞)⁻¹ ≤
      L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  rw [card_base, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  exact_mod_cast card_windowBases_le R L

/-- At the automated profile the window is the single randomizer. -/
theorem windowBases_one (R : Base) : windowBases R 1 = {R} := by
  simp [windowBases]

end window

end leanSphincs.QuantumGame.Qrpm.Mass

end
