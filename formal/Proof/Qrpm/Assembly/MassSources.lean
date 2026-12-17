module

public import Proof.Quantum.Hybrid.GradedMasked
public import Proof.Quantum.Read.Event

@[expose] public section

/-!
# Hidden masses on an invariant, with joint sources

Graded's `sum_totalWeight_portMass_runtimeR_le` asks every hidden cell that is not hardwired to
name an undisclosed source in **every** register state. A cell whose source is disclosed but whose
slot is not yet programmed has none, so here the condition is asked only on the register states of
an invariant `Inv` that the inputs of the calls of the ports `Q` satisfy (`invSupp`).

* `Sources`: the sources of the hidden cells on the states of `Inv`, with per-cell weight `κ`.
* `sum_totalWeight_portMass_runtimeR_le_inv`: at most `κ q` times the traces for `q` calls.
* `totalWeight_portMass_union_le`, `sum_totalWeight_portMass_union_le_inv` (**the joint mass**):
  hidden sets added by union, each with its own sources, cost `κ₁ + κ₂` per call. The weights add
  as **masses**, per call, before any square root is taken.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

section congr

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-- **Calls supported on an invariant**: at the ports `Q`, the presented operator has no diagonal
mass on the register states outside `Inv`. -/
def invSupp (Q : spec.Port → Prop) (Inv : R.D → Prop) :
    ∀ (i : spec.Port) (E : QReg), Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop :=
  fun i _ σ ↦ Q i → ∀ a, ¬Inv a.1.2 → σ a a = 0

end congr

section diag

/-- The mass of a set is that of its part in `T` when the diagonal vanishes outside `T`. -/
theorem diagMass_eq_inter {α : Type} [Fintype α] (S T : Set α) {σ : Matrix α α ℂ}
    (h : ∀ a, a ∉ T → σ a a = 0) : diagMass S σ = diagMass (S ∩ T) σ := by
  unfold diagMass
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT, h a]

/-- The diagonal of a partial trace vanishes where every diagonal block does. -/
theorem traceRight_diag_eq_zero {α E : Type} [Fintype E] {σ : Matrix (α × E) (α × E) ℂ} {a : α}
    (h : ∀ e, σ (a, e) (a, e) = 0) : MatrixMap.traceRight α E σ a a = 0 := by
  rw [MatrixMap.traceRight_apply]
  exact Finset.sum_eq_zero fun e _ ↦ h e

end diag

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg}

variable (X Z S M' Sv Dv) in
/-- **The sources of the hidden cells** on the register states of an invariant `Inv`: every
hidden cell that is not hardwired in a state of `Inv` names sources, one of which is undisclosed
(`lab`) with its hidden value in a set `F` not depending on it; per cell the sets weigh at most
`κ`. -/
structure Sources (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X) (κ : ℝ≥0∞) where
  /-- The sources of an `h`-cell. -/
  sh : Z → HwReg X Z (Finset S × M') → Finset Sv
  /-- The sources of a `k`-cell. -/
  sk : X → HwReg X Z (Finset S × M') → Finset Sv
  /-- The sources of a `k'`-cell. -/
  sk' : X → HwReg X Z (Finset S × M') → Finset Sv
  /-- The values of a source that put the `h`-cell in the hidden set. -/
  Fh : Z → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  /-- The values of a source that put the `k`-cell in the hidden set. -/
  Fk : X → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  /-- The values of a source that put the `k'`-cell in the hidden set. -/
  Fk' : X → HwReg X Z (Finset S × M') → (s : Sv) → ((s : Sv) → Dv s) → Finset (Dv s)
  hFh : ∀ z r s v d, Fh z r s (Function.update v s d) = Fh z r s v
  hFk : ∀ y r s v d, Fk y r s (Function.update v s d) = Fk y r s v
  hFk' : ∀ y r s v d, Fk' y r s (Function.update v s d) = Fk' y r s v
  hh : ∀ v z r, Inv v r → z ∈ Hhv v → r.2.1.1 z = none →
    ∃ s ∈ sh z r, s ∉ lab r ∧ v s ∈ Fh z r s v
  hk : ∀ v y r, Inv v r → y ∈ Hkv v → r.2.1.2.1 y = none →
    ∃ s ∈ sk y r, s ∉ lab r ∧ v s ∈ Fk y r s v
  hk' : ∀ v y r, Inv v r → y ∈ Hk'v v → r.2.1.2.2 y = none →
    ∃ s ∈ sk' y r, s ∉ lab r ∧ v s ∈ Fk' y r s v
  hκh : ∀ z r v, ∑ s ∈ sh z r, ((Fh z r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ
  hκk : ∀ y r v, ∑ s ∈ sk y r, ((Fk y r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ
  hκk' : ∀ y r v, ∑ s ∈ sk' y r, ((Fk' y r s v).card : ℝ≥0∞) * (Fintype.card (Dv s) : ℝ≥0∞)⁻¹ ≤ κ

/-- The hidden sets of the ports `Q` on the states of `Inv`, empty elsewhere. -/
def invHidSet (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (Inv : HwReg X Z (Finset S × M') → Prop) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (recHwSpec X Z S M').Port) :
    Set ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) :=
  if Q i then extHidSet Hh Hk Hk' i ∩ {p | Inv p.2} else ∅

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- On the calls supported on the invariant, the hidden mass at the ports `Q` is that of the
states of the invariant. -/
theorem portMass_eq_invHidSet (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (Inv : HwReg X Z (Finset S × M') → Prop) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (recHwSpec X Z S M').Port) (E : QReg)
    (σ : Matrix (((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) × E)
      (((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) × E) ℂ)
    (hσ : Q i → ∀ a, ¬Inv a.1.2 → σ a a = 0) :
    portMass Q Hh Hk Hk' i (MatrixMap.traceRight _ E σ) =
      diagMass (invHidSet Q Inv Hh Hk Hk' i) (MatrixMap.traceRight _ E σ) := by
  by_cases hQ : Q i
  · simp only [portMass, invHidSet, hQ, ↓reduceIte]
    rw [congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') Hh Hk Hk') i) _]
    refine diagMass_eq_inter _ _ fun a ha ↦ traceRight_diag_eq_zero fun e ↦ ?_
    exact hσ hQ (a, e) ha
  · simp only [portMass, invHidSet, hQ, ↓reduceIte]
    exact (Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (Set.notMem_empty a) _).symm

/-- **The per-call hidden-mass bound for `runtimeR` on an invariant**: the sources are asked
only on the states of `Inv v`, which the inputs of the calls of the ports `Q` satisfy. -/
theorem sum_queryWeight_portMass_runtimeR_le_inv (Q : (recHwSpec X Z S M').Port → Prop)
    [DecidablePred Q] (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef) (j : ℕ)
    (hview : ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv v)) (x v) (ρ v))
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X) (κ : ℝ≥0∞)
    (src : Sources X Z S M' Sv Dv lab Inv Hhv Hkv Hk'v κ) :
    ∑ v, (runtimeR m₀).queryWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) j ≤
      κ * ∑ v, (runtimeR m₀).queryWeight I
        (fun i σ ↦ if Q i then ENNReal.ofReal σ.trace.re else 0) (x v) (ρ v) j := by
  have hw : ∀ v, (runtimeR m₀).queryWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) j =
      (runtimeR m₀).queryWeight I
        (fun i ↦ diagMass (invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i)) (x v) (ρ v) j :=
    fun v ↦ queryWeight_eq_of_forallQueries (runtimeR m₀) I
      (P := invSupp (runtimeR m₀) Q (Inv v))
      (w := portMass Q (Hhv v) (Hkv v) (Hk'v v))
      (w' := fun i ↦ diagMass (invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i))
      (fun i E σ hσ ↦ portMass_eq_invHidSet Q (Inv v) _ _ _ i E σ hσ) (x v) (ρ v) (hinv v) j
  rw [Finset.sum_congr rfl fun v _ ↦ hw v]
  refine sum_queryWeight_view_le_on (runtimeR m₀) I lab x ρ hρ j _ hview Q
    (fun v i ↦ invHidSet Q (Inv v) (Hhv v) (Hkv v) (Hk'v v) i)
    (fun v i hi ↦ ?_) (fun v i hi ↦ by simp only [invHidSet, hi, ↓reduceIte]; rfl)
    (sumPort (liftCells src.sh src.sk src.sk' ∅) fun _ _ ↦ ∅)
    (sumPort (liftCells src.Fh src.Fk src.Fk' fun _ _ ↦ ∅) fun _ _ _ _ ↦ ∅) (fun i p s v d ↦ ?_)
    (fun v i p hp ↦ ?_) κ (fun i p v ↦ ?_)
  · rcases i with i | T
    · exact absurd rfl hi
    · by_cases hQi : Q (Sum.inr T)
      · simp only [invHidSet, hQi, ↓reduceIte]
        exact Set.empty_inter _
      · simp only [invHidSet, hQi, ↓reduceIte]
        rfl
  · rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact src.hFh _ _ s v d
    · exact src.hFk _ _ s v d
    · exact src.hFk' _ _ s v d
    · exact src.hFh _ _ s v d
    · exact src.hFk _ _ s v d
    · exact src.hFk' _ _ s v d
    · rfl
    · rfl
  · by_cases hQi : Q i
    · simp only [invHidSet, hQi, ↓reduceIte] at hp
      obtain ⟨hp, hI⟩ := hp
      rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
      · exact src.hh v _ _ hI hp.1 hp.2
      · exact src.hk v _ _ hI hp.1 hp.2
      · exact src.hk' v _ _ hI hp.1 hp.2
      · exact src.hh v _ _ hI hp.1 hp.2
      · exact src.hk v _ _ hI hp.1 hp.2
      · exact src.hk' v _ _ hI hp.1 hp.2
      · exact hp.elim
      · exact hp.elim
    · simp only [invHidSet, hQi, ↓reduceIte] at hp
      exact hp.elim
  · rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact src.hκh _ _ v
    · exact src.hκk _ _ v
    · exact src.hκk' _ _ v
    · exact src.hκh _ _ v
    · exact src.hκk _ _ v
    · exact src.hκk' _ _ v
    · simp [sumPort, liftCells]
    · simp [sumPort]

/-- **The total hidden mass at the ports `Q` for `runtimeR`, on an invariant**: with at most `q`
calls of the ports `Q` on every path, summed over all calls and the hidden values, at most `κ q`
times the traces. -/
theorem sum_totalWeight_portMass_runtimeR_le_inv (Q : (recHwSpec X Z S M').Port → Prop)
    [DecidablePred Q] (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef)
    (hview : ∀ j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv v)) (x v) (ρ v))
    (Hhv : ((s : Sv) → Dv s) → Set Z) (Hkv Hk'v : ((s : Sv) → Dv s) → Set X) (κ : ℝ≥0∞)
    (src : Sources X Z S M' Sv Dv lab Inv Hhv Hkv Hk'v κ) {q : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (x v) (portCharge fun i ↦ if Q i then 1 else 0) q) :
    ∑ v, (runtimeR m₀).totalWeight I (portMass Q (Hhv v) (Hkv v) (Hk'v v)) (x v) (ρ v) ≤
      κ * (q * ∑ v, ENNReal.ofReal (ρ v).trace.re) := by
  refine (sum_totalWeight_le_of_forall (runtimeR m₀) I _ _ x ρ κ fun j ↦
    sum_queryWeight_portMass_runtimeR_le_inv I Q m₀ lab x ρ hρ j (hview j) Inv hinv Hhv Hkv Hk'v
      κ src).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦
    totalWeight_trace_le_of_isChargeBound' (runtimeR m₀) I Q (x v) (hq v) (hρ v)

/-- The hidden mass is monotone in the hidden sets. -/
theorem totalWeight_portMass_mono (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (m₀ : Finset S × M') {Hh Hh₂ : Set Z} {Hk Hk₂ Hk' Hk'₂ : Set X} (hh : Hh ⊆ Hh₂)
    (hk : Hk ⊆ Hk₂) (hk' : Hk' ⊆ Hk'₂) (x : QuantumComp Λ (recHwSpec X Z S M') Xf A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M')))
      ℂ} (hρ : ρ.PosSemidef) :
    (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') x ρ ≤
      (runtimeR m₀).totalWeight I (portMass Q Hh₂ Hk₂ Hk'₂) x ρ := by
  refine tsum_le_tsum fun j ↦ (runtimeR m₀).queryWeight_mono I (fun i σ _ ↦ ?_) x hρ j
  by_cases hQ : Q i
  · simp only [portMass, hQ, ↓reduceIte]
    rw [congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') Hh Hk Hk') i) σ,
      congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') Hh₂ Hk₂ Hk'₂) i) σ]
    refine diagMass_mono ?_ σ
    rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact fun p hp ↦ ⟨hh hp.1, hp.2⟩
    · exact fun p hp ↦ ⟨hk hp.1, hp.2⟩
    · exact fun p hp ↦ ⟨hk' hp.1, hp.2⟩
    · exact fun p hp ↦ ⟨hh hp.1, hp.2⟩
    · exact fun p hp ↦ ⟨hk hp.1, hp.2⟩
    · exact fun p hp ↦ ⟨hk' hp.1, hp.2⟩
    · exact fun p hp ↦ hp
    · exact fun p hp ↦ hp
  · simp only [portMass, hQ, ↓reduceIte, le_refl]

/-- **Hidden sets added by union**: the hidden mass of the union is at most the sum. -/
theorem totalWeight_portMass_union_le (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q]
    (m₀ : Finset S × M') (Hh Hh₂ : Set Z) (Hk Hk₂ Hk' Hk'₂ : Set X)
    (x : QuantumComp Λ (recHwSpec X Z S M') Xf A)
    {ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M')))
      ℂ} (hρ : ρ.PosSemidef) :
    (runtimeR m₀).totalWeight I (portMass Q (Hh ∪ Hh₂) (Hk ∪ Hk₂) (Hk' ∪ Hk'₂)) x ρ ≤
      (runtimeR m₀).totalWeight I (portMass Q Hh Hk Hk') x ρ +
        (runtimeR m₀).totalWeight I (portMass Q Hh₂ Hk₂ Hk'₂) x ρ := by
  simp only [QuantumRuntime.totalWeight]
  rw [← tsum_add]
  refine tsum_le_tsum fun j ↦ ((runtimeR m₀).queryWeight_mono I
    (w' := fun i σ ↦ portMass Q Hh Hk Hk' i σ + portMass Q Hh₂ Hk₂ Hk'₂ i σ)
    (fun i σ _ ↦ ?_) x hρ j).trans_eq (Xmss.Hybrid.queryWeight_add (runtimeR m₀) I _ _ x ρ j)
  by_cases hQ : Q i
  · simp only [portMass, hQ, ↓reduceIte]
    rw [congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') Hh Hk Hk') i) σ,
      congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') Hh₂ Hk₂ Hk'₂) i) σ,
      congrFun (congrFun (extWeight_hiddenMass_eq (t := recSpec S M') (Hh ∪ Hh₂) (Hk ∪ Hk₂)
        (Hk' ∪ Hk'₂)) i) σ]
    refine (diagMass_mono ?_ σ).trans (diagMass_union_le _ _ σ)
    rcases i with (((_ | _ | _) | (⟨z, upd⟩ | ⟨y, upd⟩ | ⟨y, upd⟩)) | c) | T
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.1.elim (fun h ↦ Or.inl ⟨h, hp.2⟩) fun h ↦ Or.inr ⟨h, hp.2⟩
    · exact fun p hp ↦ hp.elim
    · exact fun p hp ↦ hp.elim
  · simp only [portMass, hQ, ↓reduceIte, add_zero, le_refl]

/-- **The joint hidden mass of two families of hidden cells**, each with its own sources (on its
own invariant): the union costs `κ₁ + κ₂` per call of the ports `Q`. This is a bound on the
**mass**; the masked hybrid takes one square root of it. -/
theorem sum_totalWeight_portMass_union_le_inv (Q : (recHwSpec X Z S M').Port → Prop)
    [DecidablePred Q] (m₀ : Finset S × M') (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : ((s : Sv) → Dv s) → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : ((s : Sv) → Dv s) → Matrix (A × QReg.of (HwReg X Z (Finset S × M')))
      (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ)
    (hρ : ∀ v, (ρ v).PosSemidef)
    (hview : ∀ j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab x ρ j)
    (Inv₁ Inv₂ : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv₁ : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv₁ v)) (x v) (ρ v))
    (hinv₂ : ∀ v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv₂ v)) (x v) (ρ v))
    (Hh₁ Hh₂ : ((s : Sv) → Dv s) → Set Z) (Hk₁ Hk'₁ Hk₂ Hk'₂ : ((s : Sv) → Dv s) → Set X)
    (κ₁ κ₂ : ℝ≥0∞)
    (src₁ : Sources X Z S M' Sv Dv lab Inv₁ Hh₁ Hk₁ Hk'₁ κ₁)
    (src₂ : Sources X Z S M' Sv Dv lab Inv₂ Hh₂ Hk₂ Hk'₂ κ₂) {q : ℕ}
    (hq : ∀ v, IFreeM.IsChargeBound (x v) (portCharge fun i ↦ if Q i then 1 else 0) q) :
    ∑ v, (runtimeR m₀).totalWeight I
        (portMass Q (Hh₁ v ∪ Hh₂ v) (Hk₁ v ∪ Hk₂ v) (Hk'₁ v ∪ Hk'₂ v)) (x v) (ρ v) ≤
      (κ₁ + κ₂) * (q * ∑ v, ENNReal.ofReal (ρ v).trace.re) := by
  calc _ ≤ ∑ v, ((runtimeR m₀).totalWeight I (portMass Q (Hh₁ v) (Hk₁ v) (Hk'₁ v)) (x v) (ρ v) +
          (runtimeR m₀).totalWeight I (portMass Q (Hh₂ v) (Hk₂ v) (Hk'₂ v)) (x v) (ρ v)) :=
        Finset.sum_le_sum fun v _ ↦ totalWeight_portMass_union_le I Q m₀ _ _ _ _ _ _ (x v) (hρ v)
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ κ₁ * (q * ∑ v, ENNReal.ofReal (ρ v).trace.re) +
          κ₂ * (q * ∑ v, ENNReal.ofReal (ρ v).trace.re) :=
        add_le_add
          (sum_totalWeight_portMass_runtimeR_le_inv I Q m₀ lab x ρ hρ hview Inv₁ hinv₁ Hh₁ Hk₁ Hk'₁
            κ₁ src₁ hq)
          (sum_totalWeight_portMass_runtimeR_le_inv I Q m₀ lab x ρ hρ hview Inv₂ hinv₂ Hh₂ Hk₂ Hk'₂
            κ₂ src₂ hq)
    _ = _ := (add_mul _ _ _).symm

end runtimeR

end leanSphincs.QuantumGame.Qrpm.Mass

end
