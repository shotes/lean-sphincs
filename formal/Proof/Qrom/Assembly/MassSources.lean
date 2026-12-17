module

public import Proof.Qrom.Assembly.Mass
public import Proof.Quantum.Hybrid.Mismatch

@[expose] public section

/-!
# QROM hidden masses of the graded hybrid: one source per structural cell

The masses `μ` (sponge ports) and `ν` (read ports) of the graded hybrid
`Quantum.Xmss.Hybrid.uavg_win_runtime1R_le_graded_total`, for runtime 2 (`runtimeR`) with the
256-bit XOR answers.

* **Masses on an invariant** (`sum_totalWeight_portMass_runtimeR_le_inv`): Graded's
  `sum_totalWeight_portMass_runtimeR_le` asks every hidden cell that is not hardwired to name an
  undisclosed source in **every** register state; here only in the states of an invariant `Inv` that
  the inputs of the calls of the ports `Q` satisfy (`ForallQueries` of `invSupp Q Inv`): a template
  hardwires the cell of a position once all its inputs are disclosed.
* **One source per cell** (`oneSources`): each structural cell names the position it is a cell of
  (`posOf`, independent of the hidden values) and the hidden coordinates its input reads (`rd`,
  dependencies or a sealed secret); the cell fixes each such coordinate into a set `F` of at most
  `κ |Dv|` values. The source is one coordinate of `rd` that is not disclosed, whatever the arity:
  `κ` per call, not `|rd| κ`.
* **The 256-bit XOR digest and 160-bit secrets** (`frac_carry20_le`, `frac_word_le`): a structural
  dependency whose 20-byte truncation the cell carries, or a 160-bit secret the cell carries in
  full, costs `hiddenRate = 2^-160`.
* **The averaged masses** (`uavg_spongeMass_le`, `uavg_readMass_le`, `uavg_readMass_le_reads`):
  `μ ≤ q κ`, `ν ≤ c κ` for at most `q` sponge calls and `c` classical (resp. read) calls on every
  path, in exactly the form of `uavg_win_runtime1R_le_graded_total`'s `hμ`, `hν`.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Qrom.Mass

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
open _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

/-! ## Weights on the presented operators -/

section congr

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **Only the presented operators matter for the weights**: two weights that agree on the
inputs of the calls satisfying `P` give the same weights to a program whose calls all satisfy
`P`. -/
theorem queryWeight_congr_of_forallQueries
    {P : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (hw : ∀ i E σ, P i E σ →
      w i (MatrixMap.traceRight (spec.In i × R.D) E σ) =
        w' i (MatrixMap.traceRight (spec.In i × R.D) E σ))
    (x : QuantumComp L spec Ω A) (ρ : Matrix (A × R.D) (A × R.D) ℂ)
    (hx : R.ForallQueries I P x ρ) (j : ℕ) :
    R.queryWeight I w x ρ j = R.queryWeight I w' x ρ j := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ _ => rfl
  | primBind _ o k ih =>
    simp only [queryWeight_primBind]
    exact tsum_congr fun b ↦ ih b _ (hx b) j
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero =>
      simp only [queryWeight_queryBind_zero]
      exact hw i E _ hx.1
    | succ j =>
      simp only [queryWeight_queryBind_succ]
      exact tsum_congr fun r ↦ ih r _ (hx.2 r) j

/-- **Calls supported on an invariant**: at the ports `Q`, the presented operator has no diagonal
mass on the register states outside `Inv`. -/
def invSupp (Q : spec.Port → Prop) (Inv : R.D → Prop) :
    ∀ (i : spec.Port) (E : QReg), Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop :=
  fun i _ σ ↦ Q i → ∀ a, ¬Inv a.1.2 → σ a a = 0

end congr

/-! ## Diagonal masses on an invariant -/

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

/-! ## The view lemma for `runtimeR` on an invariant -/

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]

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

variable [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg}

/-- **Disclose's per-call hidden-mass bound for `runtimeR` on an invariant**
(`sum_queryWeight_portMass_runtimeR_le` with the sources asked only on the states of `Inv v`,
which the inputs of the calls of the ports `Q` satisfy). -/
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
    fun v ↦ queryWeight_congr_of_forallQueries (runtimeR m₀) I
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

end runtimeR

/-! ## One source per structural cell -/

section one

variable {X Z : Type} {S : Type} {M' : Type} {Sv : Type} [DecidableEq Sv] {Dv : Sv → Type}
  [∀ s, Fintype (Dv s)] {Pos : Type}

open scoped Classical in
/-- One coordinate read by `s` outside the disclosed set `R`, if any. -/
noncomputable def pickRd (rd : Pos → Finset Sv) (R : Finset Sv) (s : Pos) : Finset Sv :=
  if h : ∃ t ∈ rd s, t ∉ R then {h.choose} else ∅

theorem card_pickRd_le (rd : Pos → Finset Sv) (R : Finset Sv) (s : Pos) :
    (pickRd rd R s).card ≤ 1 := by
  unfold pickRd
  split
  · simp
  · simp

/-- **The source of a cell**: one undisclosed coordinate read by the position the cell names. -/
noncomputable def cellSrc (posOf : Z → Option Pos) (rd : Pos → Finset Sv)
    (lab : HwReg X Z (Finset S × M') → Finset Sv) (z : Z) (r : HwReg X Z (Finset S × M')) :
    Finset Sv :=
  (posOf z).elim ∅ (pickRd rd (lab r))

theorem card_cellSrc_le (posOf : Z → Option Pos) (rd : Pos → Finset Sv)
    (lab : HwReg X Z (Finset S × M') → Finset Sv) (z : Z) (r : HwReg X Z (Finset S × M')) :
    (cellSrc posOf rd lab z r).card ≤ 1 := by
  unfold cellSrc
  cases posOf z with
  | none => simp
  | some s => exact card_pickRd_le rd _ s

variable (X Z S M' Sv Dv) in
/-- **One source per structural cell.** The hidden cells are cells `cell v s` of positions `s`;
the position is read off the cell independently of the hidden values (`posOf`); the input of `s`
reads the hidden coordinates `rd s` and fixes each `t ∈ rd s` in `F z t`, at most `κ |Dv t|`
values; on the states of `Inv`, a structural cell that is not hardwired has a read coordinate that
is not disclosed. Then the hidden cells have sources weighing `κ` per call, whatever `|rd s|`. -/
noncomputable def oneSources (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (Inv : ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (Hhv : ((s : Sv) → Dv s) → Set Z) (κ : ℝ≥0∞)
    (cell : ((s : Sv) → Dv s) → Pos → Z) (posOf : Z → Option Pos) (rd : Pos → Finset Sv)
    (F : Z → (t : Sv) → Finset (Dv t))
    (hH : ∀ v z, z ∈ Hhv v → ∃ s, cell v s = z)
    (hpos : ∀ v s, posOf (cell v s) = some s)
    (hF : ∀ v s, ∀ t ∈ rd s, v t ∈ F (cell v s) t)
    (hinv : ∀ v r s, Inv v r → r.2.1.1 (cell v s) = none → ∃ t ∈ rd s, t ∉ lab r)
    (hκ : ∀ z t, ((F z t).card : ℝ≥0∞) * (Fintype.card (Dv t) : ℝ≥0∞)⁻¹ ≤ κ) :
    Sources X Z S M' Sv Dv lab Inv Hhv (fun _ ↦ ∅) (fun _ ↦ ∅) κ where
  sh := cellSrc posOf rd lab
  sk _ _ := ∅
  sk' _ _ := ∅
  Fh z _ t _ := F z t
  Fk _ _ _ _ := ∅
  Fk' _ _ _ _ := ∅
  hFh _ _ _ _ _ := rfl
  hFk _ _ _ _ _ := rfl
  hFk' _ _ _ _ _ := rfl
  hh v z r hI hz hnone := by
    obtain ⟨s, rfl⟩ := hH v z hz
    have hex := hinv v r s hI hnone
    have hsrc : cellSrc posOf rd lab (cell v s) r = {hex.choose} := by
      simp only [cellSrc, hpos v s, Option.elim_some, pickRd, dite_eq_left hex]
    exact ⟨hex.choose, by rw [hsrc]; exact Finset.mem_singleton_self _, hex.choose_spec.2,
      hF v s _ hex.choose_spec.1⟩
  hk _ _ _ _ hy := absurd hy (Set.notMem_empty _)
  hk' _ _ _ _ hy := absurd hy (Set.notMem_empty _)
  hκh z r _ := by
    refine (Finset.sum_le_card_nsmul _ _ κ fun t _ ↦ hκ z t).trans ?_
    rw [nsmul_eq_mul]
    calc ((cellSrc posOf rd lab z r).card : ℝ≥0∞) * κ ≤ 1 * κ := by
          gcongr
          exact_mod_cast card_cellSrc_le posOf rd lab z r
      _ = κ := one_mul _
  hκk _ _ _ := by rw [Finset.sum_empty]; exact zero_le
  hκk' _ _ _ := by rw [Finset.sum_empty]; exact zero_le

end one

/-! ## The rates of the XOR digest and of 160-bit secrets -/

/-- A structural dependency whose 20-byte truncation a cell carries costs `2^-160`. -/
theorem frac_carry20_le {D Pos : Type} (carried : D → Pos → List UInt8) (z : D) (s' : Pos) :
    ((carry20 carried z s').card : ℝ≥0∞) *
      (Fintype.card _root_.Quantum.Qrom.DigestResponse : ℝ≥0∞)⁻¹ ≤ hiddenRate := by
  rw [← rate_eq]
  gcongr
  exact_mod_cast card_carry20_le carried z s'

/-- A secret of `2^160` values that a cell carries in full costs `2^-160`. -/
theorem frac_word_le {W : Type} [Fintype W] [DecidableEq W] (hW : Fintype.card W = 2 ^ 160)
    (w : W) : (({w} : Finset W).card : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ ≤ hiddenRate := by
  rw [Finset.card_singleton, hW, hiddenRate, Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat]

/-! ## The averaged masses of the graded hybrid -/

section avg

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Sv : Type} [Fintype Sv] [DecidableEq Sv] {Dv : Sv → Type} [∀ s, Fintype (Dv s)]
  [∀ s, DecidableEq (Dv s)] [∀ s, Nonempty (Dv s)]
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg}
  {Θ Pub : Type*} [Fintype Θ] [Fintype Pub]

/-- A trace-weighted count summed over a finite type. -/
theorem sum_mul_trace_le {V : Type*} [Fintype V] (κ t : ℝ≥0∞) (ht : t ≤ 1) (N : ℕ) :
    κ * (N * ∑ _v : V, t) ≤ N * κ * Fintype.card V := by
  calc κ * (N * ∑ _v : V, t)
      ≤ κ * (N * ∑ _v : V, (1 : ℝ≥0∞)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun _ _ ↦ ht) zero_le) zero_le
    _ = N * κ * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← mul_assoc, mul_comm κ]

/-- **The averaged hidden mass at the ports `Q`**: the table `θ` split into public data and
hidden values by `e`, the lazy-sampling property and the invariant per public datum, sources of
weight `κ` per call, at most `N` calls of `Q` on every path: `uavg ≤ N κ`. -/
theorem uavg_portMass_le (e : Θ ≃ Pub × ((s : Sv) → Dv s))
    (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q] (m₀ : Finset S × M')
    (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A) (ρ : SubState A)
    (hview : ∀ p j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab
      (fun v ↦ x (e.symm (p, v))) (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      j)
    (Inv : Pub → ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ p v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀) Q (Inv p v))
      (x (e.symm (p, v))) (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (Hh : Θ → Set Z) (κ : ℝ≥0∞)
    (src : ∀ p, Sources X Z S M' Sv Dv lab (Inv p) (fun v ↦ Hh (e.symm (p, v))) (fun _ ↦ ∅)
      (fun _ ↦ ∅) κ) {N : ℕ}
    (hN : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦ if Q i then 1 else 0) N) :
    uavg (fun θ ↦ (runtimeR m₀).totalWeight I (portMass Q (Hh θ) ∅ ∅) (x θ)
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤ N * κ := by
  unfold uavg
  refine avg_le_of_sum_le e _ _ fun p ↦ ?_
  refine (sum_totalWeight_portMass_runtimeR_le_inv I Q m₀ lab (fun v ↦ x (e.symm (p, v)))
    (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
    (fun _ ↦ (ρ.prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef) (hview p) (Inv p)
    (hinv p) (fun v ↦ Hh (e.symm (p, v))) (fun _ ↦ ∅) (fun _ ↦ ∅) κ (src p)
    (fun v ↦ hN _)).trans ?_
  exact sum_mul_trace_le κ _
    (ENNReal.ofReal_le_one.mpr (ρ.prod (runtimeR (X := X) (Z := Z) m₀).init).trace_re_le_one) N

/-- **The averaged hidden mass at the sponge ports** (`hμ` of
`uavg_win_runtime1R_le_graded_total`): at most `q κ` for at most `q` sponge calls. -/
theorem uavg_spongeMass_le (e : Θ ≃ Pub × ((s : Sv) → Dv s)) (m₀ : Finset S × M')
    (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A) (ρ : SubState A)
    (hview : ∀ p j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab
      (fun v ↦ x (e.symm (p, v))) (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      j)
    (Inv : Pub → ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ p v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀)
      (fun i ↦ extCls X Z (Finset S × M') (recSpec S M') i = false) (Inv p v))
      (x (e.symm (p, v))) (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (Hh : Θ → Set Z) (κ : ℝ≥0∞)
    (src : ∀ p, Sources X Z S M' Sv Dv lab (Inv p) (fun v ↦ Hh (e.symm (p, v))) (fun _ ↦ ∅)
      (fun _ ↦ ∅) κ) {q : ℕ}
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q) :
    uavg (fun θ ↦ (runtimeR m₀).totalWeight I (spongeMass (Hh θ) ∅ ∅) (x θ)
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤ q * κ := by
  have hc : (fun i ↦ if (extCls X Z (Finset S × M') (recSpec S M') i = false) then 1 else 0) =
      fun i ↦ if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1 := by
    funext i
    cases extCls X Z (Finset S × M') (recSpec S M') i <;> simp
  exact uavg_portMass_le I e _ m₀ lab x ρ hview Inv hinv Hh κ src fun θ ↦ by rw [hc]; exact hq θ

/-- **The averaged hidden mass at the classical ports** (`hν` of
`uavg_win_runtime1R_le_graded_total`): at most `c κ` for at most `c` classical calls. -/
theorem uavg_readMass_le (e : Θ ≃ Pub × ((s : Sv) → Dv s)) (m₀ : Finset S × M')
    (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A) (ρ : SubState A)
    (hview : ∀ p j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab
      (fun v ↦ x (e.symm (p, v))) (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      j)
    (Inv : Pub → ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ p v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀)
      (fun i ↦ extCls X Z (Finset S × M') (recSpec S M') i = true) (Inv p v))
      (x (e.symm (p, v))) (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (Hh : Θ → Set Z) (κ : ℝ≥0∞)
    (src : ∀ p, Sources X Z S M' Sv Dv lab (Inv p) (fun v ↦ Hh (e.symm (p, v))) (fun _ ↦ ∅)
      (fun _ ↦ ∅) κ) {c : ℕ}
    (hc : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 1 else 0) c) :
    uavg (fun θ ↦ (runtimeR m₀).totalWeight I (readMass (Hh θ) ∅ ∅) (x θ)
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤ c * κ := by
  have he : (fun i ↦ if (extCls X Z (Finset S × M') (recSpec S M') i = true) then 1 else 0) =
      fun i ↦ if extCls X Z (Finset S × M') (recSpec S M') i then 1 else 0 := by
    funext i
    cases extCls X Z (Finset S × M') (recSpec S M') i <;> simp
  exact uavg_portMass_le I e _ m₀ lab x ρ hview Inv hinv Hh κ src fun θ ↦ by rw [he]; exact hc θ

/-- The read ports of runtime 2 with record ports. -/
def readPort : (recHwSpec X Z S M').Port → Bool
  | .inl (.inl (.inr _)) => true
  | _ => false

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- The read mass is the hidden mass at the read ports. -/
theorem readMass_le_readPort (Hh : Set Z) (i : (recHwSpec X Z S M').Port)
    (σ : Matrix ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M')))
      ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ) :
    readMass Hh ∅ ∅ i σ ≤ portMass (fun i ↦ readPort i = true) Hh ∅ ∅ i σ := by
  rcases i with (((_ | _ | _) | (⟨z, u⟩ | ⟨y, u⟩ | ⟨y, u⟩)) | c) | T
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · simp [readMass, portMass, extWeight, sumWeight, hiddenMass]
  · simp [readMass, portMass, extWeight, sumWeight]

/-- **The averaged hidden mass at the read ports only**: at most `c κ` for at most `c` read calls
(programs and records cost nothing). -/
theorem uavg_readMass_le_reads (e : Θ ≃ Pub × ((s : Sv) → Dv s)) (m₀ : Finset S × M')
    (lab : HwReg X Z (Finset S × M') → Finset Sv)
    (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A) (ρ : SubState A)
    (hview : ∀ p j, ViewByOn (runtimeR m₀) I (fun i ↦ i.isLeft = true) lab
      (fun v ↦ x (e.symm (p, v))) (fun _ ↦ ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)
      j)
    (Inv : Pub → ((s : Sv) → Dv s) → HwReg X Z (Finset S × M') → Prop)
    (hinv : ∀ p v, (runtimeR m₀).ForallQueries I (invSupp (runtimeR m₀)
      (fun i ↦ readPort (S := S) (M' := M') (X := X) (Z := Z) i = true) (Inv p v))
      (x (e.symm (p, v))) (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))
    (Hh : Θ → Set Z) (κ : ℝ≥0∞)
    (src : ∀ p, Sources X Z S M' Sv Dv lab (Inv p) (fun v ↦ Hh (e.symm (p, v))) (fun _ ↦ ∅)
      (fun _ ↦ ∅) κ) {c : ℕ}
    (hc : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if readPort (S := S) (M' := M') (X := X) (Z := Z) i = true then 1 else 0) c) :
    uavg (fun θ ↦ (runtimeR m₀).totalWeight I (readMass (Hh θ) ∅ ∅) (x θ)
      (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ≤ c * κ :=
  (uavg_mono fun θ ↦ totalWeight_le_totalWeight (runtimeR m₀) I
    (fun i σ _ ↦ readMass_le_readPort (Hh θ) i σ) (x θ)
    (ρ.prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef).trans
    (uavg_portMass_le I e _ m₀ lab x ρ hview Inv hinv Hh κ src hc)

end avg

end leanSphincs.QuantumGame.Qrom.Mass

end
