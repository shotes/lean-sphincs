module

public import Proof.Quantum.Games.Total

@[expose] public section

/-!
# Comparing two fixed games, pointwise

Two runtimes of the game share the register `U`, started at `|()⟩`: the first answers the direct
calls by the action `A` and the signing requests by `h.sign`, the second by `B` and `g.sign`. Both
run the logged adversary `a h.pk = a g.pk`. The graded square-root hybrid
(`Quantum.Xmss.Hybrid.rpow_inv_two_outcomeLawWith_le_graded`), with the trivial label `Unit`, the
signing ports as classical ports and their difference sets the requests on which `h.sign` and
`g.sign` differ, gives (`compare_pointwise`)
`√(win B g a) ≤ √(event A h a g) + √(q · 4 · total changed) + √(total differing)`:

* a direct call of the `n`-th kind has Kraus difference weight at most `4` times the diagonal mass
  of the inputs on which `A` and `B` differ (`krausWeight_direct_le`), and Cauchy-Schwarz over the
  at most `q` direct calls (`tsum_rpow_kindWeight_le`) sums them under one square root;
* a signing request on which the honest replies differ costs its whole trace.

No normalization of the adversary is assumed: its runs may abort, and the laws are
subprobability measures. The reply type `Resp` need not be finite.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Compare

open _root_.Quantum _root_.Quantum.Xmss.Hybrid

variable {I : Type} {R : I → QReg}

/-- The direct calls are the calls of the ports that are not classical. -/
theorem charge_direct_eq :
    (charge direct : (A : QReg) → QuantumComp.Cmd .instruments (spec R) A → ℕ) =
      _root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1 := by
  funext A c
  cases c with
  | prim o => rfl
  | query i E e => cases i <;> rfl

/-- The Kraus operators of the runtime of `A` and `sg`: the relabelling by `A i` at a direct call,
the identity at the reply `sg m` of a signing request and `0` at every other reply. -/
noncomputable def kraus (A : Action R) (sg : Req → Resp) :
    ∀ i : Port I, (spec R).Result i → Matrix ((spec R).Out i × U) ((spec R).In i × U) ℂ
  | .direct i, _ => basisMatrix (A i) ⊗ₖ (1 : Matrix U U ℂ)
  | .sign m, r => by
    classical
    exact if r = sg m then 1 else 0

theorem branch_eq_conj (A : Action R) (sg : Req → Resp) (i : Port I) (r : (spec R).Result i) :
    ((runtime A sg).step i).branch r = MatrixMap.conj (kraus A sg i r) := by
  classical
  cases i with
  | direct i =>
    change ((SubInstrument.relabel (A i)).frame Unit).branch r = _
    rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
    rfl
  | sign m =>
    change ((SubInstrument.pure (sg m) : SubInstrument Unit Unit Resp).frame U).branch r = _
    rw [DSubInstrument.branch_frame_apply]
    by_cases hr : r = sg m
    · subst hr
      rw [SubInstrument.branch_pure_self, MatrixMap.amplify_id]
      simp only [kraus, ↓reduceIte, MatrixMap.conj_one]
    · rw [SubInstrument.branch_pure_of_ne hr, MatrixMap.amplify_zero]
      simp only [kraus, hr, ↓reduceIte, MatrixMap.conj_zero]

/-- The signing requests on which the honest replies differ. -/
def diffSet (h g : Honest) : Port I → Set Unit
  | .direct _ => ∅
  | .sign m => {_x | h.sign m ≠ g.sign m}

/-- The relabelling of a direct port is unitary, framed by the private register. -/
theorem sum_kraus_direct (A : Action R) (i : I) :
    ∑ _r : Unit, (basisMatrix (A i) ⊗ₖ (1 : Matrix U U ℂ))ᴴ *
      (basisMatrix (A i) ⊗ₖ (1 : Matrix U U ℂ)) = 1 := by
  rw [Fintype.sum_unique, conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_basisMatrix_mul_self (A i).injective, conjTranspose_one, Matrix.mul_one,
    one_kronecker_one]

/-- **A direct call.** The Kraus difference weight of the two actions is at most `4` times the
diagonal mass of the inputs on which they differ. -/
theorem krausWeight_direct_le (A B : Action R) (sg sg' : Req → Resp) (i : I)
    {σ : Matrix ((spec R).In (Port.direct i) × U) ((spec R).In (Port.direct i) × U) ℂ}
    (hσ : σ.PosSemidef) :
    QuantumRuntime.krausWeight (spec := spec R) (D := U)
      (fun i r ↦ kraus A sg i r - kraus B sg' i r) (Port.direct i) σ ≤
        4 * changed A B (Port.direct i) σ :=
  tsum_ofReal_trace_conj_sub_le (ι := Unit) (fun _ ↦ basisMatrix (A i) ⊗ₖ (1 : Matrix U U ℂ))
    (fun _ ↦ basisMatrix (B i) ⊗ₖ (1 : Matrix U U ℂ)) (sum_kraus_direct A i)
    (sum_kraus_direct B i) {p | A i p.1 ≠ B i p.1}
    (fun _ ↦ sub_eq_sub_mul_setProj _ _ _ fun p j hj ↦ by
      obtain ⟨a, d⟩ := j
      have ha : A i a = B i a := by
        by_contra hne
        exact hj hne
      simp only [kroneckerMap_apply, basisMatrix_apply, ha]) hσ

/-- A diagonal mass of a constant set: the trace when the set is everything, `0` otherwise. -/
theorem diagMass_setOf_const {α : Type} [Fintype α] [DecidableEq α] (P : Prop)
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) :
    diagMass {_x : α | P} σ = flag P * ENNReal.ofReal σ.trace.re := by
  by_cases hP : P
  · have h1 : setProj {_x : α | P} = 1 := by
      ext a b
      rw [setProj, diagonal_apply, Set.indicator_of_mem (show a ∈ {_x : α | P} from hP),
        Matrix.one_apply]
      rfl
    rw [flag_true hP, one_mul, ← ofReal_trace_setProj_mul _ hσ, h1, Matrix.one_mul]
  · rw [flag_false hP, zero_mul]
    exact Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (show a ∉ {_x : α | P} from hP) _

/-- **The pointwise comparison.** The square root of the winning mass of `B` against `g` is at most
the square root of the event `wins g` in the game of `A` against `h`, plus the square root of `q`
times `4` times the mass of the direct inputs on which `A` and `B` differ, plus the square root of
the mass of the signing requests on which `h` and `g` differ. -/
theorem compare_pointwise (A B : Action R) (h g : Honest) {a : Adversary R} {q s : ℕ}
    (ha : Bounded a q s) (hpk : h.pk = g.pk) :
    win B g a ^ (2⁻¹ : ℝ) ≤ event A h a g ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * (4 * total A h a (changed A B))) ^ (2⁻¹ : ℝ) +
      total A h a (differing R h g) ^ (2⁻¹ : ℝ) := by
  classical
  let : MeasurableSpace Output := ⊤
  have hx : IFreeM.IsChargeBound (logged (a h.pk))
      (_root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1) q := by
    rw [← charge_direct_eq]
    exact charge_logSigns _ [] (ha h.pk).1
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix).PosSemidef :=
    ((SubState.basis (A := U) ()).prod (runtime A h.sign).init).posSemidef
  have key0 := rpow_inv_two_outcomeLawWith_le_graded (L := LocalSig.instruments) .instruments
    (SubState.basis (A := U) ()) (branch_eq_conj A h.sign) (branch_eq_conj B g.sign)
    (cls := cls) (κ := fun _ ↦ ()) (F := fun _ _ _ ↦ ()) (S := diffSet h g)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun i hi r o d' j d hd ↦ by
      cases i with
      | direct i => simp [cls] at hi
      | sign m =>
        have hm : h.sign m = g.sign m := by
          by_contra hne
          exact hd hne
        simp only [kraus, hm])
    () (fun _ _ _ ↦ ⟨rfl, rfl⟩) (logged (a h.pk)) (SubState.basis ())
    (QuantumComp₂.leafEquiv U Output).symm (s := {o | wins g o}) MeasurableSpace.measurableSet_top
  have key : (runtime B g.sign).evalDistMap .instruments (logged (a h.pk)) (SubState.basis ())
        (QuantumComp₂.leafEquiv U Output).symm {o | wins g o} ^ (2⁻¹ : ℝ) ≤
      (runtime A h.sign).evalDistMap .instruments (logged (a h.pk)) (SubState.basis ())
          (QuantumComp₂.leafEquiv U Output).symm {o | wins g o} ^ (2⁻¹ : ℝ) +
        ∑' n, kindWeight (runtime A h.sign) .instruments cls
          (QuantumRuntime.krausWeight fun i r ↦ kraus A h.sign i r - kraus B g.sign i r)
          (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix) n ^ (2⁻¹ : ℝ) +
        (runtime A h.sign).totalWeight .instruments (clsMass cls (fun _ ↦ ()) (diffSet h g))
          (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix) ^ (2⁻¹ : ℝ) :=
    key0
  have hwin : win B g a = (runtime B g.sign).evalDistMap .instruments (logged (a h.pk))
      (SubState.basis ()) (QuantumComp₂.leafEquiv U Output).symm {o | wins g o} := by
    change (runtime B g.sign).evalDist₂ .instruments (logged (a g.pk)) (SubState.basis ())
      {o | wins g o} = _
    rw [← hpk, QuantumRuntime.evalDist₂_eq_evalDistMap]
  have hev : event A h a g = (runtime A h.sign).evalDistMap .instruments (logged (a h.pk))
      (SubState.basis ()) (QuantumComp₂.leafEquiv U Output).symm {o | wins g o} := by
    change (runtime A h.sign).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())
      {o | wins g o} = _
    rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  rw [hwin, hev]
  refine key.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · -- The direct calls, summed under one square root.
    let wt : ∀ i, Matrix ((spec R).In i × (runtime A h.sign).D)
        ((spec R).In i × (runtime A h.sign).D) ℂ → ℝ≥0∞ :=
      fun i σ ↦ if cls i then ⊤ else changed A B i σ
    have hkw : ∀ i (σ : Matrix ((spec R).In i × (runtime A h.sign).D)
        ((spec R).In i × (runtime A h.sign).D) ℂ), σ.PosSemidef →
        QuantumRuntime.krausWeight (fun i r ↦ kraus A h.sign i r - kraus B g.sign i r) i σ ≤
          4 * wt i σ := by
      intro i σ hσ
      cases i with
      | direct i => exact krausWeight_direct_le A B h.sign g.sign i hσ
      | sign m =>
        exact le_top.trans (le_of_eq (ENNReal.mul_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)).symm)
    have hw : (fun i σ ↦ if cls i then 0 else wt i σ :
        ∀ i, Matrix ((spec R).In i × (runtime A h.sign).D)
          ((spec R).In i × (runtime A h.sign).D) ℂ → ℝ≥0∞) = changed A B := by
      funext i σ
      cases i <;> rfl
    calc _ ≤ ∑' n, (4 * kindWeight (runtime A h.sign) .instruments cls wt (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix) n) ^
            (2⁻¹ : ℝ) :=
          tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow
            ((kindWeight_mono _ _ _ hkw _ hρ n).trans_eq (kindWeight_const_mul _ _ _ 4 _ _ n))
            (by norm_num)
      _ ≤ _ := tsum_rpow_kindWeight_le (runtime A h.sign) .instruments cls (logged (a h.pk)) hx _ 4
      _ = _ := congrArg (fun w ↦ ((q : ℝ≥0∞) * (4 * (runtime A h.sign).totalWeight .instruments w
          (logged (a h.pk))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix))) ^ (2⁻¹ : ℝ)) hw
  · -- The signing requests on which the replies differ.
    refine ENNReal.rpow_le_rpow (totalWeight_le_totalWeight (runtime A h.sign) .instruments
      (fun i σ hσ ↦ ?_) (logged (a h.pk)) hρ) (by norm_num)
    cases i with
    | direct i =>
      change (0 : ℝ≥0∞) ≤ 0
      exact le_rfl
    | sign m =>
      change diagMass {_x | h.sign m ≠ g.sign m} σ ≤
        flag (h.sign m ≠ g.sign m) * ENNReal.ofReal σ.trace.re
      exact (diagMass_setOf_const _ hσ).le

end leanSphincs.QuantumGame.Compare
