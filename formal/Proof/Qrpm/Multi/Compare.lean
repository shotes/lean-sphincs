module

public import Proof.Quantum.Games.Hybrid
public import Proof.Quantum.Multi.Compare

@[expose] public section

/-!
# Comparing two tagged games with differing classical replies

Two runtimes of the tagged game share the register `U`, started at `|()⟩`: the first answers the
direct calls by the action `A` and the request `(u, m)` by `(h u).sign m`, the second by `B` and
`(g u).sign m`. The graded square-root hybrid with the trivial label `Unit`, the tagged signing
ports as classical ports and their difference sets the requests on which the user's replies
differ, gives (`compare_pointwise`)
`√(win B g a) ≤ √(event A h a g) + √(q · 4 · total changed) + √(total differing)`.
Averaged over a hidden variable (`compare_games`), the direct calls cost `2 q √δ` for the density
`δ` of a changed basis input, the requests cost `√(B η)` for the total signing budget `B` and the
density `η` of a changed reply at a fixed user and message, the verifier costs `√ν` at the
*reference* law, and a setup disagreement of any user is paid once by `√κ`. Neither the request
nor the user index is assumed independent of the reference execution, and the laws may be
subnormalized.
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Xmss.Hybrid
open QuantumGame.Compare (avg_three root_add root_mono direct_cost sum_kraus_direct
  diagMass_setOf_const)

variable {J : Type} {T : J → QReg} {n : ℕ}

/-- The signing requests are the classical ports. -/
def cls : TaggedPort n J → Bool
  | .direct _ => false
  | .sign .. => true

abbrev Weight (n : ℕ) (T : J → QReg) := ∀ i : TaggedPort n J,
  Matrix ((taggedSpec n T).In i × U) ((taggedSpec n T).In i × U) ℂ → ℝ≥0∞

noncomputable def changed (A B : Action T) : Weight n T
  | .direct b => diagMass {p | A b p.1 ≠ B b p.1}
  | .sign .. => fun _ ↦ 0

noncomputable def differing (h g : Honest n) : Weight n T
  | .direct _ => fun _ ↦ 0
  | .sign u m => fun σ ↦ flag ((h u).sign m ≠ (g u).sign m) * ENNReal.ofReal σ.trace.re

/-- The public keys of every user. -/
def pks (h : Honest n) : Fin n → PK := fun u ↦ (h u).pk

noncomputable def tagged (A : Action T) (h : Honest n) : QuantumRuntime (taggedSpec n T) :=
  runtimeOf (unitaryOracle A) fun u ↦ (h u).sign

noncomputable def total (A : Action T) (h : Honest n) (a : TaggedAdversary n T)
    (w : Weight n T) : ℝ≥0∞ :=
  (tagged A h).totalWeight .instruments w (logged (a (pks h)))
    ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix)

noncomputable def event (A : Action T) (h : Honest n) (a : TaggedAdversary n T)
    (g : Honest n) : ℝ≥0∞ :=
  lawOf (unitaryOracle A) h a {o | wins g o}

/-! ## The pointwise comparison -/

theorem charge_direct_eq :
    (charge direct : (A : QReg) → QuantumComp.Cmd .instruments (taggedSpec n T) A → ℕ) =
      _root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1 := by
  funext A c
  cases c with
  | prim o => rfl
  | query i E e => cases i <;> rfl

/-- The relabelling by `A b` at a direct call, the identity at the reply `sg u m` of a request
and `0` at every other reply. -/
noncomputable def kraus (A : Action T) (sg : Fin n → Req → Resp) :
    ∀ i : TaggedPort n J, (taggedSpec n T).Result i →
      Matrix ((taggedSpec n T).Out i × U) ((taggedSpec n T).In i × U) ℂ
  | .direct b, _ => basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ)
  | .sign u m, r => by
    classical
    exact if r = sg u m then 1 else 0

theorem branch_eq_conj (A : Action T) (sg : Fin n → Req → Resp) (i : TaggedPort n J)
    (r : (taggedSpec n T).Result i) :
    ((runtimeOf (unitaryOracle A) sg).step i).branch r = MatrixMap.conj (kraus A sg i r) := by
  classical
  cases i with
  | direct b =>
    change ((SubInstrument.relabel (A b)).frame Unit).branch r = _
    rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
    rfl
  | sign u m =>
    change ((SubInstrument.pure (sg u m) : SubInstrument Unit Unit Resp).frame U).branch r = _
    rw [DSubInstrument.branch_frame_apply]
    by_cases hr : r = sg u m
    · subst hr
      rw [SubInstrument.branch_pure_self, MatrixMap.amplify_id]
      simp only [kraus, ↓reduceIte, MatrixMap.conj_one]
    · rw [SubInstrument.branch_pure_of_ne hr, MatrixMap.amplify_zero]
      simp only [kraus, hr, ↓reduceIte, MatrixMap.conj_zero]

/-- The requests on which the replies of the same user differ. -/
def diffSet (h g : Honest n) : TaggedPort n J → Set Unit
  | .direct _ => ∅
  | .sign u m => {_x | (h u).sign m ≠ (g u).sign m}

theorem krausWeight_direct_le (A B : Action T) (sg sg' : Fin n → Req → Resp) (b : J)
    {σ : Matrix ((taggedSpec n T).In (TaggedPort.direct b) × U)
      ((taggedSpec n T).In (TaggedPort.direct b) × U) ℂ}
    (hσ : σ.PosSemidef) :
    QuantumRuntime.krausWeight (spec := taggedSpec n T) (D := U)
      (fun i r ↦ kraus A sg i r - kraus B sg' i r) (TaggedPort.direct b) σ ≤
        4 * changed A B (TaggedPort.direct b) σ :=
  tsum_ofReal_trace_conj_sub_le (ι := Unit) (fun _ ↦ basisMatrix (A b) ⊗ₖ (1 : Matrix U U ℂ))
    (fun _ ↦ basisMatrix (B b) ⊗ₖ (1 : Matrix U U ℂ)) (sum_kraus_direct A b)
    (sum_kraus_direct B b) {p | A b p.1 ≠ B b p.1}
    (fun _ ↦ sub_eq_sub_mul_setProj _ _ _ fun p j hj ↦ by
      obtain ⟨x, d⟩ := j
      have hx : A b x = B b x := by
        by_contra hne
        exact hj hne
      simp only [kroneckerMap_apply, basisMatrix_apply, hx]) hσ

/-- **The pointwise comparison.** -/
theorem compare_pointwise (A B : Action T) (h g : Honest n) {a : TaggedAdversary n T} {q : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q) (hpk : ∀ u, (h u).pk = (g u).pk) :
    winOf (unitaryOracle B) g a ^ (2⁻¹ : ℝ) ≤ event A h a g ^ (2⁻¹ : ℝ) +
      ((q : ℝ≥0∞) * (4 * total A h a (changed A B))) ^ (2⁻¹ : ℝ) +
      total A h a (differing h g) ^ (2⁻¹ : ℝ) := by
  classical
  let : MeasurableSpace (Output n) := ⊤
  let sh : Fin n → Req → Resp := fun u ↦ (h u).sign
  let sg : Fin n → Req → Resp := fun u ↦ (g u).sign
  have hx : IFreeM.IsChargeBound (logged (a (pks h)))
      (_root_.Quantum.Sponge.portCharge fun i ↦ if cls i then 0 else 1) q := by
    rw [← charge_direct_eq]
    exact charge_logSigns _ [] (ha (pks h))
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix).PosSemidef :=
    ((SubState.basis (A := U) ()).prod (tagged A h).init).posSemidef
  have key0 := rpow_inv_two_outcomeLawWith_le_graded (L := LocalSig.instruments) .instruments
    (SubState.basis (A := U) ()) (branch_eq_conj A sh) (branch_eq_conj B sg)
    (cls := cls) (κ := fun _ ↦ ()) (F := fun _ _ _ ↦ ()) (S := diffSet h g)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun i hi r o d' j d hd ↦ by
      cases i with
      | direct b => simp [cls] at hi
      | sign u m =>
        have hm : (h u).sign m = (g u).sign m := by
          by_contra hne
          exact hd hne
        simp only [kraus, sh, sg, hm])
    () (fun _ _ _ ↦ ⟨rfl, rfl⟩) (logged (a (pks h))) (SubState.basis ())
    (QuantumComp₂.leafEquiv U (Output n)).symm (s := {o | wins g o})
    MeasurableSpace.measurableSet_top
  have key : (tagged B g).evalDistMap .instruments (logged (a (pks h))) (SubState.basis ())
        (QuantumComp₂.leafEquiv U (Output n)).symm {o | wins g o} ^ (2⁻¹ : ℝ) ≤
      (tagged A h).evalDistMap .instruments (logged (a (pks h))) (SubState.basis ())
          (QuantumComp₂.leafEquiv U (Output n)).symm {o | wins g o} ^ (2⁻¹ : ℝ) +
        ∑' k, kindWeight (tagged A h) .instruments cls
          (QuantumRuntime.krausWeight fun i r ↦ kraus A sh i r - kraus B sg i r)
          (logged (a (pks h)))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix) k ^ (2⁻¹ : ℝ) +
        (tagged A h).totalWeight .instruments (clsMass cls (fun _ ↦ ()) (diffSet h g))
          (logged (a (pks h)))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix) ^ (2⁻¹ : ℝ) :=
    key0
  have hwin : winOf (unitaryOracle B) g a = (tagged B g).evalDistMap .instruments
      (logged (a (pks h))) (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output n)).symm
      {o | wins g o} := by
    have e : pks h = pks g := funext hpk
    change (tagged B g).evalDist₂ .instruments (logged (a (pks g))) (SubState.basis ())
      {o | wins g o} = _
    rw [← e, QuantumRuntime.evalDist₂_eq_evalDistMap]
  have hev : event A h a g = (tagged A h).evalDistMap .instruments (logged (a (pks h)))
      (SubState.basis ()) (QuantumComp₂.leafEquiv U (Output n)).symm {o | wins g o} := by
    change (tagged A h).evalDist₂ .instruments (logged (a (pks h))) (SubState.basis ())
      {o | wins g o} = _
    rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  rw [hwin, hev]
  refine key.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · -- The direct calls, summed under one square root.
    let wt : ∀ i, Matrix ((taggedSpec n T).In i × (tagged A h).D)
        ((taggedSpec n T).In i × (tagged A h).D) ℂ → ℝ≥0∞ :=
      fun i σ ↦ if cls i then ⊤ else changed A B i σ
    have hkw : ∀ i (σ : Matrix ((taggedSpec n T).In i × (tagged A h).D)
        ((taggedSpec n T).In i × (tagged A h).D) ℂ), σ.PosSemidef →
        QuantumRuntime.krausWeight (fun i r ↦ kraus A sh i r - kraus B sg i r) i σ ≤
          4 * wt i σ := by
      intro i σ hσ
      cases i with
      | direct b => exact krausWeight_direct_le A B sh sg b hσ
      | sign u m =>
        exact le_top.trans (le_of_eq (ENNReal.mul_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)).symm)
    have hw : (fun i σ ↦ if cls i then 0 else wt i σ :
        ∀ i, Matrix ((taggedSpec n T).In i × (tagged A h).D)
          ((taggedSpec n T).In i × (tagged A h).D) ℂ → ℝ≥0∞) = changed A B := by
      funext i σ
      cases i <;> rfl
    calc _ ≤ ∑' k, (4 * kindWeight (tagged A h) .instruments cls wt (logged (a (pks h)))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix) k) ^
            (2⁻¹ : ℝ) :=
          tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow
            ((kindWeight_mono _ _ _ hkw _ hρ k).trans_eq (kindWeight_const_mul _ _ _ 4 _ _ k))
            (by norm_num)
      _ ≤ _ := tsum_rpow_kindWeight_le (tagged A h) .instruments cls (logged (a (pks h))) hx _ 4
      _ = _ := congrArg (fun w ↦ ((q : ℝ≥0∞) * (4 * (tagged A h).totalWeight .instruments w
          (logged (a (pks h)))
          ((SubState.basis (A := U) ()).matrix ⊗ₖ (tagged A h).init.matrix))) ^ (2⁻¹ : ℝ)) hw
  · -- The requests on which the replies differ.
    refine ENNReal.rpow_le_rpow (totalWeight_le_totalWeight (tagged A h) .instruments
      (fun i σ hσ ↦ ?_) (logged (a (pks h))) hρ) (by norm_num)
    cases i with
    | direct b =>
      change (0 : ℝ≥0∞) ≤ 0
      exact le_rfl
    | sign u m =>
      change diagMass {_x | (h u).sign m ≠ (g u).sign m} σ ≤
        flag ((h u).sign m ≠ (g u).sign m) * ENNReal.ofReal σ.trace.re
      exact (diagMass_setOf_const _ hσ).le

/-! ## Averaged total weights -/

private theorem charge_eq (cl : TaggedPort n J → Bool) :
    charge (T := T) (fun i ↦ if cl i then 0 else 1) =
      Sponge.portCharge (L := .instruments) (spec := taggedSpec n T)
        fun i ↦ if cl i then 0 else 1 := by
  funext A c
  cases c <;> rfl

private theorem totalWeight_le (Rt : QuantumRuntime (taggedSpec n T)) {α : Type}
    (x : QComp (taggedSpec n T) U U α) (cl : TaggedPort n J → Bool) {k : ℕ}
    (hk : IFreeM.IsChargeBound x (charge fun i ↦ if cl i then 0 else 1) k)
    (w : ∀ i, Matrix ((taggedSpec n T).In i × Rt.D) ((taggedSpec n T).In i × Rt.D) ℂ → ℝ≥0∞)
    (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) ≤
      c * k := by
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix).PosSemidef :=
    (SubState.basis _).posSemidef.kronecker Rt.init.posSemidef
  have htr : ENNReal.ofReal ((SubState.basis (A := U) ()).matrix ⊗ₖ
      Rt.init.matrix).trace.re ≤ 1 := by
    rw [Matrix.trace_kronecker, SubState.trace_basis, one_mul]
    exact ENNReal.ofReal_le_one.2 Rt.init.trace_re_le_one
  rw [charge_eq] at hk
  calc Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix)
      ≤ Rt.totalWeight .instruments
          (fun i σ ↦ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        totalWeight_le_totalWeight _ _ hw _ hρ
    _ = c * Rt.totalWeight .instruments
          (fun i σ ↦ if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        Sponge.totalWeight_const_mul_weight _ _ c _ _ _
    _ ≤ c * (k * 1) := by
        gcongr
        exact (totalWeight_trace_le_of_isChargeBound _ _ cl _ hk hρ).trans
          (mul_le_mul_right htr _)
    _ = c * k := by rw [mul_one]

private theorem total_le (A : Action T) (h : Honest n) (a : TaggedAdversary n T)
    (cl : TaggedPort n J → Bool) {k : ℕ}
    (hk : IFreeM.IsChargeBound (a (pks h)) (charge fun i ↦ if cl i then 0 else 1) k)
    (w : Weight n T) (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    total A h a w ≤ c * k :=
  totalWeight_le (tagged A h) (logged (a (pks h))) cl (charge_logSigns _ [] hk) w c hw

private theorem avg_total (A : Action T) (h : Honest n) (a : TaggedAdversary n T) {Θ : Type}
    [Fintype Θ] (w : Θ → Weight n T) :
    avg (fun t ↦ total A h a (w t)) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ) := by
  rw [avg]
  congr 1
  exact (totalWeight_fintype_sum (tagged A h) .instruments w (logged (a (pks h))) _).symm

private theorem sum_le_of_avg_le {Θ : Type} [Fintype Θ] [Nonempty Θ] {f : Θ → ℝ≥0∞}
    {δ : ℝ≥0∞} (hf : avg f ≤ δ) : ∑ t, f t ≤ Fintype.card Θ * δ := by
  calc ∑ t, f t = Fintype.card Θ * avg f := by
        rw [avg, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

private theorem avg_le_of_total_le (A : Action T) (h : Honest n) (a : TaggedAdversary n T)
    {Θ : Type} [Fintype Θ] [Nonempty Θ] (w : Θ → Weight n T) {k : ℕ} {δ : ℝ≥0∞}
    (hw : total A h a (fun i σ ↦ ∑ t, w t i σ) ≤ (Fintype.card Θ * δ) * k) :
    avg (fun t ↦ total A h a (w t)) ≤ (k : ℝ≥0∞) * δ := by
  rw [avg_total]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ)
      ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ * δ) * k) := by gcongr
    _ = k * δ := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
          mul_comm]

theorem avg_changed {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (B : Θ → Action T)
    (h : Honest n) {a : TaggedAdversary n T} {q : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q)
    {δ : ℝ≥0∞} (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ) :
    avg (fun t ↦ total A h a (changed A (B t))) ≤ (q : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a cls ?_ _ _ fun i σ hσ ↦ ?_)
  · have hc : (fun i : TaggedPort n J ↦ if cls i then 0 else 1) = direct :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact ha _
  · cases i with
    | sign u m => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | direct b =>
      refine sum_diagMass_le _ _ (fun p ↦ ?_) hσ
      refine le_of_eq_of_le (Finset.sum_congr rfl fun t _ ↦ ?_) (sum_le_of_avg_le (hb b p.1))
      by_cases hp : A b p.1 = B t b p.1
      · rw [flag_false (not_not.2 hp)]
        exact Set.indicator_of_notMem (not_not.2 hp) _
      · rw [flag_true hp]
        exact Set.indicator_of_mem hp _

/-- The requests are charged to the *total* signing budget `B` of the tagged game. -/
theorem avg_differing {Θ : Type} [Fintype Θ] [Nonempty Θ] (A : Action T) (h : Honest n)
    (g : Θ → Honest n) {a : TaggedAdversary n T} {B : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge signing) B)
    {δ : ℝ≥0∞} (hb : ∀ u m, avg (fun t ↦ flag ((h u).sign m ≠ (g t u).sign m)) ≤ δ) :
    avg (fun t ↦ total A h a (differing h (g t))) ≤ (B : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a (fun i ↦ !cls i) ?_ _ _ fun i σ _ ↦ ?_)
  · have hc : (fun i : TaggedPort n J ↦ if !cls i then 0 else 1) = signing :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact ha _
  · cases i with
    | direct b => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | sign u m =>
      change ∑ t, flag ((h u).sign m ≠ (g t u).sign m) * ENNReal.ofReal σ.trace.re ≤
        _ * ENNReal.ofReal σ.trace.re
      rw [← Finset.sum_mul]
      gcongr
      exact sum_le_of_avg_le (hb u m)

/-! ## Averaged comparison -/

private theorem lawOf_le (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) : lawOf O h a Set.univ ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  have i : IsSubprobabilityMeasure (lawOf O h a) := by unfold lawOf; infer_instance
  exact i.1

variable {Θ : Type} [Fintype Θ] [Nonempty Θ]

/-- The verifier is compared on the full, possibly subnormalized, *reference* output law, at the
user named by the forgery. -/
theorem avg_event (A : Action T) (h : Honest n) (g : Θ → Honest n) (a : TaggedAdversary n T)
    {δ : ℝ≥0∞}
    (hv : ∀ f : Forgery n, avg (fun t ↦ flag ((h f.1).verify f.2 ≠ (g t f.1).verify f.2)) ≤ δ) :
    avg (fun t ↦ event A h a (g t)) ≤ winOf (unitaryOracle A) h a + δ := by
  let : MeasurableSpace (Output n) := ⊤
  let μ : Measure (Output n) := lawOf (unitaryOracle A) h a
  let bad (t : Θ) := {o : Output n | (h o.1.1).verify o.1.2 ≠ (g t o.1.1).verify o.1.2}
  have hb : avg (fun t ↦ μ (bad t)) ≤ δ := by
    have hb' (t : Θ) : μ (bad t) =
        ∫⁻ o, flag ((h o.1.1).verify o.1.2 ≠ (g t o.1.1).verify o.1.2) ∂μ := by
      rw [← lintegral_indicator_one (show MeasurableSet (bad t) from trivial)]
      apply lintegral_congr
      intro o
      by_cases e : (h o.1.1).verify o.1.2 = (g t o.1.1).verify o.1.2 <;> simp [bad, e]
    simp only [hb', avg]
    have hm (f : Output n → ℝ≥0∞) : Measurable f := fun _ _ ↦ trivial
    rw [← lintegral_finsetSum _ (f := fun t (o : Output n) ↦
          flag ((h o.1.1).verify o.1.2 ≠ (g t o.1.1).verify o.1.2)) (fun _ _ ↦ hm _),
      ← lintegral_const_mul _ (hm _)]
    refine le_trans (lintegral_mono (μ := μ) (g := fun _ ↦ δ) ?_) ?_
    · exact fun o ↦ hv o.1
    rw [lintegral_const]
    exact mul_le_of_le_one_right zero_le (lawOf_le (unitaryOracle A) h a)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← avg_const (T := Θ) (winOf (unitaryOracle A) h a), ← avg_add]
  refine avg_mono fun t ↦ le_trans (measure_mono ?_) (measure_union_le {o | wins h o} (bad t))
  intro o ho
  by_cases e : (h o.1.1).verify o.1.2 = (g t o.1.1).verify o.1.2
  · exact Or.inl ⟨e.trans ho.1, ho.2⟩
  · exact Or.inr e

theorem compare_fixed_pk (A : Action T) (B : Θ → Action T) (h : Honest n) (g : Θ → Honest n)
    {a : TaggedAdversary n T} {q s : ℕ}
    (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q)
    (hsg : ∀ pk, IFreeM.IsChargeBound (a pk) (charge signing) s) {δ η ν : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (hp : ∀ t u, (h u).pk = (g t u).pk)
    (hs : ∀ u m, avg (fun t ↦ flag ((h u).sign m ≠ (g t u).sign m)) ≤ η)
    (hv : ∀ f : Forgery n, avg (fun t ↦ flag ((h f.1).verify f.2 ≠ (g t f.1).verify f.2)) ≤ ν) :
    avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle A) h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) := by
  refine (avg_three _ _ _ _ (fun t ↦ compare_pointwise A (B t) h (g t) hq (hp t))).trans ?_
  rw [avg_mul, avg_mul, ← direct_cost]
  refine add_le_add (add_le_add (root_add (avg_event A h g a hv)) (root_mono ?_))
    (root_mono (avg_differing A h g hsg hs))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (avg_changed A B h hq hb) zero_le)
    zero_le

theorem winOf_le_of_agree (A : Action T) (h g : Honest n) (a : TaggedAdversary n T)
    {bad : Prop} (e : ¬bad → h = g) :
    winOf (unitaryOracle A) h a ≤ winOf (unitaryOracle A) g a + flag bad := by
  by_cases b : bad
  · rw [flag_true b]; exact (winOf_le_one _ h a).trans le_add_self
  · rw [flag_false b, add_zero, e b]

/-- **Tagged comparison with differing classical replies.** A setup disagreement of any user is
paid once, the requests at the total signing budget `s`, the verifier at the reference law. -/
theorem compare_games (A : Action T) (B : Θ → Action T) (h : Honest n) (g : Θ → Honest n)
    {a : TaggedAdversary n T} {q s : ℕ}
    (hq : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q)
    (hsg : ∀ pk, IFreeM.IsChargeBound (a pk) (charge signing) s) {δ η ν κ : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (bad : Θ → Prop) (hk : avg (fun t ↦ flag (bad t)) ≤ κ)
    (hp : ∀ t, ¬bad t → ∀ u, (h u).pk = (g t u).pk)
    (hs : ∀ u m, avg (fun t ↦ flag (¬bad t ∧ (h u).sign m ≠ (g t u).sign m)) ≤ η)
    (hv : ∀ f : Forgery n,
      avg (fun t ↦ flag (¬bad t ∧ (h f.1).verify f.2 ≠ (g t f.1).verify f.2)) ≤ ν) :
    avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle A) h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) + κ ^ (2⁻¹ : ℝ) := by
  classical
  let G (t : Θ) := if bad t then h else g t
  have he : avg (fun t ↦ winOf (unitaryOracle (B t)) (g t) a) ≤
      avg (fun t ↦ winOf (unitaryOracle (B t)) (G t) a) + κ := by
    refine le_trans ?_ (add_le_add le_rfl hk)
    rw [← avg_add]
    exact avg_mono fun t ↦ winOf_le_of_agree _ _ _ _ fun ht ↦ by simp [G, ht]
  refine (root_add he).trans (add_le_add (compare_fixed_pk A B h G hq hsg hb ?_ ?_ ?_) le_rfl)
  · intro t
    by_cases e : bad t
    · simp [G, e]
    · simpa only [G, ite_eq_right e] using hp t e
  · intro u m
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hs u m)
    by_cases e : bad t <;> simp [G, e]
  · intro f
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hv f)
    by_cases e : bad t <;> simp [G, e]

end leanSphincs.QuantumGame.Multi.Qrpm
