module

public import Proof.Quantum.Hybrid.GradedMasked
public import Proof.Quantum.Read.Lin

@[expose] public section

/-!
# The charge ledger of the stopped runtime: separated event classes

D's event analysis charges each class of event once, in its own slot. This file proves the joint
inequality behind that ledger, from per-step hypotheses only.

* **Quantum ports of several kinds** (`rpow_inv_two_eventWeight_le_kinds`): the mixed graded event
  bound (`Quantum.Sponge.rpow_inv_two_eventWeight_le_mixed`) with the quantum ports split into
  kinds `k : ι`, each with its own per-call fresh density `ε k` and its own budget `q k` (e.g. the
  adversary's superposition calls and the classical verifier's basis calls). A program within the
  budgets ends with `√w ≤ (∑ₖ qₖ √εₖ) √(tr ρ) + √(w ρ + ∑ d)` (`amp`): a kind is never charged at
  another kind's rate, whatever the interleaving.
* **The classical classes** (`eventWeight_le_ledger`): a classical cost below
  `(1 + s) (u/α · sel + u · tgt + jmp) + (1 + 1/s) rec + prg + lin` for every `s > 0` sums to
  `(√(u/α · Sel + u · Tgt + Jmp) + √Rec)² + Prg + Lin` (Read's `totalWeight_le_sq_add`). The
  qualifying selection weight `sel` pays `1/α` (`ainv`) on the target density `u`; the fixed-target
  weight `tgt` pays `u` alone; recorded flips (prior records, first meetings) share one square root;
  programs and the verifier's linear mass are additive. A weight below a per-call trace charge sums
  to the charge budget (`totalWeight_le_of_le_charge`).
* **Runtime 2** (`eventWeight_runtimeR_le_ledger`): the same classes on the existing graded event
  bound of the hardwired runtime with record ports (Assembly's `eventWeight_runtimeR_le`):
  `√(6 ε n)` per sponge call (the fresh fixed-target density and price inside `ε n` carry no
  `1/α`), the classical read and program costs split into the ledger.
* **Static fractions once** (`uavg_le_masked`, `uavg_le_ledger_masked`): averaged over a hidden
  table `θ`, an amplitude bound on a good set `G` (all per-step densities holding there) costs
  the bad fraction of `G` once, additively, not inside each density; the classical masses average
  inside their square roots (`uavg_sq_add_le`, Jensen and Minkowski in `L²`).
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Stopped.Costs

open Quantum QuantumRuntime Quantum.Sponge

/-! ## Several kinds of quantum ports -/

/-- `ℓ²` Minkowski with a common amplitude factor: from `√F r ≤ a √τ r + √t r` for every `r`,
`√(∑ F) ≤ a √(∑ τ) + √(∑ t)`. -/
theorem rpow_inv_two_tsum_le_mul_add {κ : Type*} {F t τ : κ → ℝ≥0∞} (a : ℝ≥0∞)
    (h : ∀ r, F r ^ (2⁻¹ : ℝ) ≤ a * τ r ^ (2⁻¹ : ℝ) + t r ^ (2⁻¹ : ℝ)) :
    (∑' r, F r) ^ (2⁻¹ : ℝ) ≤ a * (∑' r, τ r) ^ (2⁻¹ : ℝ) + (∑' r, t r) ^ (2⁻¹ : ℝ) := by
  have ha : ∀ y : ℝ≥0∞, a * y ^ (2⁻¹ : ℝ) = (a ^ (2 : ℝ) * y) ^ (2⁻¹ : ℝ) := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.rpow_rpow_inv (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [ha, ← ENNReal.tsum_mul_left]
  exact rpow_inv_two_tsum_le_of_le_add fun r ↦ (h r).trans_eq (by rw [ha])

section kinds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The amplitude of a quantum budget**: `∑ₖ qₖ √εₖ`. -/
noncomputable def amp (ε : ι → ℝ≥0∞) (q : ι → ℕ) : ℝ≥0∞ :=
  ∑ k, (q k : ℝ≥0∞) * ε k ^ (2⁻¹ : ℝ)

/-- Spending one call of kind `k₀` from a budget `q'` leaves `q`. -/
theorem amp_eq_add {ε : ι → ℝ≥0∞} {q q' : ι → ℕ} {k₀ : ι}
    (h : ∀ k, q' k = q k + if k = k₀ then 1 else 0) :
    amp ε q' = amp ε q + ε k₀ ^ (2⁻¹ : ℝ) := by
  simp only [amp, h, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {X : QReg → Type w} (Q : Matrix R.D R.D ℂ) (kind : spec.Port → Option ι)
  (g : R.D → ℕ)

/-- The charge of the calls of kind `k` (`none`: the classical calls). -/
def kindCharge (k : Option ι) : spec.Port → ℕ :=
  fun i ↦ if kind i = k then 1 else 0

/-- **The kinds bound, by induction on the program.** From a state of grade at most `t`, with at
most `q k` calls of each quantum kind `k` and `K` classical calls left, `t + ∑ q + K ≤ N`:
`√w ≤ amp ε q · √(tr ρ) + √(w ρ + ∑ d)`. -/
theorem rpow_inv_two_tsum_potential_run_le_kinds
    (hg : ∀ i r t (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ g m.2) (Set.Iic (t + 1))
          ((R.step i).branch r σ))
    (ε : ι → ℝ≥0∞) (d : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞) (N : ℕ)
    (hq : ∀ i k, kind i = some k → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic N) σ →
        (∑' r, potential Q ((R.step i).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) + (ε k * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (hc : ∀ i, kind i = none → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → ∑' r, potential Q ((R.step i).branch r σ) ≤ potential Q σ + d i σ)
    {A : QReg} (x : QuantumComp L spec X A) (q : ι → ℕ) (t K : ℕ)
    (hxq : ∀ k, IFreeM.IsChargeBound x (portCharge (kindCharge kind (some k))) (q k))
    (hxK : IFreeM.IsChargeBound x (portCharge (kindCharge kind none)) K)
    (htN : t + ∑ k, q k + K ≤ N) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ g m.2) (Set.Iic t) ρ) :
    (∑' p, potential Q ((R.run I x).branch p ρ)) ^ (2⁻¹ : ℝ) ≤
      amp ε q * ENNReal.ofReal ρ.trace.re ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I d x ρ) ^ (2⁻¹ : ℝ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing q t K with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, X u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
    exact le_add_left (ENNReal.rpow_le_rpow le_self_add (by norm_num))
  | primBind B o k ih =>
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) :=
      fun p ↦ by
        rw [run_primBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q ((((I o).frame R.D).isCPTNIFamily.comp_eval
          (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
          fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm]
    refine (rpow_inv_two_tsum_le_mul_add (amp ε q)
      (F := fun b ↦ ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)))
      (τ := fun b ↦ ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)
      (t := fun b ↦ potential Q (((I o).frame R.D).branch b ρ) +
        R.totalWeight I d (k b) (((I o).frame R.D).branch b ρ))
      fun b ↦ ih b q t K
        (fun j ↦ (isChargeBound_portCharge_primBind_iff _ o k _).1 (hxq j) b)
        ((isChargeBound_portCharge_primBind_iff _ o k _).1 hxK b) htN (hρb b)
        (hρg.amplify_snd _)).trans ?_
    gcongr
    · exact ((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    · rw [tsum_add, totalWeight_primBind]
      exact add_le_add (tsum_potential_frame_le Q (I o) hρ) le_rfl
  | queryBind B i E ℓ k ih =>
    have hρr := fun r ↦ (R.queryStep i E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.queryBind i E ℓ k)).branch p ρ) =
        ∑' r, potential Q ((R.run I (k r)).branch p ((R.queryStep i E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q (((R.queryStep i E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm]
    have hσ := posSemidef_callInput ℓ hρ
    have hσg : QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic t)
        (callInput ℓ R.D ρ) := hρg.callInput ℓ
    have hρrg := fun r ↦ QuerySupportedOn.queryStep_of_step R g hg i E ℓ r hρg
    have hpot : ∑' r, potential Q ((R.queryStep i E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step i).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q i E ℓ r ρ
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep i E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re := (R.queryStep i E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    have hxq' := fun j ↦ (isChargeBound_portCharge_queryBind_iff _ i E ℓ k _).1 (hxq j)
    have hxK' := (isChargeBound_portCharge_queryBind_iff _ i E ℓ k _).1 hxK
    rw [totalWeight_queryBind]
    cases hki : kind i with
    | none =>
      -- A classical call.
      have h0 : ∀ j, kindCharge kind (some j) i = 0 := fun j ↦ by simp [kindCharge, hki]
      have h1 : kindCharge kind none i = 1 := by simp [kindCharge, hki]
      have hK1 := hxK'.1
      rw [h1] at hK1
      have hk := fun r ↦ ih r q (t + 1) (K - 1)
        (fun j ↦ by simpa only [h0, Nat.sub_zero] using (hxq' j).2 r)
        (by simpa only [h1] using hxK'.2 r) (by omega) (hρr r) (hρrg r)
      refine (rpow_inv_two_tsum_le_mul_add (amp ε q)
        (F := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
          ((R.queryStep i E ℓ).branch r ρ)))
        (τ := fun r ↦ ENNReal.ofReal ((R.queryStep i E ℓ).branch r ρ).trace.re)
        (t := fun r ↦ potential Q ((R.queryStep i E ℓ).branch r ρ) +
          R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ)) hk).trans ?_
      have hc0 := hc i hki _ hσ
      rw [potential_callInput, ← hpot] at hc0
      gcongr
      rw [tsum_add, ← add_assoc]
      exact add_le_add hc0 le_rfl
    | some k₀ =>
      -- A quantum call of kind `k₀`.
      set q' : ι → ℕ := fun j ↦ q j - kindCharge kind (some j) i with hq'
      have hc0 : kindCharge kind none i = 0 := by simp [kindCharge, hki]
      have hqq : ∀ j, q j = q' j + if j = k₀ then 1 else 0 := fun j ↦ by
        have hj := (hxq' j).1
        by_cases h : j = k₀
        · subst h
          simp only [kindCharge, hki, ↓reduceIte] at hj
          simp only [hq', kindCharge, hki, ↓reduceIte]
          omega
        · simp [hq', kindCharge, hki, Ne.symm h, h]
      have hsum : ∑ j, q j = ∑ j, q' j + 1 := by
        rw [Finset.sum_congr rfl fun j _ ↦ hqq j, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have hk := fun r ↦ ih r q' (t + 1) K (fun j ↦ (hxq' j).2 r)
        (by simpa only [hc0, Nat.sub_zero] using hxK'.2 r) (by omega) (hρr r) (hρrg r)
      refine (rpow_inv_two_tsum_le_mul_add (amp ε q')
        (F := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
          ((R.queryStep i E ℓ).branch r ρ)))
        (τ := fun r ↦ ENNReal.ofReal ((R.queryStep i E ℓ).branch r ρ).trace.re)
        (t := fun r ↦ potential Q ((R.queryStep i E ℓ).branch r ρ) +
          R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ)) hk).trans ?_
      have hq0 := hq i k₀ hki _ hσ (hσg.mono (Set.Iic_subset_Iic.mpr (by omega)))
      rw [potential_callInput, trace_callInput, ← hpot] at hq0
      rw [tsum_add]
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow htr (by norm_num)) zero_le)
        (rpow_inv_two_add_le_of_le hq0)).trans ?_
      rw [amp_eq_add hqq, add_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        add_assoc]
      gcongr
      exact le_add_self

/-- **The graded event bound with several kinds of quantum ports.** Let every step raise the
grade `g` by at most one; let each quantum port of kind `k` raise the event amplitude by at most
`√(ε k · tr σ)` on inputs of grade at most `N`, and each classical port (`kind i = none`) the event
weight by at most `d i σ`. A program with at most `q k` calls of each kind and `K` classical calls,
`∑ q + K ≤ N`, run from a state of grade `0`, ends with
`√w ≤ (∑ₖ qₖ √εₖ) √(tr ρ) + √(w ρ + ∑ d)`. -/
theorem rpow_inv_two_eventWeight_le_kinds
    (hg : ∀ i r t (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ g m.2) (Set.Iic (t + 1))
          ((R.step i).branch r σ))
    (ε : ι → ℝ≥0∞) (d : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (q : ι → ℕ) (K N : ℕ) (hN : ∑ k, q k + K ≤ N)
    (hq : ∀ i k, kind i = some k → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic N) σ →
        (∑' r, potential Q ((R.step i).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) + (ε k * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (hc : ∀ i, kind i = none → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → ∑' r, potential Q ((R.step i).branch r σ) ≤ potential Q σ + d i σ)
    {A : QReg} (x : QuantumComp L spec X A)
    (hxq : ∀ k, IFreeM.IsChargeBound x (portCharge (kindCharge kind (some k))) (q k))
    (hxK : IFreeM.IsChargeBound x (portCharge (kindCharge kind none)) K)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ g m.2) (Set.Iic 0) ρ) :
    R.eventWeight I Q x ρ ^ (2⁻¹ : ℝ) ≤
      amp ε q * ENNReal.ofReal ρ.trace.re ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I d x ρ) ^ (2⁻¹ : ℝ) := by
  rw [eventWeight_eq_tsum_potential]
  exact rpow_inv_two_tsum_potential_run_le_kinds R I Q kind g hg ε d N hq hc x q 0 K hxq hxK
    (by omega) hρ hρg

end kinds

/-! ## The classical classes -/

section ledger

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {X : QReg → Type w} {A : QReg}

/-- **A weight below a per-call trace charge** sums along a run to at most the charge budget times
the trace. -/
theorem totalWeight_le_of_le_charge (w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (κ : spec.Port → ℕ) (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ κ i * ENNReal.ofReal σ.trace.re)
    (x : QuantumComp L spec X A) {n : ℕ} (hx : IFreeM.IsChargeBound x (portCharge κ) n)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤ n * ENNReal.ofReal ρ.trace.re :=
  (Quantum.Xmss.Hybrid.totalWeight_le_totalWeight R I hw x hρ).trans
    (totalWeight_chargeTrace_le R I κ x hx hρ)

/-- **The summed classical costs by class.** A cost `d` below
`(1 + s) (u/α · sel + u · tgt + jmp) + (1 + 1/s) rec + (prg + lin)` for every `s > 0` sums to
`(√(u/α · Sel + u · Tgt + Jmp) + √Rec)² + (Prg + Lin)`, each capital the summed weight. -/
theorem totalWeight_le_ledger (u ainv : ℝ≥0∞)
    (d sel tgt jmp rec prg lin : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (hd : ∀ i σ, σ.PosSemidef → ∀ s : ℝ, 0 < s →
      d i σ ≤ ENNReal.ofReal (1 + s) * (ainv * u * sel i σ + u * tgt i σ + jmp i σ) +
        ENNReal.ofReal (1 + s⁻¹) * rec i σ + (prg i σ + lin i σ))
    (x : QuantumComp L spec X A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I d x ρ ≤
      ((ainv * u * R.totalWeight I sel x ρ + u * R.totalWeight I tgt x ρ +
          R.totalWeight I jmp x ρ) ^ (2⁻¹ : ℝ) + R.totalWeight I rec x ρ ^ (2⁻¹ : ℝ)) ^ 2 +
        (R.totalWeight I prg x ρ + R.totalWeight I lin x ρ) := by
  refine (totalWeight_le_sq_add R I d (fun i σ ↦ ainv * u * sel i σ + u * tgt i σ + jmp i σ) rec
    (fun i σ ↦ prg i σ + lin i σ) hd x hρ).trans_eq ?_
  simp only [Quantum.Xmss.Hybrid.totalWeight_add_weight, totalWeight_const_mul_weight]

variable (Q : Matrix R.D R.D ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (kind : spec.Port → Option ι) (g : R.D → ℕ)

/-- **The joint event inequality of the ledger.** Quantum kinds at their own fresh densities
(`amp ε q`), classical costs split into the classes of `totalWeight_le_ledger`:
`w ≤ (amp ε q √(tr ρ) + √(w ρ + (√(u/α · Sel + u · Tgt + Jmp) + √Rec)² + Prg + Lin))²`. -/
theorem eventWeight_le_ledger
    (hg : ∀ i r t (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ g m.2) (Set.Iic (t + 1))
          ((R.step i).branch r σ))
    (ε : ι → ℝ≥0∞) (q : ι → ℕ) (K N : ℕ) (hN : ∑ k, q k + K ≤ N)
    (hq : ∀ i k, kind i = some k → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic N) σ →
        (∑' r, potential Q ((R.step i).branch r σ)) ^ (2⁻¹ : ℝ) ≤
          potential Q σ ^ (2⁻¹ : ℝ) + (ε k * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ))
    (u ainv : ℝ≥0∞)
    (d sel tgt jmp rec prg lin : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (hc : ∀ i, kind i = none → ∀ σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ,
      σ.PosSemidef → ∑' r, potential Q ((R.step i).branch r σ) ≤ potential Q σ + d i σ)
    (hd : ∀ i σ, σ.PosSemidef → ∀ s : ℝ, 0 < s →
      d i σ ≤ ENNReal.ofReal (1 + s) * (ainv * u * sel i σ + u * tgt i σ + jmp i σ) +
        ENNReal.ofReal (1 + s⁻¹) * rec i σ + (prg i σ + lin i σ))
    (x : QuantumComp L spec X A)
    (hxq : ∀ k, IFreeM.IsChargeBound x (portCharge (kindCharge kind (some k))) (q k))
    (hxK : IFreeM.IsChargeBound x (portCharge (kindCharge kind none)) K)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef)
    (hρg : QuerySupportedOn (fun m : A × R.D ↦ g m.2) (Set.Iic 0) ρ) :
    R.eventWeight I Q x ρ ≤
      (amp ε q * ENNReal.ofReal ρ.trace.re ^ (2⁻¹ : ℝ) +
        (potential Q ρ + (((ainv * u * R.totalWeight I sel x ρ + u * R.totalWeight I tgt x ρ +
            R.totalWeight I jmp x ρ) ^ (2⁻¹ : ℝ) + R.totalWeight I rec x ρ ^ (2⁻¹ : ℝ)) ^ 2 +
          (R.totalWeight I prg x ρ + R.totalWeight I lin x ρ))) ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h := rpow_inv_two_eventWeight_le_kinds R I Q kind g hg ε d q K N hN hq hc x hxq hxK hρ hρg
  have h' := ENNReal.rpow_le_rpow (h.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow
    (add_le_add le_rfl (totalWeight_le_ledger R I u ainv d sel tgt jmp rec prg lin hd x hρ))
    (by norm_num)))) (by norm_num : (0 : ℝ) ≤ 2)
  rwa [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h'

end ledger

/-! ## Runtime 2 -/

section runtime

open Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {L : LocalSig.{u, v}} {Wf : QReg → Type w} {A : QReg}

/-- **The ledger on runtime 2.** The existing graded event bound of the hardwired runtime with
record ports (`eventWeight_runtimeR_le`): `√(6 ε n)` per sponge call, `ε n` the fresh density of
the event slices (fixed target and price, no `1/α`); the classical read and program costs, below
the ledger classes of `totalWeight_le_ledger` at every port, give
`w ≤ (∑ₙ √(6 εₙ) + √((√(u/α · Sel + u · Tgt + Jmp) + √Rec)² + Prg + Lin))²`. -/
theorem eventWeight_runtimeR_le_ledger (B : Set (HwReg X Z (Finset S × M')))
    [DecidablePred (· ∈ B)] (hB : LabelFree X Z S M' B) (hup : ∀ W m, UpClosed (slice B W m))
    (m₀ : Finset S × M')
    (hempty : ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) ∉ B)
    {q K : ℕ} (ε : ℕ → ℝ≥0∞) (hεtop : ∀ n < q, ε n ≠ ⊤)
    (hε : ∀ n < q, ∀ W m, FreshBound (slice B W m) (n + K + 1) (ε n))
    (dR : HwRead X Z (Finset S × M') → Matrix (Unit × HwReg X Z (Finset S × M'))
      (Unit × HwReg X Z (Finset S × M')) ℂ → ℝ≥0∞)
    (dP : HwProg X Z → Matrix (Unit × HwReg X Z (Finset S × M'))
      (Unit × HwReg X Z (Finset S × M')) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector B)
      (MatrixMap.conj (hwReadKraus c r) σ) ≤ potential (hwProjector B) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, potential (hwProjector B)
      (MatrixMap.conj (hwProgKraus c r) σ) ≤ potential (hwProjector B) σ + dP c σ)
    (u ainv : ℝ≥0∞)
    (sel tgt jmp rec prg lin : ∀ i : (recHwSpec X Z S M').Port,
      Matrix ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M')))
        ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ → ℝ≥0∞)
    (hd : ∀ i σ, σ.PosSemidef → ∀ s : ℝ, 0 < s →
      extWeight (hwCost dR dP) i σ ≤
        ENNReal.ofReal (1 + s) * (ainv * u * sel i σ + u * tgt i σ + jmp i σ) +
          ENNReal.ofReal (1 + s⁻¹) * rec i σ + (prg i σ + lin i σ))
    (I : L.Interp) (x : QuantumComp L (recHwSpec X Z S M') Wf A)
    (hxq : IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) q)
    (hxK : IFreeM.IsChargeBound x
      (portCharge fun i ↦ if extCls X Z (Finset S × M') (recSpec S M') i then 1 else 0) K)
    (ρ : SubState A) :
    (runtimeR m₀).eventWeight I (hwProjector B) x
        (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) ≤
      (∑ n ∈ Finset.range q, (6 * ε n) ^ (2⁻¹ : ℝ) +
        (((ainv * u * (runtimeR m₀).totalWeight I sel x
                (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) +
              u * (runtimeR m₀).totalWeight I tgt x
                (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) +
              (runtimeR m₀).totalWeight I jmp x
                (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)) ^ (2⁻¹ : ℝ) +
            (runtimeR m₀).totalWeight I rec x
              (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 +
          ((runtimeR m₀).totalWeight I prg x
              (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) +
            (runtimeR m₀).totalWeight I lin x
              (ρ.matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix))) ^ (2⁻¹ : ℝ)) ^ 2 :=
  (eventWeight_runtimeR_le B hB hup m₀ hempty ε hεtop hε dR dP hdR hdP I x hxq hxK ρ).trans
    (pow_le_pow_left₀ zero_le (add_le_add le_rfl (ENNReal.rpow_le_rpow
      (totalWeight_le_ledger (runtimeR m₀) I u ainv _ sel tgt jmp rec prg lin hd x
        (ρ.prod (runtimeR (X := X) (Z := Z) m₀).init).posSemidef) (by norm_num))) 2)

end runtime

/-! ## Static fractions once -/

section average

open Quantum.Xmss.Hybrid

variable {Θ : Type*} [Fintype Θ]

theorem uavg_const_le (c : ℝ≥0∞) : uavg (fun _ : Θ ↦ c) ≤ c := by
  unfold uavg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp
  · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by simp), one_mul]

/-- **Averaging an amplitude bound.** If `P θ ≤ (a + √(m θ))²` for every `θ`, with `a` constant,
then `E P ≤ (a + √(E m))²` (Minkowski in `L²` of the uniform `θ`). -/
theorem uavg_le_sq_add (P m : Θ → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ θ, P θ ≤ (a + m θ ^ (2⁻¹ : ℝ)) ^ 2) :
    uavg P ≤ (a + uavg m ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h4 : ∀ c : ℝ≥0∞, 4 * (4⁻¹ * c) = c := fun c ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hz : ∀ c : ℝ≥0∞, ∑' n : ℕ, (4 * if n = 0 then 4⁻¹ * c else 0) ^ (2⁻¹ : ℝ) =
      c ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn, ENNReal.zero_rpow_of_pos]]
    simp only [↓reduceIte, h4]
  have hsq : ∀ c : ℝ≥0∞, (c ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) = c := ENNReal.rpow_rpow_inv two_ne_zero
  have hP := uavg_le_of_hybrid P m (fun _ n ↦ if n = 0 then 4⁻¹ * a ^ (2 : ℝ) else 0) fun θ ↦ by
    rw [hz, hsq, add_comm]
    calc P θ ^ (2⁻¹ : ℝ) ≤ ((a + m θ ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow ((h θ).trans_eq (ENNReal.rpow_two _).symm) (by norm_num)
      _ = _ := hsq _
  have hu : ∀ n : ℕ, uavg (fun _ : Θ ↦ if n = 0 then 4⁻¹ * a ^ (2 : ℝ) else 0) ≤
      if n = 0 then 4⁻¹ * a ^ (2 : ℝ) else 0 := fun n ↦ by
    by_cases hn : n = 0
    · simpa only [hn, ↓reduceIte] using uavg_const_le (Θ := Θ) (4⁻¹ * a ^ (2 : ℝ))
    · simp [hn, uavg]
  refine hP.trans ?_
  rw [add_comm a]
  gcongr
  calc ∑' j, (4 * uavg (fun _ : Θ ↦ if j = 0 then 4⁻¹ * a ^ (2 : ℝ) else 0)) ^ (2⁻¹ : ℝ)
      ≤ ∑' j : ℕ, (4 * if j = 0 then 4⁻¹ * a ^ (2 : ℝ) else 0) ^ (2⁻¹ : ℝ) := by
        gcongr with j
        exact hu j
    _ = a := by rw [hz, hsq]

/-- **Jensen for `(√f + √g)²`**: `E (√f + √g)² ≤ (√(E f) + √(E g))²`. -/
theorem uavg_sq_add_le (f g : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ (f θ ^ (2⁻¹ : ℝ) + g θ ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (uavg f ^ (2⁻¹ : ℝ) + uavg g ^ (2⁻¹ : ℝ)) ^ 2 := by
  have h4 : ∀ c : ℝ≥0∞, 4 * (4⁻¹ * c) = c := fun c ↦ by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hz : ∀ c : ℝ≥0∞, ∑' n : ℕ, (4 * if n = 0 then 4⁻¹ * c else 0) ^ (2⁻¹ : ℝ) =
      c ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn, ENNReal.zero_rpow_of_pos]]
    simp only [↓reduceIte, h4]
  have h := uavg_le_of_hybrid (fun θ ↦ (f θ ^ (2⁻¹ : ℝ) + g θ ^ (2⁻¹ : ℝ)) ^ 2) f
    (fun θ n ↦ if n = 0 then 4⁻¹ * g θ else 0) fun θ ↦ by
      rw [hz, ← ENNReal.rpow_two, ENNReal.rpow_rpow_inv (two_ne_zero : (2 : ℝ) ≠ 0)]
  refine h.trans_eq ?_
  congr 3
  rw [← hz (uavg g)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, uavg_const_mul]
  · simp [hn, uavg]

/-- **A good set paid once.** For subprobabilities `P θ` bounded on a good set `G` by
`(a + √(m θ))²`, `E P ≤ (a + √(E [m; G]))² + |¬G| / |Θ|`: the bad fraction of `G` once, additively,
the masses averaged over `G` only (`0` off `G`). -/
theorem uavg_le_masked (P m : Θ → ℝ≥0∞) (hP : ∀ θ, P θ ≤ 1) (G : Θ → Prop) [DecidablePred G]
    (a : ℝ≥0∞) (h : ∀ θ, G θ → P θ ≤ (a + m θ ^ (2⁻¹ : ℝ)) ^ 2) :
    uavg P ≤ (a + uavg (fun θ ↦ if G θ then m θ else 0) ^ (2⁻¹ : ℝ)) ^ 2 +
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun θ ↦ ¬G θ).card := by
  have hsplit : uavg P ≤ uavg (fun θ ↦ if G θ then P θ else 0) +
      uavg (fun θ ↦ if G θ then (0 : ℝ≥0∞) else 1) := by
    rw [← uavg_add]
    refine uavg_mono fun θ ↦ ?_
    by_cases hG : G θ
    · simp [hG]
    · simpa [hG] using hP θ
  refine hsplit.trans (add_le_add (uavg_le_sq_add _ _ a fun θ ↦ ?_) (uavg_ite_zero_one G).le)
  by_cases hG : G θ
  · simpa only [hG, ↓reduceIte] using h θ hG
  · simp only [hG, ↓reduceIte]
    exact zero_le

/-- **The ledger averaged, static fractions once.** On the good set `G`, let
`P θ ≤ (a + √(c θ + (√(x θ) + √(y θ))²))²` (`eventWeight_le_ledger` with `θ`-uniform fresh
densities: `a` the fresh amplitude, `x` the cross-term class, `y` the recorded class, `c` the
additive classes). Then `E P ≤ (a + √(E_G c + (√(E_G x) + √(E_G y))²))² + |¬G| / |Θ|`, each
`E_G` the average masked to `0` off `G`. -/
theorem uavg_le_ledger_masked (P c x y : Θ → ℝ≥0∞) (hP : ∀ θ, P θ ≤ 1) (G : Θ → Prop)
    [DecidablePred G] (a : ℝ≥0∞)
    (h : ∀ θ, G θ →
      P θ ≤ (a + (c θ + (x θ ^ (2⁻¹ : ℝ) + y θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2) :
    uavg P ≤
      (a + (uavg (fun θ ↦ if G θ then c θ else 0) +
        (uavg (fun θ ↦ if G θ then x θ else 0) ^ (2⁻¹ : ℝ) +
          uavg (fun θ ↦ if G θ then y θ else 0) ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 +
        (Fintype.card Θ : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun θ ↦ ¬G θ).card := by
  refine (uavg_le_masked P _ hP G a h).trans (add_le_add (pow_le_pow_left₀ zero_le
    (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))) 2) le_rfl)
  have e : (fun θ ↦ if G θ then c θ + (x θ ^ (2⁻¹ : ℝ) + y θ ^ (2⁻¹ : ℝ)) ^ 2 else 0) =
      fun θ ↦ (if G θ then c θ else 0) + ((if G θ then x θ else 0) ^ (2⁻¹ : ℝ) +
        (if G θ then y θ else 0) ^ (2⁻¹ : ℝ)) ^ 2 := by
    funext θ
    by_cases hG : G θ
    · simp [hG]
    · simp [hG, ENNReal.zero_rpow_of_pos]
  rw [e, uavg_add]
  exact add_le_add le_rfl (uavg_sq_add_le _ _)

end average

end leanSphincs.QuantumGame.Stopped.Costs

end
