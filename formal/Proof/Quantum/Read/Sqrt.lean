module

public import Proof.Quantum.Read.Refined
public import Proof.Quantum.Read.Weights
public import VCVio.Quantum.Comp.HybridMeasure

@[expose] public section

/-!
# Sequential square-root event bounds for calls priced like sponge calls

ReadCost's square-root form (`potential_readKeep_le_sqrt`) prices a read that keeps the memory,
for an event up-closed in the read cell and a state with no decompressed `⊥` there, like a sponge
call: `∑ w' ≤ (√w + √keepE)² + keepE + recW`. This file sums such per-call estimates along runs.

* **Programs whose calls are all graded** (`rpow_inv_two_tsum_potential_run_le_sqrtCalls`,
  `rpow_inv_two_eventWeight_le_sqrtCalls`): if every call presented an operator satisfying `P`
  (`ForallQueries`) has `∑ w' ≤ (√w + √(η tr σ))² + d σ`, a program of at most `n` calls ends with
  `√w ≤ n √(η tr ρ) + √(w ρ + ∑ d)`.
* **Invariants at the calls** (`forallQueries_inter`, `forallQueries_grade_of_charge`,
  `forallQueries_noBot_of_steps`, `forallQueries_noBot_spongeHardwiredRuntime_extend`): database
  grades grow by at most the charge; no decompressed `⊥` at any call of the hardwired runtime or of
  an extension by ports keeping `NoBot` (Read/NoBot's steps carried back by
  `ForallQueries.of_simulation`).
* **The read costs from the fresh bound** (`keepE_le_of_freshBound`, `recW_le`,
  `upCell_of_upClosed`): on states of database grade at most `N`, `keepE ≤ ε tr σ` for the fresh
  bound `ε` of the event below `N + 1` entries, and `recW ≤ (2/|X| + 2/|Z|) tr σ`. Hence a read
  that keeps the memory costs `(√w + √(ε tr σ))² + (ε + 2/|X| + 2/|Z|) tr σ`
  (`tsum_potential_readKeep_le`).
* **A program of reads that keep the memory** (`rpow_inv_two_eventWeight_keepReads_le`): on an
  extension of the hardwired runtime, from an operator of grade at most `t` with no decompressed
  `⊥`, `n` such reads end with `√w ≤ n √(ε tr ρ) + √(w ρ + n (ε + 2/|X| + 2/|Z|) tr ρ)`.
-/

open Matrix IPFunctor
open scoped ENNReal Kronecker ComplexOrder

universe u v w u₁ v₁

namespace Quantum.Sponge

open Quantum QuantumRuntime

/-! ## Square-root steps -/

theorem sq_rpow_inv_two (x : ℝ≥0∞) : (x ^ 2) ^ (2⁻¹ : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- If `a ≤ (√b + √c)² + δ`, then `√(a + C) ≤ √c + √(b + (δ + C))`. -/
theorem rpow_inv_two_add_le_of_le_sq {a b c δ C : ℝ≥0∞}
    (h : a ≤ (b ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) ^ 2 + δ) :
    (a + C) ^ (2⁻¹ : ℝ) ≤ c ^ (2⁻¹ : ℝ) + (b + (δ + C)) ^ (2⁻¹ : ℝ) := by
  have h' := rpow_inv_two_add_le_of_le (a := (b ^ (2⁻¹ : ℝ) + c ^ (2⁻¹ : ℝ)) ^ 2) (b := b)
    (c := c) (C := δ + C) (sq_rpow_inv_two _).le
  refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) h'
  rw [← add_assoc]
  exact add_le_add h le_rfl

/-! ## Programs whose calls all cost like sponge calls -/

section sqrtRun

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} (Q : Matrix R.D R.D ℂ)
  (P : ∀ (i : spec.Port) (E : QReg),
    Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop)
  (η : ℝ≥0∞) (d : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)

/-- **Every call costs like a sponge call, by induction on the program.** If every call presented
an operator `τ` satisfying `P` raises the event weight of its input `σ` (`τ` with the rest traced
out) to at most `(√w + √(η tr σ))² + d σ`, a program of at most `n` calls whose calls all satisfy
`P` ends with `√w ≤ ∑' j, √(e j · tr ρ) + √(w ρ + ∑ d)`, for every `e` dominating `η` below `n`. -/
theorem rpow_inv_two_tsum_potential_run_le_sqrtCalls
    (hη : ∀ i (E : QReg) (τ : Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ),
      P i E τ →
      τ.PosSemidef →
        ∑' r, potential Q ((R.step i).branch r (MatrixMap.traceRight (spec.In i × R.D) E τ)) ≤
          (potential Q (MatrixMap.traceRight (spec.In i × R.D) E τ) ^ (2⁻¹ : ℝ) +
            (η * ENNReal.ofReal (MatrixMap.traceRight (spec.In i × R.D) E τ).trace.re) ^
              (2⁻¹ : ℝ)) ^ 2 + d i (MatrixMap.traceRight (spec.In i × R.D) E τ))
    {A : QReg} (x : QuantumComp L spec Ω A) (n : ℕ) (e : ℕ → ℝ≥0∞) (he : ∀ j < n, η ≤ e j)
    (hx : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) (hP : R.ForallQueries I P x ρ) :
    (∑' p, potential Q ((R.run I x).branch p ρ)) ^ (2⁻¹ : ℝ) ≤
      ∑' j, (e j * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I d x ρ) ^ (2⁻¹ : ℝ) := by
  classical
  induction x using QuantumComp.inductionOn generalizing n e with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, Ω u) fun p hp ↦ by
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
    rw [isChargeBound_portCharge_primBind_iff] at hx
    refine (rpow_inv_two_tsum_le_of_le_add_tsum
      (L := fun b ↦ ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)))
      (t := fun b ↦ potential Q (((I o).frame R.D).branch b ρ) +
        R.totalWeight I d (k b) (((I o).frame R.D).branch b ρ))
      (m := fun j b ↦ e j * ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re)
      fun b ↦ (ih b n e he (hx b) (hρb b) (hP b)).trans_eq (add_comm _ _)).trans ?_
    rw [add_comm]
    gcongr with j
    · rw [ENNReal.tsum_mul_left]
      gcongr
      exact ((I o).frame R.D).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    · rw [tsum_add, totalWeight_primBind]
      gcongr
      exact tsum_potential_frame_le Q (I o) hρ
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
    rw [isChargeBound_portCharge_queryBind_iff] at hx
    have hn : 1 ≤ n := hx.1
    have hpot : ∑' r, potential Q ((R.queryStep i E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step i).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q i E ℓ r ρ
    have htr : ∑' r, ENNReal.ofReal ((R.queryStep i E ℓ).branch r ρ).trace.re ≤
        ENNReal.ofReal ρ.trace.re := (R.queryStep i E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ
    rw [totalWeight_queryBind]
    have hk := fun r ↦ ih r (n - 1) (fun j ↦ e (j + 1)) (fun j hj ↦ he (j + 1) (by omega))
      (hx.2 r) (hρr r) (hP.2 r)
    refine (rpow_inv_two_tsum_le_of_le_add_tsum
      (L := fun r ↦ ∑' p, potential Q ((R.run I (k r)).branch p
        ((R.queryStep i E ℓ).branch r ρ)))
      (t := fun r ↦ potential Q ((R.queryStep i E ℓ).branch r ρ) +
        R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ))
      (m := fun j r ↦ e (j + 1) * ENNReal.ofReal ((R.queryStep i E ℓ).branch r ρ).trace.re)
      fun r ↦ (hk r).trans_eq (add_comm _ _)).trans ?_
    have hq0 := hη i E _ hP.1
      ((SubInstrument.relabel (queryEquivIn ℓ R.D)).posSemidef_branch_apply () hρ)
    change ∑' r, potential Q ((R.step i).branch r (callInput ℓ R.D ρ)) ≤
      (potential Q (callInput ℓ R.D ρ) ^ (2⁻¹ : ℝ) +
        (η * ENNReal.ofReal (callInput ℓ R.D ρ).trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
          d i (callInput ℓ R.D ρ) at hq0
    rw [potential_callInput, trace_callInput, ← hpot] at hq0
    have hη0 : η ≤ e 0 := he 0 (by omega)
    have hq0' : ∑' r, potential Q ((R.queryStep i E ℓ).branch r ρ) ≤
        (potential Q ρ ^ (2⁻¹ : ℝ) + (e 0 * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
          d i (callInput ℓ R.D ρ) :=
      hq0.trans (by gcongr)
    rw [tsum_add]
    refine (add_le_add (rpow_inv_two_add_le_of_le_sq hq0') le_rfl).trans ?_
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    calc _ ≤ (e 0 * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
          (potential Q ρ + (d i (callInput ℓ R.D ρ) + ∑' r, R.totalWeight I d (k r)
            ((R.queryStep i E ℓ).branch r ρ))) ^ (2⁻¹ : ℝ) +
          ∑' j, (e (j + 1) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
          gcongr with j
          rw [ENNReal.tsum_mul_left]
          gcongr
      _ = _ := by ring

/-- **Every call costs like a sponge call**: from a positive semidefinite `ρ`, a program of at
most `n` calls, all satisfying `P`, ends with event weight `√w ≤ ∑' j, √(e j · tr ρ) + √(w ρ + ∑ d)`
for every `e` dominating `η` below `n`. -/
theorem rpow_inv_two_eventWeight_le_sqrtCalls
    (hη : ∀ i (E : QReg) (τ : Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ),
      P i E τ →
      τ.PosSemidef →
        ∑' r, potential Q ((R.step i).branch r (MatrixMap.traceRight (spec.In i × R.D) E τ)) ≤
          (potential Q (MatrixMap.traceRight (spec.In i × R.D) E τ) ^ (2⁻¹ : ℝ) +
            (η * ENNReal.ofReal (MatrixMap.traceRight (spec.In i × R.D) E τ).trace.re) ^
              (2⁻¹ : ℝ)) ^ 2 + d i (MatrixMap.traceRight (spec.In i × R.D) E τ))
    {A : QReg} (x : QuantumComp L spec Ω A) (n : ℕ) (e : ℕ → ℝ≥0∞) (he : ∀ j < n, η ≤ e j)
    (hx : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) (hP : R.ForallQueries I P x ρ) :
    R.eventWeight I Q x ρ ^ (2⁻¹ : ℝ) ≤
      ∑' j, (e j * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential Q ρ + R.totalWeight I d x ρ) ^ (2⁻¹ : ℝ) := by
  rw [eventWeight_eq_tsum_potential]
  exact rpow_inv_two_tsum_potential_run_le_sqrtCalls R I Q P η d hη x n e he hx hρ hP

end sqrtRun

/-- `∑' j, √(e j · t)` for `e` equal to `η` below `n` and `0` above: `n √(η t)`. -/
theorem tsum_rpow_inv_two_ite (n : ℕ) (η t : ℝ≥0∞) :
    ∑' j, ((if j < n then η else 0) * t) ^ (2⁻¹ : ℝ) = n * (η * t) ^ (2⁻¹ : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
    simp only [show ¬ j < n by simpa using hj, ↓reduceIte, zero_mul]
    exact ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [Finset.sum_congr rfl (g := fun _ ↦ (η * t) ^ (2⁻¹ : ℝ)) fun j hj ↦ by
      simp only [Finset.mem_range.mp hj, ↓reduceIte],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Weights and invariants along a run -/

/-- A support condition read off the left factor passes to the partial trace. -/
theorem querySupportedOn_traceRight {α E Y : Type*} [Fintype E] {q : α → Y} {T : Set Y}
    {τ : Matrix (α × E) (α × E) ℂ} (h : QuerySupportedOn (fun m : α × E ↦ q m.1) T τ) :
    QuerySupportedOn q T (MatrixMap.traceRight α E τ) := by
  intro a b hab
  rw [MatrixMap.traceRight_apply] at hab
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  exact h _ _ he

section weights

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- Two conditions at every call give their conjunction. -/
theorem forallQueries_inter
    {P P' : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    {x : QuantumComp L spec Ω A} {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : R.ForallQueries I P x ρ) (h' : R.ForallQueries I P' x ρ) :
    R.ForallQueries I (fun i E σ ↦ P i E σ ∧ P' i E σ) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind _ o k ih => exact fun b ↦ ih b (h b) (h' b)
  | queryBind _ i E ℓ k ih => exact ⟨⟨h.1, h'.1⟩, fun r ↦ ih r (h.2 r) (h'.2 r)⟩

/-- **The grade at every call, and the calls of zero charge.** If port `i` raises the grade `g`
of the support by at most `κ i`, a program of charge at most `n` from support on grades at most
`t` presents every call an operator supported on grades at most `t + n`; with a second charge `κb`
of budget `0`, every port called has `κb i = 0`. -/
theorem forallQueries_grade_of_charge (g : R.D → ℕ) (κ κb : spec.Port → ℕ)
    (hR : ∀ i r t (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) (Set.Iic t) σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ g m.2) (Set.Iic (t + κ i))
          ((R.step i).branch r σ))
    (x : QuantumComp L spec Ω A) {n : ℕ} (hx : IFreeM.IsChargeBound x (portCharge κ) n)
    (hb : IFreeM.IsChargeBound x (portCharge κb) 0) {t : ℕ} {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ g m.2) (Set.Iic t) ρ) :
    R.ForallQueries I (fun i E σ ↦ κb i = 0 ∧
      QuerySupportedOn (fun m : (spec.In i × R.D) × E ↦ g m.1.2) (Set.Iic (t + n)) σ) x ρ := by
  induction x using QuantumComp.inductionOn generalizing n t with
  | pure _ _ => trivial
  | primBind _ o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at hx hb
    rw [QuantumRuntime.forallQueries_primBind_iff]
    exact fun b ↦ ih b (hx b) (hb b) (QuerySupportedOn.amplify_snd (q := g) hρ _)
  | queryBind _ i E ℓ k ih =>
    obtain ⟨hq, hk⟩ := (isChargeBound_portCharge_queryBind_iff κ i E ℓ k n).mp hx
    obtain ⟨hqb, hkb⟩ := (isChargeBound_portCharge_queryBind_iff κb i E ℓ k 0).mp hb
    rw [QuantumRuntime.forallQueries_queryBind_iff]
    refine ⟨⟨Nat.le_zero.mp hqb, ?_⟩, fun r ↦ ?_⟩
    · exact (supportedOn_callInput R g (Set.Iic t) i E ℓ hρ).mono
        (Set.Iic_subset_Iic.2 (Nat.le_add_right t n))
    · have hb' := hkb r
      rw [Nat.zero_sub] at hb'
      have he : t + κ i + (n - κ i) = t + n := by omega
      exact (ih r (hk r) hb' (supportedOn_queryStep_of_step R g (Set.Iic t) (Set.Iic (t + κ i))
        i (fun r σ hσ ↦ hR i r t σ hσ) E ℓ r hρ)).mono I fun _ _ _ h ↦ ⟨h.1, he ▸ h.2⟩

end weights

/-! ## No decompressed `⊥` at the calls -/

section noBot

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]
  {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **No decompressed `⊥` at the calls, for any steps keeping `NoBot`**: from an operator with no
empty decompressed cell, every call of a run of `hwRuntimeOf W₀ m₀ step` is presented an operator
whose input has none. -/
theorem forallQueries_noBot_of_steps {spec : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ i, SubInstrument (spec.In i × QReg.of (HwReg X Z M))
      (spec.Out i × QReg.of (HwReg X Z M)) (spec.Result i))
    (hstep : StepsKeepNoBot step) (x : QuantumComp L spec Ω A)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hρ : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    (hwRuntimeOf W₀ m₀ step).ForallQueries I (fun i E τ ↦
      QuerySupportedOn (fun m : spec.In i × HwReg X Z M ↦ m.2) {s | NoBot s}
        (MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ compressReg X Z M)
          (MatrixMap.traceRight _ E τ))) x ρ := by
  set R := hwRuntimeOf (spec := spec) W₀ m₀ step
  have hC : compressReg X Z M * compressReg X Z M = 1 := compressReg_mul_self
  set dR := conjReg R (compressReg X Z M) compressReg_mul_self conjTranspose_compressReg
  have h1 := forallQueries_supportedOn_of_steps dR {s | NoBot s}
    (fun i r σ hσ ↦ hstep i r σ hσ) I x hρ
  have hstep' : ∀ i r, (R.step i).branch r ∘ₗ
      (MatrixMap.conj (compressReg X Z M)).amplifyLeft (spec.In i) =
      (MatrixMap.conj (compressReg X Z M)).amplifyLeft (spec.Out i) ∘ₗ (dR.step i).branch r :=
    fun i r ↦ by
      rw [conjReg_branch R (compressReg X Z M) compressReg_mul_self conjTranspose_compressReg i r]
      simp only [MatrixMap.amplifyLeft_conj]
      rw [← LinearMap.comp_assoc, conj_one_kronecker_comp_self R _ hC, LinearMap.id_comp]
  have hP : ∀ (i : spec.Port) (E : QReg)
      (τ : Matrix ((spec.In i × HwReg X Z M) × E) ((spec.In i × HwReg X Z M) × E) ℂ),
      QuerySupportedOn (fun m : (spec.In i × HwReg X Z M) × E ↦ m.1.2) {s | NoBot s} τ →
      QuerySupportedOn (fun m : spec.In i × HwReg X Z M ↦ m.2) {s | NoBot s}
        (MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ compressReg X Z M)
          (MatrixMap.traceRight _ E (((MatrixMap.conj
            (compressReg X Z M)).amplifyLeft (spec.In i)).amplify E τ))) := fun i E τ hτ ↦ by
    rw [MatrixMap.amplifyLeft_conj,
      ← LinearMap.comp_apply (MatrixMap.conj _) (MatrixMap.traceRight _ E),
      ← MatrixMap.traceRight_comp_amplify, LinearMap.comp_apply,
      ← LinearMap.comp_apply (MatrixMap.amplify _ E) (MatrixMap.amplify _ E),
      ← MatrixMap.amplify_comp, conj_one_kronecker_comp_self R _ hC,
      MatrixMap.amplify_id, LinearMap.id_apply]
    exact querySupportedOn_traceRight (q := fun m : spec.In i × HwReg X Z M ↦ m.2) hτ
  have h2 := ForallQueries.of_simulation I (R₁ := dR) (R₂ := R)
    (V := MatrixMap.conj (compressReg X Z M)) hstep'
    (P₂ := fun i E τ ↦
      QuerySupportedOn (fun m : spec.In i × HwReg X Z M ↦ m.2) {s | NoBot s}
        (MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ compressReg X Z M)
          (MatrixMap.traceRight _ E τ))) hP h1
  have hρ' : (MatrixMap.conj (compressReg X Z M)).amplifyLeft A
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ) = ρ := by
    rw [MatrixMap.amplifyLeft_conj,
      ← LinearMap.comp_apply (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M)),
      conj_one_kronecker_comp_self R _ hC, LinearMap.id_apply]
  rw [hρ'] at h2
  exact h2

/-- **No decompressed `⊥` at the calls of an extension of the hardwired runtime** by ports keeping
`NoBot` (e.g. record ports). -/
theorem forallQueries_noBot_spongeHardwiredRuntime_extend (W₀ : Hw X Z) (m₀ : M)
    {t : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (t.In j × QReg.of (HwReg X Z M))
      (t.Out j × QReg.of (HwReg X Z M)) (t.Result j))
    (h' : StepsKeepNoBot step') (x : QuantumComp L ((hwSpec X Z M).sum t) Ω A)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hρ : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := t) step').ForallQueries I (fun i E τ ↦
      QuerySupportedOn (fun m : ((hwSpec X Z M).sum t).In i × HwReg X Z M ↦ m.2) {s | NoBot s}
        (MatrixMap.conj ((1 : Matrix (((hwSpec X Z M).sum t).In i)
          (((hwSpec X Z M).sum t).In i) ℂ) ⊗ₖ compressReg X Z M)
          (MatrixMap.traceRight _ E τ))) x ρ :=
  forallQueries_noBot_of_steps I W₀ m₀ _ (stepsKeepNoBot_extend W₀ m₀ step' h') x hρ

end noBot

/-! ## The read costs from the fresh bound -/

section readCost

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

omit [Fintype X] [Fintype Z] [Fintype M] [DecidableEq M] in
/-- **The event is up-closed in every read cell** when its slices are. -/
theorem upCell_of_upClosed (S : Set (HwReg X Z M)) (hup : ∀ W m, UpClosed (slice S W m))
    (c : HwRead X Z M) : UpCell S c := by
  cases c with
  | readH z upd => exact fun s hs hS y ↦ (hup s.2.1 s.2.2).h s.1.toDbs hS z y hs
  | readK x upd => exact fun s hs hS y ↦ (hup s.2.1 s.2.2).k s.1.toDbs hS x y hs
  | readK' x upd => exact fun s hs hS y ↦ (hup s.2.1 s.2.2).k' s.1.toDbs hS x y hs

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- A count fraction below `ε`, in reals. -/
theorem natCast_div_le_toReal {a b : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (h : (a : ℝ≥0∞) / b ≤ ε) : (a : ℝ) / b ≤ ε.toReal := by
  have h' := ENNReal.toReal_mono hεtop h
  rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h'

omit [DecidableEq X] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- The sizes of the databases are at most the grade. -/
theorem size_lt_of_dbGrade_le {D : DbReg X Z} {N : ℕ} (h : dbGrade D ≤ N) :
    D.1.size < N + 1 ∧ D.2.1.size < N + 1 ∧ D.2.2.size < N + 1 :=
  ⟨Nat.lt_succ_of_le ((le_max_left _ _).trans h),
    Nat.lt_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans h),
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans h)⟩

omit [DecidableEq M] in
/-- **The empty-cell term of a read from the fresh bound**: on states of database grade at most
`N`, for an event with up-closed slices and the fresh bound `ε` below `N + 1` entries,
`keepE ≤ ε tr σ`. A state in the event flips for no value; one outside for at most the
fraction `ε` of the values (`F/|X|` at an `h` cell). -/
theorem keepE_le_of_freshBound (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (hup : ∀ W m, UpClosed (slice S W m)) {N : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ W m, FreshBound (slice S W m) (N + 1) ε) (c : HwRead X Z M)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef)
    (hg : QuerySupportedOn (fun q : Unit × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic N) σ) :
    keepE S c σ ≤ ε.toReal * σ.trace.re := by
  have hup' := upCell_of_upClosed S hup c
  cases c with
  | readH z upd =>
    unfold keepE
    refine sum_mul_diag_re_le_trace hσ _ fun q hq0 ↦ ?_
    split_ifs with hq
    · by_cases hS : q.2 ∈ S
      · rw [show flipCnt S (.readH z upd) q = 0 from Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun b _ h ↦ h ⟨fun _ ↦ hS, fun _ ↦ hup' q.2 hq.2 hS b⟩)]
        simp
      · obtain ⟨h1, h2, h3⟩ := size_lt_of_dbGrade_le (hg q q hq0).1
        have hf := (hε q.2.2.1 q.2.2.2).h q.2.1.toDbs hS h1 h2 h3 z hq.2
        refine le_trans ?_ (natCast_div_le_toReal hεtop hf)
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun b hb ↦ ?_))
          (Nat.cast_nonneg _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        by_contra hc
        exact hb ⟨fun h ↦ absurd h hc, fun h ↦ absurd h hS⟩
    · exact ENNReal.toReal_nonneg
  | readK x upd =>
    unfold keepE
    refine sum_mul_diag_re_le_trace hσ _ fun q hq0 ↦ ?_
    split_ifs with hq
    · by_cases hS : q.2 ∈ S
      · rw [show flipCnt S (.readK x upd) q = 0 from Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun b _ h ↦ h ⟨fun _ ↦ hS, fun _ ↦ hup' q.2 hq.2 hS b⟩)]
        simp
      · obtain ⟨h1, h2, h3⟩ := size_lt_of_dbGrade_le (hg q q hq0).1
        have hf := (hε q.2.2.1 q.2.2.2).k q.2.1.toDbs hS h1 h2 h3 x hq.2
        refine le_trans ?_ (natCast_div_le_toReal hεtop hf)
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun b hb ↦ ?_))
          (Nat.cast_nonneg _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        by_contra hc
        exact hb ⟨fun h ↦ absurd h hc, fun h ↦ absurd h hS⟩
    · exact ENNReal.toReal_nonneg
  | readK' x upd =>
    unfold keepE
    refine sum_mul_diag_re_le_trace hσ _ fun q hq0 ↦ ?_
    split_ifs with hq
    · by_cases hS : q.2 ∈ S
      · rw [show flipCnt S (.readK' x upd) q = 0 from Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun b _ h ↦ h ⟨fun _ ↦ hS, fun _ ↦ hup' q.2 hq.2 hS b⟩)]
        simp
      · obtain ⟨h1, h2, h3⟩ := size_lt_of_dbGrade_le (hg q q hq0).1
        have hf := (hε q.2.2.1 q.2.2.2).k' q.2.1.toDbs hS h1 h2 h3 x hq.2
        refine le_trans ?_ (natCast_div_le_toReal hεtop hf)
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun b hb ↦ ?_))
          (Nat.cast_nonneg _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        by_contra hc
        exact hb ⟨fun h ↦ absurd h hc, fun h ↦ absurd h hS⟩
    · exact ENNReal.toReal_nonneg

omit [DecidableEq M] in
/-- **The recorded-cell term**: `recW ≤ (2/|X| + 2/|Z|) tr σ`. -/
theorem recW_le (c : HwRead X Z M) {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ}
    (hσ : σ.PosSemidef) :
    recW c σ ≤ (2 / Fintype.card X + 2 / Fintype.card Z) * σ.trace.re := by
  cases c with
  | readH z upd =>
    unfold recW
    refine sum_mul_diag_re_le_trace hσ _ fun q _ ↦ ?_
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · positivity
  | readK x upd =>
    unfold recW
    refine sum_mul_diag_re_le_trace hσ _ fun q _ ↦ ?_
    split_ifs
    · exact le_add_of_nonneg_left (by positivity)
    · positivity
  | readK' x upd =>
    unfold recW
    refine sum_mul_diag_re_le_trace hσ _ fun q _ ↦ ?_
    split_ifs
    · exact le_add_of_nonneg_left (by positivity)
    · positivity

end readCost

/-! ## Reads that keep the memory, along an extension of the hardwired runtime -/

section keepReads

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- `ofReal (2 / n) = 2 / n`. -/
theorem ofReal_two_div_natCast {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (2 / (n : ℝ)) = 2 / (n : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat]

variable (X Z) in
/-- The additive cost of a read that keeps the memory, per unit of trace: `ε + 2/|X| + 2/|Z|`. -/
noncomputable def keepCost (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ε + 2 / (Fintype.card X : ℝ≥0∞) + 2 / (Fintype.card Z : ℝ≥0∞)

/-- **A read that keeps the memory costs like a sponge call**: on a state of database grade at
most `N` with no decompressed `⊥`, for an event with up-closed slices and the fresh bound `ε` below
`N + 1` entries, `∑ w' ≤ (√w + √(ε tr σ))² + (ε + 2/|X| + 2/|Z|) tr σ`
(ReadCost's `potential_readKeep_le_sqrt`, `keepE_le_of_freshBound`, `recW_le`). -/
theorem tsum_potential_readKeep_le (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (hup : ∀ W m, UpClosed (slice B W m)) (c : HwRead X Z M) (hk : KeepUpd c) {N : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef)
    (hg : QuerySupportedOn (fun q : Unit × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic N) σ)
    (hnb : QuerySupportedOn (fun m : Unit × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M) σ)) :
    ∑' r, potential (hwProjector B) (MatrixMap.conj (hwReadKraus c r) σ) ≤
      (potential (hwProjector B) σ ^ (2⁻¹ : ℝ) + (ε * ENNReal.ofReal σ.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        keepCost X Z ε * ENNReal.ofReal σ.trace.re := by
  have hE := keepE_le_of_freshBound B hup hεtop hε c hσ hg
  have hR := recW_le c hσ
  have htr : 0 ≤ σ.trace.re := (Complex.nonneg_iff.1 hσ.trace_nonneg).1
  refine (potential_readKeep_le_sqrt B c hk (upCell_of_upClosed B hup c) hσ
    (readNoBot_of_noBot c hnb)).trans (add_le_add ?_ ?_)
  · gcongr
    refine (ENNReal.ofReal_le_ofReal hE).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hεtop]
  · calc ENNReal.ofReal (keepE B c σ + recW c σ)
        ≤ ENNReal.ofReal ((ε.toReal + (2 / Fintype.card X + 2 / Fintype.card Z)) *
            σ.trace.re) :=
          ENNReal.ofReal_le_ofReal (by rw [add_mul]; exact add_le_add hE hR)
      _ = keepCost X Z ε * ENNReal.ofReal σ.trace.re := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hεtop,
            ofReal_two_div_natCast Fintype.card_pos, ofReal_two_div_natCast Fintype.card_pos,
            keepCost, add_assoc]

open scoped Classical in
variable (X Z M) in
/-- The charge of the calls of an extension of the hardwired runtime other than the reads that
keep the memory. -/
noncomputable def nonKeep (t : QuantumOracleSpec.{0, 0}) : ((hwSpec X Z M).sum t).Port → ℕ
  | .inl (.inl (.inl _)) => 1
  | .inl (.inl (.inr c)) => if KeepUpd c then 0 else 1
  | .inl (.inr _) => 1
  | .inr _ => 1

/-- **A program of reads that keep the memory, on an extension of the hardwired runtime**: from
an operator of database grade at most `t` with no decompressed `⊥`, a program of at most `n` calls,
all reads that keep the memory, ends with
`√w ≤ ∑' j<n, √(ε tr ρ) + √(w ρ + n (ε + 2/|X| + 2/|Z|) tr ρ)` for an event with up-closed slices
and the fresh bound `ε` below `N + 1 ≥ t + n + 1` entries. The added ports must keep `NoBot` in the
decompressed basis and raise the database grade by at most one. -/
theorem rpow_inv_two_eventWeight_keepReads_le (B : Set (HwReg X Z M)) [DecidablePred (· ∈ B)]
    (hup : ∀ W m, UpClosed (slice B W m)) (W₀ : Hw X Z) (m₀ : M) {T : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (T.In j × QReg.of (HwReg X Z M))
      (T.Out j × QReg.of (HwReg X Z M)) (T.Result j))
    (h'nb : StepsKeepNoBot step')
    (h'g : ∀ j r t (σ : Matrix (T.In j × HwReg X Z M) (T.In j × HwReg X Z M) ℂ),
      QuerySupportedOn (fun q : T.In j × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic t) σ →
        QuerySupportedOn (fun q : T.Out j × HwReg X Z M ↦ dbGrade q.2.1) (Set.Iic (t + 1))
          ((step' j).branch r σ))
    {N : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L ((hwSpec X Z M).sum T) Ω A) {n t : ℕ}
    (hy : IFreeM.IsChargeBound y (portCharge fun _ ↦ 1) n)
    (hyk : IFreeM.IsChargeBound y (portCharge (nonKeep X Z M T)) 0) (htn : t + n ≤ N)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : ρ.PosSemidef)
    (hg : QuerySupportedOn (fun m : A × HwReg X Z M ↦ dbGrade m.2.1) (Set.Iic t) ρ)
    (hnb : QuerySupportedOn (fun m : A × HwReg X Z M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M) ρ)) :
    ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step').eventWeight I (hwProjector B) y ρ ^
        (2⁻¹ : ℝ) ≤
      ∑' j, ((if j < n then ε else 0) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential (hwProjector B) ρ + n * keepCost X Z ε * ENNReal.ofReal ρ.trace.re) ^
          (2⁻¹ : ℝ) := by
  set R := (spongeHardwiredRuntime X Z W₀ m₀).extend (t := T) step'
  have hstepg : ∀ i r t (σ : Matrix (((hwSpec X Z M).sum T).In i × R.D)
      (((hwSpec X Z M).sum T).In i × R.D) ℂ),
      QuerySupportedOn (fun m : ((hwSpec X Z M).sum T).In i × R.D ↦ dbGrade m.2.1)
        (Set.Iic t) σ →
      QuerySupportedOn (fun m : ((hwSpec X Z M).sum T).Out i × R.D ↦ dbGrade m.2.1)
        (Set.Iic (t + 1)) ((R.step i).branch r σ) := by
    rintro (i | j) r t σ hσ
    · exact querySupportedOn_spongeHardwiredRuntime_step W₀ m₀ i r t σ hσ
    · exact h'g j r t σ hσ
  have hP := forallQueries_inter R I
    (forallQueries_grade_of_charge R I (fun s ↦ dbGrade s.1) (fun _ ↦ 1) (nonKeep X Z M T)
      hstepg y hy hyk hg)
    (forallQueries_noBot_spongeHardwiredRuntime_extend I W₀ m₀ step' h'nb y hnb)
  refine (rpow_inv_two_eventWeight_le_sqrtCalls R I (hwProjector B) _ ε
    (fun _ σ ↦ keepCost X Z ε * ENNReal.ofReal σ.trace.re) (fun i E τ hτ hτp ↦ ?_) y n
    (fun j ↦ if j < n then ε else 0) (fun j hj ↦ by simp [hj]) hy hρ hP).trans ?_
  · obtain ⟨⟨h0, hgr⟩, hnb'⟩ := hτ
    rcases i with ((p | c) | c) | j
    · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
    · have hk : KeepUpd c := by
        by_contra hk
        have h1 : nonKeep X Z M T (.inl (.inl (.inr c))) = 1 := by
          simp only [nonKeep, hk, ↓reduceIte]
        omega
      have hstep : ∀ r, (R.step (.inl (.inl (.inr c)))).branch r =
          MatrixMap.conj (hwReadKraus c r) := fun r ↦
        spongeHardwiredRuntime_step_read W₀ m₀ c r
      simp only [hstep]
      exact tsum_potential_readKeep_le B hup c hk hεtop hε hτp.traceRight
        ((querySupportedOn_traceRight (q := fun m : Unit × HwReg X Z M ↦
          dbGrade m.2.1) hgr).mono (Set.Iic_subset_Iic.mpr htn)) hnb'
    · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
    · exact absurd (h0 : (1 : ℕ) = 0) one_ne_zero
  · refine add_le_add le_rfl (ENNReal.rpow_le_rpow (add_le_add le_rfl ?_) (by norm_num))
    refine (totalWeight_const_mul_weight R I (keepCost X Z ε)
      (fun _ σ ↦ ENNReal.ofReal σ.trace.re) y ρ).trans_le ?_
    have h1 := totalWeight_chargeTrace_le R I (fun _ ↦ 1) y hy hρ
    simp only [Nat.cast_one, one_mul] at h1
    calc keepCost X Z ε * R.totalWeight I (fun _ σ ↦ ENNReal.ofReal σ.trace.re) y ρ
        ≤ keepCost X Z ε * (n * ENNReal.ofReal ρ.trace.re) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = n * keepCost X Z ε * ENNReal.ofReal ρ.trace.re := by ring

end keepReads

end Quantum.Sponge

end
