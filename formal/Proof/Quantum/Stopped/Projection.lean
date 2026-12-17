module

public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Games.Pointwise

@[expose] public section

/-!
# Comparing two runtimes on some ports, by projection

Two runtimes on one private register `D` (a database, with any quantum memory, entangled with the
adversary), with Kraus operators `U` and `W`, are equal at the ports with `cmp i = false` and
compared at the others (the classical stopped reads, at any port). No classical label of `D` is
assumed.

* Core (`rpow_inv_two_evalDistMap_le_proj`): if the Kraus weight of `U - W` at a compared port is at
  most `4 w`, then `√P₁ ≤ √P₀ + ∑ₙ √(4 μₙ)`, `μₙ = callWeight … w … n` the weight `w` of the input
  of the `n`-th compared call, summed over the paths, against the first runtime. Calls of the other
  ports cost nothing: no factor of the number `q` of quantum calls. With at most `s` compared calls:
  `√(s · 4 · totalWeight (cmpWeight cmp w))` (`…_total`), `2 s √δ` for per-call weight `δ`
  (`…_of_callWeight_le`) or for `w ≤ δ · trace` (`…_of_le_trace`).
* The game (`sqrt_evalDist₂_le_proj`, `sqrt_evalDist₂_le_proj_of_le_trace`): the compared ports are
  the signing ports, `s` the signing budget of `Bounded`.
* Kraus hypotheses: `krausWeight_sub_le_of_eqOn` (agreement on the columns outside `bad`, weight
  `diagMass bad`); `krausWeight_sub_le_avg` (a uniform base `b` drawn inside the step with amplitude
  `c`, `c² = 1/|B|`, written into the output, per-base trace-nonincreasing families agreeing outside
  `bad b`: weight `avg_b diagMass (bad b)`); `avg_diagMass_le` (pointwise counting: if every basis
  state is bad for at most a fraction `δ` of the bases, `avg_b diagMass (bad b) σ ≤ δ · tr σ`);
  combined in `rpow_inv_two_evalDistMap_le_proj_avg` (`2 s √δ`).
* `avg_sqrt_le_proj`: averaging over an outer hidden parameter.
* `detKraus`, `detStep`: basis-deterministic classical steps (outcome `out j`, next state `g j`,
  injective on each outcome); `detKraus_apply_eq`.
* `recordBad`, `grindR_eq_of_not_mem_recordBad`: stopped reads of read rules agreeing off the
  records agree off the recorded subspace.
-/

open IPFunctor Matrix
open scoped ENNReal Kronecker ComplexOrder

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.Xmss.Hybrid _root_.Quantum.QuantumRuntime

/-! ## The Kraus weight of a difference supported on a set -/

section operator

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Finite sums.** Two trace-nonincreasing Kraus families (on the finite set `T` of outcomes)
whose operators agree on the columns outside `S`: the summed weights of the differences on a
positive semidefinite `σ` are at most `4` times the diagonal mass of `S`. With `G = K - K'`,
`∑ Gᴴ G + ∑ (K + K')ᴴ (K + K') = 2 ∑ Kᴴ K + 2 ∑ K'ᴴ K' ≤ 4` and `∑ Gᴴ G = P (∑ Gᴴ G) P`. -/
theorem sum_ofReal_trace_conj_sub_le {ι : Type*} (K K' : ι → Matrix m n ℂ) (T : Finset ι)
    (hK : (1 - ∑ r ∈ T, (K r)ᴴ * K r).PosSemidef)
    (hK' : (1 - ∑ r ∈ T, (K' r)ᴴ * K' r).PosSemidef) (S : Set n)
    (hS : ∀ r a b, b ∉ S → K r a b = K' r a b) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    ∑ r ∈ T, ENNReal.ofReal (MatrixMap.conj (K r - K' r) σ).trace.re ≤ 4 * diagMass S σ := by
  set P := setProj S
  have hP : Pᴴ = P := conjTranspose_setProj S
  have hPP : P * P = P := setProj_mul_self S
  have hG : ∀ r, K r - K' r = (K r - K' r) * P := fun r ↦
    sub_eq_sub_mul_setProj _ _ S fun a b hb ↦ hS r a b hb
  set H := ∑ r ∈ T, (K r - K' r)ᴴ * (K r - K' r)
  have hPHP : P * H * P = H := by
    simp only [H, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : (K r - K' r)ᴴ = P * (K r - K' r)ᴴ := by
      conv_lhs => rw [hG r]
      rw [conjTranspose_mul, hP]
    calc P * ((K r - K' r)ᴴ * (K r - K' r)) * P
        = (P * (K r - K' r)ᴴ) * ((K r - K' r) * P) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hr, ← hG r]
  set C := ∑ r ∈ T, (K r + K' r)ᴴ * (K r + K' r)
  set A := ∑ r ∈ T, (K r)ᴴ * K r
  set B := ∑ r ∈ T, (K' r)ᴴ * K' r
  have htot : H + C = A + A + (B + B) := by
    simp only [H, C, A, B, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add]
    abel
  have hsum : (4 : ℂ) • (1 : Matrix n n ℂ) - H = C + ((1 - A) + (1 - A) + ((1 - B) + (1 - B))) := by
    rw [eq_sub_of_add_eq htot]
    module
  have hpos : ((4 : ℂ) • P - H).PosSemidef := by
    have h0 : (C + ((1 - A) + (1 - A) + ((1 - B) + (1 - B)))).PosSemidef :=
      (posSemidef_sum T fun r _ ↦ posSemidef_conjTranspose_mul_self (K r + K' r)).add
        ((hK.add hK).add (hK'.add hK'))
    have h := h0.conjTranspose_mul_mul_same P
    rw [← hsum, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hPP, hPHP] at h
    exact h
  have hle : (H * σ).trace.re ≤ 4 * (P * σ).trace.re := by
    have h := hpos.trace_mul_re_nonneg hσ
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re] at h
    norm_num at h
    linarith
  have hnn : ∀ r ∈ T, 0 ≤ (MatrixMap.conj (K r - K' r) σ).trace.re := fun r _ ↦
    (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
  have htr : ∑ r ∈ T, (MatrixMap.conj (K r - K' r) σ).trace.re = (H * σ).trace.re := by
    simp only [MatrixMap.trace_conj_apply, H, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, htr, ← ofReal_trace_setProj_mul S hσ,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal hle

/-- **All outcomes.** The Kraus weight of the difference of two trace-nonincreasing Kraus families
agreeing on the columns outside `S` is at most `4` times the diagonal mass of `S`. The outcome type
need not be finite. -/
theorem tsum_ofReal_trace_conj_sub_le {ι : Type*} (K K' : ι → Matrix m n ℂ)
    (hK : ∀ T : Finset ι, (1 - ∑ r ∈ T, (K r)ᴴ * K r).PosSemidef)
    (hK' : ∀ T : Finset ι, (1 - ∑ r ∈ T, (K' r)ᴴ * K' r).PosSemidef) (S : Set n)
    (hS : ∀ r a b, b ∉ S → K r a b = K' r a b) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    ∑' r, ENNReal.ofReal (MatrixMap.conj (K r - K' r) σ).trace.re ≤ 4 * diagMass S σ :=
  Summable.tsum_le_of_sum_le CompleteLattice.summable fun T ↦
    sum_ofReal_trace_conj_sub_le K K' T (hK T) (hK' T) S hS hσ

end operator

/-- `√(4 δ) = 2 √δ`. -/
theorem rpow_inv_two_four_mul (δ : ℝ≥0∞) :
    (4 * δ) ^ (2⁻¹ : ℝ) = 2 * δ ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]
  norm_num

/-- The weights of the `n`-th call of a kind are monotone in the weight of the ports of that kind
alone. -/
theorem kindWeight_mono_of_kind {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)
    {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} {A : QReg} (cls : spec.Port → Bool)
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (h : ∀ i, cls i = false → ∀ σ, σ.PosSemidef → w i σ ≤ w' i σ) (x : QuantumComp L spec X A)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    kindWeight R I cls w x ρ n ≤ kindWeight R I cls w' x ρ n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => simp
  | primBind _ o k ih =>
    simp only [kindWeight_primBind]
    exact tsum_le_tsum fun b ↦ ih b (((I o).frame R.D).posSemidef_branch_apply b hρ) n
  | queryBind _ i E ℓ k ih =>
    have hr := fun r ↦ (R.queryStep i E ℓ).posSemidef_branch_apply r hρ
    cases hi : cls i
    · cases n with
      | zero =>
        rw [kindWeight_queryBind_zero R I cls i hi, kindWeight_queryBind_zero R I cls i hi]
        exact h i hi _ (posSemidef_callInput ℓ hρ)
      | succ n =>
        rw [kindWeight_queryBind_succ R I cls i hi, kindWeight_queryBind_succ R I cls i hi]
        exact tsum_le_tsum fun r ↦ ih r (hr r) n
    · rw [kindWeight_queryBind_cls R I cls i hi, kindWeight_queryBind_cls R I cls i hi]
      exact tsum_le_tsum fun r ↦ ih r (hr r) n

/-! ## A uniform base drawn inside the compared step -/

section base

variable {m n B : Type} {ι : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype B]

/-- Operators whose outputs carry the tag `b` (the base written into the register) have
orthogonal ranges: the trace of the conjugation by their sum is the sum of the traces. -/
theorem trace_conj_sum_of_tag (G : B → Matrix m n ℂ) (tag : m → B)
    (hG : ∀ b o j, G b o j ≠ 0 → tag o = b) (σ : Matrix n n ℂ) :
    (MatrixMap.conj (∑ b, G b) σ).trace = ∑ b, (MatrixMap.conj (G b) σ).trace := by
  classical
  have hcross : ∀ b b', b ≠ b' → (G b * σ * (G b')ᴴ).trace = 0 := fun b b' hb ↦ by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun o _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : G b o j = 0
    · simp [h1]
    · have h2 : G b' o j' = 0 := by
        by_contra h2
        exact hb ((hG b o j h1).symm.trans (hG b' o j' h2))
      simp [h2]
  simp only [MatrixMap.conj_apply, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ hcross b' b hb') (by simp)]

/-- The conjugation by a real multiple. -/
theorem trace_conj_ofReal_smul (c : ℝ) (K : Matrix m n ℂ) (σ : Matrix n n ℂ) :
    (MatrixMap.conj ((c : ℂ) • K) σ).trace.re = c ^ 2 * (MatrixMap.conj K σ).trace.re := by
  simp only [MatrixMap.conj_apply, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_smul]
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

/-- **A uniform base inside the step.** The compared step draws `b` uniformly (amplitude `c`,
`c² = 1/|B|`), writes it into its output (`tag`), and applies `K b` (first runtime) or `K' b`
(second runtime), trace-nonincreasing families agreeing on the columns outside `S b`. The Kraus
weight of the difference is at most `4` times the average over `b` of the diagonal mass of
`S b`. -/
theorem tsum_ofReal_trace_conj_sub_le_avg [Nonempty B] (K K' : B → ι → Matrix m n ℂ)
    (tag : m → B) (hKt : ∀ b r o j, K b r o j ≠ 0 → tag o = b)
    (hK't : ∀ b r o j, K' b r o j ≠ 0 → tag o = b)
    (hK : ∀ b (T : Finset ι), (1 - ∑ r ∈ T, (K b r)ᴴ * K b r).PosSemidef)
    (hK' : ∀ b (T : Finset ι), (1 - ∑ r ∈ T, (K' b r)ᴴ * K' b r).PosSemidef)
    (S : B → Set n) (hS : ∀ b r o j, j ∉ S b → K b r o j = K' b r o j)
    (c : ℝ) (hc : c ^ 2 = (Fintype.card B : ℝ)⁻¹) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    ∑' r, ENNReal.ofReal (MatrixMap.conj
        (∑ b, (c : ℂ) • K b r - ∑ b, (c : ℂ) • K' b r) σ).trace.re ≤
      4 * avg fun b ↦ diagMass (S b) σ := by
  have hnn : ∀ b r, 0 ≤ (MatrixMap.conj (K b r - K' b r) σ).trace.re := fun b r ↦
    (hσ.mul_mul_conjTranspose_same _).trace_re_nonneg
  have hr : ∀ r, ENNReal.ofReal (MatrixMap.conj
      (∑ b, (c : ℂ) • K b r - ∑ b, (c : ℂ) • K' b r) σ).trace.re =
      (Fintype.card B : ℝ≥0∞)⁻¹ * ∑ b, ENNReal.ofReal (MatrixMap.conj (K b r - K' b r) σ).trace.re
      := fun r ↦ by
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    rw [trace_conj_sum_of_tag (fun b ↦ (c : ℂ) • (K b r - K' b r)) tag (fun b o j h ↦ by
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at h
      by_cases h1 : K b r o j = 0
      · rw [h1, zero_sub] at h
        exact hK't b r o j fun h2 ↦ h (by rw [h2]; simp)
      · exact hKt b r o j h1) σ, Complex.re_sum]
    simp only [trace_conj_ofReal_smul, hc]
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg fun b _ ↦ hnn b r, ENNReal.ofReal_inv_of_pos
        (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  simp only [hr, ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  calc (Fintype.card B : ℝ≥0∞)⁻¹ *
        ∑ b, ∑' r, ENNReal.ofReal (MatrixMap.conj (K b r - K' b r) σ).trace.re
      ≤ (Fintype.card B : ℝ≥0∞)⁻¹ * ∑ b, 4 * diagMass (S b) σ := by
        gcongr with b
        exact tsum_ofReal_trace_conj_sub_le (K b) (K' b) (hK b) (hK' b) (S b) (hS b) hσ
    _ = 4 * avg fun b ↦ diagMass (S b) σ := by
        rw [avg, ← Finset.mul_sum]
        ring

end base

/-! ## Two runtimes compared on some ports -/

section compare

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {X : QReg → Type w} {D : QReg}
  {s₀ s₁ : ∀ i, SubInstrument (spec.In i × D) (spec.Out i × D) (spec.Result i)}
  {U W : ∀ i, spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ}
  (σ₀ : SubState D)
  (hU : ∀ i r, (s₀ i).branch r = MatrixMap.conj (U i r))
  (hW : ∀ i r, (s₁ i).branch r = MatrixMap.conj (W i r))
  (cmp : spec.Port → Bool)

/-- A weight `w` restricted to the compared ports. -/
noncomputable def cmpWeight (w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞) :
    ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞ :=
  fun i σ ↦ if cmp i then w i σ else 0

/-- The weight `w` of the input of the `n`-th compared call, summed over the paths of the run of
`x` from `ρ` against the first runtime `mk D σ₀ s₀`. -/
noncomputable def callWeight (w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞)
    {A : QReg} (x : QuantumComp L spec X A) (ρ : SubState A) (n : ℕ) : ℝ≥0∞ :=
  kindWeight (QuantumRuntime.mk D σ₀ s₀) I (fun i ↦ !cmp i) w x (ρ.matrix ⊗ₖ σ₀.matrix) n

variable {cmp}

/-- The charge of the compared calls is the charge of the kind `cmp i = true`. -/
theorem portCharge_cmp :
    (Sponge.portCharge (L := L) (spec := spec) fun i ↦ if cmp i then 1 else 0) =
      Sponge.portCharge fun i ↦ if (fun i ↦ !cmp i) i then 0 else 1 := by
  congr 1
  funext i
  cases h : cmp i <;> simp [h]

theorem cmpWeight_eq (w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞) :
    (fun i σ ↦ if (fun i ↦ !cmp i) i then 0 else w i σ) = cmpWeight cmp w := by
  funext i σ
  cases h : cmp i <;> simp [cmpWeight, h]

include hU hW in
/-- **The projection comparison.** Two runtimes on one register and initial state, equal at the
ports with `cmp i = false`, with the Kraus weight of their difference at a compared port at most
`4 w`: `√P₁ ≤ √P₀ + ∑ₙ √(4 μₙ)`, `μₙ` the weight `w` of the input of the `n`-th compared call
against the first runtime (`callWeight`). The other ports cost nothing. -/
theorem rpow_inv_two_evalDistMap_le_proj {γ : Type*} [MeasurableSpace γ]
    (hsame : ∀ i, cmp i = false → ∀ r, U i r = W i r)
    {w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    (hK : ∀ i, cmp i = true → ∀ σ, σ.PosSemidef →
      krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * w i σ)
    {A : QReg} (x : QuantumComp L spec X A) (ρ : SubState A) (f : (Σ u, X u) → γ) {s : Set γ}
    (hs : MeasurableSet s) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' n, (4 * callWeight I σ₀ (s₀ := s₀) cmp w x ρ n) ^ (2⁻¹ : ℝ) := by
  classical
  have key := rpow_inv_two_outcomeLawWith_le_graded I σ₀ hU hW (cls := fun i ↦ !cmp i)
    (κ := fun _ ↦ ()) (F := fun _ _ _ ↦ ()) (S := fun _ ↦ ∅)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun i hi r o d' j d _ ↦ by
      have hc : cmp i = false := by simpa using hi
      rw [hsame i hc r])
    () (fun _ _ _ ↦ ⟨rfl, rfl⟩) x ρ f hs
  have hcls : clsMass (D := D) (spec := spec) (fun i ↦ !cmp i) (fun _ ↦ ()) (fun _ ↦ ∅) =
      fun _ _ ↦ 0 := by
    funext i σ
    simp [clsMass, diagMass]
  have hz : (QuantumRuntime.mk D σ₀ s₀).totalWeight I
      (clsMass (fun i ↦ !cmp i) (fun _ ↦ ()) (fun _ ↦ ∅)) x (ρ.matrix ⊗ₖ σ₀.matrix) = 0 := by
    rw [hcls, totalWeight]
    exact tsum_eq_zero_iff.2 fun j ↦ queryWeight_zero_weight _ I x _ j
  rw [hz, ENNReal.zero_rpow_of_pos (by norm_num), add_zero] at key
  refine key.trans (add_le_add le_rfl (tsum_le_tsum fun n ↦ ?_))
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [callWeight, ← kindWeight_const_mul]
  exact kindWeight_mono_of_kind _ I _ (fun i hi σ hσ ↦ hK i (by simpa using hi) σ hσ) x
    (ρ.prod σ₀).posSemidef n

include hU hW in
/-- **The projection comparison, summed.** With at most `s` compared calls on every path,
`√P₁ ≤ √P₀ + √(s · 4 · M)`, `M` the weight `w` summed over all compared calls. -/
theorem rpow_inv_two_evalDistMap_le_proj_total {γ : Type*} [MeasurableSpace γ]
    (hsame : ∀ i, cmp i = false → ∀ r, U i r = W i r)
    {w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    (hK : ∀ i, cmp i = true → ∀ σ, σ.PosSemidef →
      krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * w i σ)
    {A : QReg} (x : QuantumComp L spec X A) {s : ℕ}
    (hx : IFreeM.IsChargeBound x (Sponge.portCharge fun i ↦ if cmp i then 1 else 0) s)
    (ρ : SubState A) (f : (Σ u, X u) → γ) {e : Set γ} (he : MeasurableSet e) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) +
        ((s : ℝ≥0∞) * (4 * (QuantumRuntime.mk D σ₀ s₀).totalWeight I (cmpWeight cmp w) x
          (ρ.matrix ⊗ₖ σ₀.matrix))) ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_le_proj I σ₀ hU hW hsame hK x ρ f he).trans
    (add_le_add le_rfl ?_)
  rw [portCharge_cmp] at hx
  have h := tsum_rpow_kindWeight_le (QuantumRuntime.mk D σ₀ s₀) I (fun i ↦ !cmp i)
    (w := w) x hx (ρ.matrix ⊗ₖ σ₀.matrix) 4
  rw [cmpWeight_eq] at h
  exact h

include hU hW in
/-- **Per-call cost.** With at most `s` compared calls on every path and weight at most `δ` at
each of them (summed over the paths), `√P₁ ≤ √P₀ + 2 s √δ`. -/
theorem rpow_inv_two_evalDistMap_le_proj_of_callWeight_le {γ : Type*} [MeasurableSpace γ]
    (hsame : ∀ i, cmp i = false → ∀ r, U i r = W i r)
    {w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    (hK : ∀ i, cmp i = true → ∀ σ, σ.PosSemidef →
      krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * w i σ)
    {A : QReg} (x : QuantumComp L spec X A) {s : ℕ}
    (hx : IFreeM.IsChargeBound x (Sponge.portCharge fun i ↦ if cmp i then 1 else 0) s)
    (ρ : SubState A) {δ : ℝ≥0∞} (hδ : ∀ n < s, callWeight I σ₀ (s₀ := s₀) cmp w x ρ n ≤ δ)
    (f : (Σ u, X u) → γ) {e : Set γ} (he : MeasurableSet e) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) +
        2 * s * δ ^ (2⁻¹ : ℝ) := by
  refine (rpow_inv_two_evalDistMap_le_proj I σ₀ hU hW hsame hK x ρ f he).trans
    (add_le_add le_rfl ?_)
  rw [portCharge_cmp] at hx
  simp only [callWeight] at hδ ⊢
  rw [tsum_rpow_kindWeight_eq_sum _ I _ x hx _ 4]
  calc ∑ n ∈ Finset.range s, (4 * kindWeight (QuantumRuntime.mk D σ₀ s₀) I (fun i ↦ !cmp i)
          w x (ρ.matrix ⊗ₖ σ₀.matrix) n) ^ (2⁻¹ : ℝ)
      ≤ ∑ _n ∈ Finset.range s, (4 * δ) ^ (2⁻¹ : ℝ) :=
        Finset.sum_le_sum fun n hn ↦ ENNReal.rpow_le_rpow
          (mul_le_mul_right (hδ n (Finset.mem_range.1 hn)) 4) (by norm_num)
    _ = 2 * s * δ ^ (2⁻¹ : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, rpow_inv_two_four_mul]
        ring

/-- A weight at most a fraction `δ` of the trace of every compared input bounds the weight of
every compared call by `δ`. -/
theorem callWeight_le_of_le_trace {w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    {δ : ℝ≥0∞} (hδ : ∀ i, cmp i = true → ∀ σ : Matrix (spec.In i × D) (spec.In i × D) ℂ,
      σ.PosSemidef → w i σ ≤ δ * ENNReal.ofReal σ.trace.re)
    {A : QReg} (x : QuantumComp L spec X A) (ρ : SubState A) (n : ℕ) :
    callWeight I σ₀ (s₀ := s₀) cmp w x ρ n ≤ δ := by
  have hρ := (ρ.prod σ₀).posSemidef
  calc callWeight I σ₀ (s₀ := s₀) cmp w x ρ n
      ≤ kindWeight (QuantumRuntime.mk D σ₀ s₀) I (fun i ↦ !cmp i)
          (fun _ σ ↦ δ * ENNReal.ofReal σ.trace.re) x (ρ.matrix ⊗ₖ σ₀.matrix) n :=
        kindWeight_mono_of_kind _ I _ (fun i hi σ hσ ↦ hδ i (by simpa using hi) σ hσ) x hρ n
    _ = δ * kindWeight (QuantumRuntime.mk D σ₀ s₀) I (fun i ↦ !cmp i)
          (fun _ σ ↦ ENNReal.ofReal σ.trace.re) x (ρ.matrix ⊗ₖ σ₀.matrix) n :=
        kindWeight_const_mul _ I _ δ x _ n
    _ ≤ δ * ENNReal.ofReal (ρ.matrix ⊗ₖ σ₀.matrix).trace.re :=
        mul_le_mul_right (kindWeight_le_ofReal_trace _ I _ (fun _ _ _ ↦ le_rfl) x hρ n) δ
    _ ≤ δ * 1 := mul_le_mul_right (ENNReal.ofReal_le_one.2 (ρ.prod σ₀).trace_re_le_one) δ
    _ = δ := mul_one δ

include hU hW in
/-- **Fraction of the trace.** If the weight of every compared input is at most a fraction `δ` of
its trace and there are at most `s` compared calls on every path, `√P₁ ≤ √P₀ + 2 s √δ`. -/
theorem rpow_inv_two_evalDistMap_le_proj_of_le_trace {γ : Type*} [MeasurableSpace γ]
    (hsame : ∀ i, cmp i = false → ∀ r, U i r = W i r)
    {w : ∀ i, Matrix (spec.In i × D) (spec.In i × D) ℂ → ℝ≥0∞}
    (hK : ∀ i, cmp i = true → ∀ σ, σ.PosSemidef →
      krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * w i σ)
    {δ : ℝ≥0∞} (hδ : ∀ i, cmp i = true → ∀ σ : Matrix (spec.In i × D) (spec.In i × D) ℂ,
      σ.PosSemidef → w i σ ≤ δ * ENNReal.ofReal σ.trace.re)
    {A : QReg} (x : QuantumComp L spec X A) {s : ℕ}
    (hx : IFreeM.IsChargeBound x (Sponge.portCharge fun i ↦ if cmp i then 1 else 0) s)
    (ρ : SubState A) (f : (Σ u, X u) → γ) {e : Set γ} (he : MeasurableSet e) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) +
        2 * s * δ ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_evalDistMap_le_proj_of_callWeight_le I σ₀ hU hW hsame hK x hx ρ
    (fun n _ ↦ callWeight_le_of_le_trace I σ₀ hδ x ρ n) f he

/-! ### The two instances of the Kraus hypothesis -/

include hU hW in
/-- **Agreement off the recorded subspace.** At a port where the two Kraus families agree on the
columns outside `bad`, the Kraus weight of the difference is at most `4 · diagMass bad`. -/
theorem krausWeight_sub_le_of_eqOn (i : spec.Port) (bad : Set (spec.In i × D))
    (hoff : ∀ r o j, j ∉ bad → U i r o j = W i r o j)
    {σ : Matrix (spec.In i × D) (spec.In i × D) ℂ} (hσ : σ.PosSemidef) :
    krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * diagMass bad σ :=
  tsum_ofReal_trace_conj_sub_le (U i) (W i)
    ((s₀ i).posSemidef_one_sub_sum_of_branch_eq_conj (hU i))
    ((s₁ i).posSemidef_one_sub_sum_of_branch_eq_conj (hW i)) bad hoff hσ

/-- **A uniform base inside the step.** At a port whose Kraus operators draw a uniform base `b`
(amplitude `c`, `c² = 1/|B|`), write it into the output (`tag`) and apply `K b` or `K' b`, agreeing
outside `bad b`, the Kraus weight of the difference is at most `4 · avg_b diagMass (bad b)`. -/
theorem krausWeight_sub_le_avg (i : spec.Port) {B : Type} [Fintype B] [Nonempty B]
    (K K' : B → spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (tag : spec.Out i × D → B) (hKt : ∀ b r o j, K b r o j ≠ 0 → tag o = b)
    (hK't : ∀ b r o j, K' b r o j ≠ 0 → tag o = b)
    (hK : ∀ b (T : Finset (spec.Result i)), (1 - ∑ r ∈ T, (K b r)ᴴ * K b r).PosSemidef)
    (hK' : ∀ b (T : Finset (spec.Result i)), (1 - ∑ r ∈ T, (K' b r)ᴴ * K' b r).PosSemidef)
    (bad : B → Set (spec.In i × D)) (hoff : ∀ b r o j, j ∉ bad b → K b r o j = K' b r o j)
    (c : ℝ) (hc : c ^ 2 = (Fintype.card B : ℝ)⁻¹)
    (hU : ∀ r, U i r = ∑ b, (c : ℂ) • K b r) (hW : ∀ r, W i r = ∑ b, (c : ℂ) • K' b r)
    {σ : Matrix (spec.In i × D) (spec.In i × D) ℂ} (hσ : σ.PosSemidef) :
    krausWeight (fun i r ↦ U i r - W i r) i σ ≤ 4 * avg fun b ↦ diagMass (bad b) σ := by
  simp only [krausWeight, hU, hW]
  exact tsum_ofReal_trace_conj_sub_le_avg K K' tag hKt hK't hK hK' bad hoff c hc hσ

/-- **The averaged counting.** If every basis state lies in the set `S b` for at most a fraction
`δ` of the bases `b`, the average over `b` of the diagonal mass of `S b` is at most `δ` times the
trace. -/
theorem avg_diagMass_le {B α : Type} [Fintype B] [Fintype α] (S : B → Set α) {δ : ℝ≥0∞}
    (hδ : ∀ a, avg (fun b ↦ flag (a ∈ S b)) ≤ δ) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) :
    avg (fun b ↦ diagMass (S b) σ) ≤ δ * ENNReal.ofReal σ.trace.re := by
  classical
  have hd : ∀ a, 0 ≤ (σ a a).re := fun a ↦ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  have hind : ∀ b, diagMass (S b) σ = ∑ a, flag (a ∈ S b) * ENNReal.ofReal (σ a a).re :=
    fun b ↦ Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : a ∈ S b <;> simp [h]
  have htr : ENNReal.ofReal σ.trace.re = ∑ a, ENNReal.ofReal (σ a a).re := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hd a]
    simp [Matrix.trace]
  simp only [hind]
  rw [avg, Finset.sum_comm, Finset.mul_sum, htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_left (hδ a) _

include hU hW in
/-- **A uniform base inside the compared steps.** Each compared step draws a uniform base `b`
(amplitude `c`, `c² = 1/|B|`), writes it into its output (`tag`) and applies `K i b` (first
runtime) or `K' i b` (second runtime), trace-nonincreasing for every `b` and agreeing on the columns
outside `bad i b`. If every basis state of a compared input is bad for at most a fraction `δ` of the
bases and there are at most `s` compared calls on every path, `√P₁ ≤ √P₀ + 2 s √δ`. -/
theorem rpow_inv_two_evalDistMap_le_proj_avg {γ : Type*} [MeasurableSpace γ]
    (hsame : ∀ i, cmp i = false → ∀ r, U i r = W i r) {B : Type} [Fintype B] [Nonempty B]
    (K K' : ∀ i, B → spec.Result i → Matrix (spec.Out i × D) (spec.In i × D) ℂ)
    (tag : ∀ i, spec.Out i × D → B)
    (hKt : ∀ i, cmp i = true → ∀ b r o j, K i b r o j ≠ 0 → tag i o = b)
    (hK't : ∀ i, cmp i = true → ∀ b r o j, K' i b r o j ≠ 0 → tag i o = b)
    (hK : ∀ i, cmp i = true → ∀ b (T : Finset (spec.Result i)),
      (1 - ∑ r ∈ T, (K i b r)ᴴ * K i b r).PosSemidef)
    (hK' : ∀ i, cmp i = true → ∀ b (T : Finset (spec.Result i)),
      (1 - ∑ r ∈ T, (K' i b r)ᴴ * K' i b r).PosSemidef)
    (bad : ∀ i, B → Set (spec.In i × D))
    (hoff : ∀ i, cmp i = true → ∀ b r o j, j ∉ bad i b → K i b r o j = K' i b r o j)
    (c : ℝ) (hc : c ^ 2 = (Fintype.card B : ℝ)⁻¹)
    (hUK : ∀ i, cmp i = true → ∀ r, U i r = ∑ b, (c : ℂ) • K i b r)
    (hWK : ∀ i, cmp i = true → ∀ r, W i r = ∑ b, (c : ℂ) • K' i b r)
    {δ : ℝ≥0∞} (hδ : ∀ i, cmp i = true → ∀ a, avg (fun b ↦ flag (a ∈ bad i b)) ≤ δ)
    {A : QReg} (x : QuantumComp L spec X A) {s : ℕ}
    (hx : IFreeM.IsChargeBound x (Sponge.portCharge fun i ↦ if cmp i then 1 else 0) s)
    (ρ : SubState A) (f : (Σ u, X u) → γ) {e : Set γ} (he : MeasurableSet e) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f e ^ (2⁻¹ : ℝ) +
        2 * s * δ ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_evalDistMap_le_proj_of_le_trace I σ₀ hU hW hsame
    (w := fun i σ ↦ avg fun b ↦ diagMass (bad i b) σ)
    (fun i hi _ hσ ↦ krausWeight_sub_le_avg i (K i) (K' i) (tag i) (hKt i hi) (hK't i hi)
      (hK i hi) (hK' i hi) (bad i) (hoff i hi) c hc (hUK i hi) (hWK i hi) hσ)
    (fun i hi _ hσ ↦ avg_diagMass_le (bad i) (hδ i hi) hσ) x hx ρ f he

end compare

/-! ## The game: the signing ports compared -/

section game

open Compare

variable {I : Type} {R : I → QReg} {D : QReg}
  {s₀ s₁ : ∀ i, SubInstrument ((spec R).In i × D) ((spec R).Out i × D) ((spec R).Result i)}
  {K₀ K₁ : ∀ i, (spec R).Result i → Matrix ((spec R).Out i × D) ((spec R).In i × D) ℂ}
  (σ₀ : SubState D)
  (h₀ : ∀ i r, (s₀ i).branch r = MatrixMap.conj (K₀ i r))
  (h₁ : ∀ i r, (s₁ i).branch r = MatrixMap.conj (K₁ i r))
  {w : ∀ i, Matrix ((spec R).In i × D) ((spec R).In i × D) ℂ → ℝ≥0∞}

/-- The signing calls are the calls of the classical ports. -/
theorem charge_signing_eq :
    (charge signing : (A : QReg) → QuantumComp.Cmd .instruments (spec R) A → ℕ) =
      Sponge.portCharge fun i ↦ if cls i then 1 else 0 := by
  funext A c
  cases c with
  | prim o => rfl
  | query i E e => cases i <;> rfl

theorem isChargeBound_logged {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) (pk : PK) :
    IFreeM.IsChargeBound (logged (a pk)) (Sponge.portCharge fun i ↦ if cls i then 1 else 0) s := by
  rw [← charge_signing_eq]
  exact charge_logSigns _ [] (ha pk).2

include h₀ h₁ in
/-- **The game comparison.** Two runtimes of the game interface on one register and initial
state, equal at the direct (quantum) ports, with Kraus difference weight at most `4 w` at the
signing ports. For an adversary with at most `s` signing requests and every event `E` of the
logged output, `√P₁ ≤ √P₀ + √(s · 4 · M)`, `M` the weight `w` summed over the signing calls
against the first runtime. The `q` direct calls cost nothing. -/
theorem sqrt_evalDist₂_le_proj [MeasurableSpace Output]
    (hsame : ∀ i r, K₀ (.direct i) r = K₁ (.direct i) r)
    (hK : ∀ m σ, σ.PosSemidef →
      krausWeight (fun i r ↦ K₀ i r - K₁ i r) (.sign m) σ ≤ 4 * w (.sign m) σ)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) (pk : PK) {E : Set Output}
    (hE : MeasurableSet E) :
    (QuantumRuntime.mk D σ₀ s₁).evalDist₂ .instruments (logged (a pk)) (SubState.basis ()) E ^
        (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDist₂ .instruments (logged (a pk)) (SubState.basis ()) E ^
          (2⁻¹ : ℝ) +
        ((s : ℝ≥0∞) * (4 * (QuantumRuntime.mk D σ₀ s₀).totalWeight .instruments
          (cmpWeight cls w) (logged (a pk))
          ((SubState.basis (A := QuantumGame.U) ()).matrix ⊗ₖ σ₀.matrix))) ^ (2⁻¹ : ℝ) := by
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap, QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact rpow_inv_two_evalDistMap_le_proj_total .instruments σ₀ h₀ h₁ (cmp := cls)
    (fun i hi r ↦ by
      cases i with
      | direct i => exact hsame i r
      | sign m => simp [cls] at hi)
    (fun i hi σ hσ ↦ by
      cases i with
      | direct i => simp [cls] at hi
      | sign m => exact hK m σ hσ)
    (logged (a pk)) (isChargeBound_logged ha pk) (SubState.basis ()) _ hE

include h₀ h₁ in
/-- **The game comparison, fraction of the trace.** If moreover `w` is at most a fraction `δ` of
the trace of every signing input, `√P₁ ≤ √P₀ + 2 s √δ`. -/
theorem sqrt_evalDist₂_le_proj_of_le_trace [MeasurableSpace Output]
    (hsame : ∀ i r, K₀ (.direct i) r = K₁ (.direct i) r)
    (hK : ∀ m σ, σ.PosSemidef →
      krausWeight (fun i r ↦ K₀ i r - K₁ i r) (.sign m) σ ≤ 4 * w (.sign m) σ)
    {δ : ℝ≥0∞} (hδ : ∀ m (σ : Matrix ((spec R).In (.sign m) × D) ((spec R).In (.sign m) × D) ℂ),
      σ.PosSemidef → w (.sign m) σ ≤ δ * ENNReal.ofReal σ.trace.re)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) (pk : PK) {E : Set Output}
    (hE : MeasurableSet E) :
    (QuantumRuntime.mk D σ₀ s₁).evalDist₂ .instruments (logged (a pk)) (SubState.basis ()) E ^
        (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDist₂ .instruments (logged (a pk)) (SubState.basis ()) E ^
          (2⁻¹ : ℝ) + 2 * s * δ ^ (2⁻¹ : ℝ) := by
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap, QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact rpow_inv_two_evalDistMap_le_proj_of_le_trace .instruments σ₀ h₀ h₁ (cmp := cls)
    (fun i hi r ↦ by
      cases i with
      | direct i => exact hsame i r
      | sign m => simp [cls] at hi)
    (fun i hi σ hσ ↦ by
      cases i with
      | direct i => simp [cls] at hi
      | sign m => exact hK m σ hσ)
    (fun i hi σ hσ ↦ by
      cases i with
      | direct i => simp [cls] at hi
      | sign m => exact hδ m σ hσ)
    (logged (a pk)) (isChargeBound_logged ha pk) (SubState.basis ()) _ hE

end game

/-! ## Averaging over a hidden parameter -/

/-- **The comparison averaged.** If for every hidden `t` (a base table, an honest table)
`√P₁ t ≤ √P₀ t + √(s · 4 · M t)`, then `√(E P₁) ≤ √(E P₀) + √(s · 4 · E M)`: the masses are
averaged before the square root. -/
theorem avg_sqrt_le_proj {Θ : Type} [Fintype Θ] [Nonempty Θ] (P₁ P₀ M : Θ → ℝ≥0∞) (s : ℕ)
    (h : ∀ t, P₁ t ^ (2⁻¹ : ℝ) ≤ P₀ t ^ (2⁻¹ : ℝ) + ((s : ℝ≥0∞) * (4 * M t)) ^ (2⁻¹ : ℝ)) :
    avg P₁ ^ (2⁻¹ : ℝ) ≤ avg P₀ ^ (2⁻¹ : ℝ) + ((s : ℝ≥0∞) * (4 * avg M)) ^ (2⁻¹ : ℝ) := by
  have h2 := Compare.avg_two P₁ P₀ (fun t ↦ (s : ℝ≥0∞) * (4 * M t)) h
  rwa [avg_mul, avg_mul] at h2

/-! ## Basis-deterministic classical steps -/

section classical

variable {J O α : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [DecidableEq α]

/-- **A classical step.** The Kraus operator at outcome `r` of the step that reads the basis state
`j`, reports `out j` and moves to `g j`. -/
def detKraus (out : J → α) (g : J → O) (r : α) : Matrix O J ℂ :=
  fun o j ↦ if out j = r ∧ g j = o then 1 else 0

/-- Pointwise agreement of the outcome and the next state is agreement of the column. -/
theorem detKraus_apply_eq {out out' : J → α} {g g' : J → O} {j : J} (ho : out j = out' j)
    (hg : g j = g' j) (r : α) (o : O) : detKraus out g r o j = detKraus out' g' r o j := by
  simp only [detKraus, ho, hg]

variable {out : J → α} {g : J → O}

/-- With `g` injective on every outcome, the Kraus operator at `r` is a partial isometry onto the
basis states with outcome `r`. -/
theorem conjTranspose_detKraus_mul (hg : ∀ a b, out a = out b → g a = g b → a = b) (r : α) :
    (detKraus out g r)ᴴ * detKraus out g r =
      diagonal fun j ↦ if out j = r then 1 else 0 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, detKraus, diagonal_apply]
  by_cases ha : out a = r
  · rw [Finset.sum_eq_single (g a) (fun o _ ho ↦ by simp [Ne.symm ho]) (by simp)]
    by_cases hab : a = b
    · subst hab
      simp [ha]
    · have hb : ¬(out b = r ∧ g b = g a) := fun h ↦ hab (hg a b (ha.trans h.1.symm) h.2.symm)
      simp [ha, hb, hab]
  · have hab : ¬(a = b ∧ out a = r) := fun h ↦ ha h.2
    rw [Finset.sum_eq_zero fun o _ ↦ by simp [ha]]
    by_cases e : a = b
    · subst e; simp [ha]
    · simp [e]

theorem posSemidef_one_sub_sum_detKraus (hg : ∀ a b, out a = out b → g a = g b → a = b)
    (T : Finset α) : (1 - ∑ r ∈ T, (detKraus out g r)ᴴ * detKraus out g r).PosSemidef := by
  classical
  have h : 1 - ∑ r ∈ T, (detKraus out g r)ᴴ * detKraus out g r =
      diagonal fun j ↦ if out j ∈ T then 0 else 1 := by
    ext a b
    rw [Matrix.sub_apply, Matrix.sum_apply]
    simp only [conjTranspose_detKraus_mul hg, diagonal_apply, Matrix.one_apply]
    by_cases e : a = b
    · subst e
      simp only [↓reduceIte, Finset.sum_ite_eq]
      by_cases hj : out a ∈ T <;> simp [hj]
    · simp [e]
  rw [h]
  refine PosSemidef.diagonal fun j ↦ ?_
  by_cases hj : out j ∈ T <;> simp [hj]

/-- **The subinstrument of a classical step**, for `g` injective on every outcome. -/
noncomputable def detStep (out : J → α) (g : J → O)
    (hg : ∀ a b, out a = out b → g a = g b → a = b) : SubInstrument J O α :=
  SubInstrument.ofIsTNISum (fun r ↦ MatrixMap.conj (detKraus out g r))
    (fun _ ↦ MatrixMap.isCP_conj _) fun T ↦ by
      rw [← Finset.sum_coe_sort T]
      refine MatrixMap.isTNI_sum_conj_iff.mpr ?_
      rw [Finset.sum_coe_sort T (fun r ↦ (detKraus out g r)ᴴ * detKraus out g r)]
      exact posSemidef_one_sub_sum_detKraus hg T

theorem branch_detStep (hg : ∀ a b, out a = out b → g a = g b → a = b) (r : α) :
    (detStep out g hg).branch r = MatrixMap.conj (detKraus out g r) :=
  rfl

end classical


/-! ## Stopped reads off the records -/

section stopped

variable {C Y : Type}

/-- **The recorded subspace** of a stopped read: the basis states `p` (port input and database)
whose scanned cells `cells p` meet the records `recs p.2` of the database. -/
def recordBad {Jp Db : Type} (cells : Jp × Db → List C) (recs : Db → Set C) : Set (Jp × Db) :=
  {p | ∃ c ∈ cells p, c ∈ recs p.2}

/-- **Port agreement on the unrecorded subspace.** Two read rules agreeing on the cells outside the
records give equal stopped reads outside the recorded subspace. -/
theorem grindR_eq_of_not_mem_recordBad {Jp Db : Type} (hit : Y → Bool)
    (cells : Jp × Db → List C) (recs : Db → Set C) {read read' : Db → C → Y}
    (hr : ∀ d c, c ∉ recs d → read d c = read' d c) {p : Jp × Db}
    (hp : p ∉ recordBad cells recs) :
    grindR hit (read p.2) (cells p) = grindR hit (read' p.2) (cells p) :=
  grindR_congr hit fun c hc ↦ hr p.2 c fun h ↦ hp ⟨c, hc, h⟩

end stopped

end leanSphincs.QuantumGame.Stopped
