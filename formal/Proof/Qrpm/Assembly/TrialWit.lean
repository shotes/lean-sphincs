module

public import Proof.Qrpm.Assembly.TrialRecord
public import Proof.Qrpm.Assembly.TrialLaw

@[expose] public section

/-!
# The witness misses of the `k` and `k'` reads

After a fresh read of `k` (resp. `k'`) at `x` with outcome `r`, the mass on which the compressed
database does not record the answer `r.1` at `x` is, summed over all outcomes, at most
`2 |Z|⁻¹` of the weight (`miss_qK`, `miss_qK'`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

open scoped Classical in
/-- The weight a compressed record of `z` leaves off `z`. -/
theorem setW_miss_le {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] (z : Y) :
    setW {o : Option Y | o ≠ some z} (some z) ≤ 2 * (Fintype.card Y : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hamp : Complex.normSq (cellAmp Y) = (Fintype.card Y : ℝ)⁻¹ := by
    rw [cellAmp, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hN.le]
  rw [setW, Fintype.sum_option, ite_eq_left (by simp), cellCompress_none_some, hamp]
  refine (add_le_add_right (Finset.sum_le_sum (g := fun _ : Y ↦ ((Fintype.card Y : ℝ)⁻¹) ^ 2)
    fun i _ ↦ ?_) _).trans (le_of_eq ?_)
  · split_ifs with h
    · have hi : i ≠ z := fun he ↦ h (by rw [he])
      rw [cellCompress_some_some, ite_eq_right hi, zero_sub, Complex.normSq_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.normSq_ofReal, sq]
    · positivity
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg}

local notation "St" => Live.State X Z S M

section generic

variable {X₁ Z₁ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype Z₁] [DecidableEq Z₁]
  [AddCommGroup X₁] [AddCommGroup Z₁] [Nonempty X₁] [Nonempty Z₁]

/-- **The mass of a set after one outcome of a fresh read**, from its weighted Gram operator. -/
theorem diag_qpost_set (c : HwRead X₁ Z₁ (Finset S × M)) {V : Type} (res : V → (Finset S × M) → c.Result)
    (K : V → (Finset S × M) → Matrix (Live.State X₁ Z₁ S M) (Live.State X₁ Z₁ S M) ℂ)
    (hstep : ∀ v m, hwReadKraus c (res v m) = (1 : Matrix Unit Unit ℂ) ⊗ₖ K v m) (f : Set (Live.State X₁ Z₁ S M))
    (Q : V → Set (Live.State X₁ Z₁ S M))
    (κ : V → ℝ) (hκ : ∀ v, 0 ≤ κ v)
    (hG : ∀ v m, (K v m * setProj f)ᴴ * setProj (Q v) * (K v m * setProj f) =
      (κ v : ℂ) • setProj {s | s ∈ f ∧ s.2.2 = m})
    {σ : SubState (A × Live.State X₁ Z₁ S M)} (hσ : QuerySupportedOn Prod.snd f σ.matrix) (v : V)
    (m : Finset S × M) :
    diagMass {a | a.2 ∈ Q v} (qpost m₀ c σ (res v m)).matrix =
      ENNReal.ofReal (κ v) * diagMass {a | a.2 ∈ f ∧ a.2.2.2 = m} σ.matrix := by
  let d := queryEquivIn (rsplit c A) (Live.State X₁ Z₁ S M)
  let σ' : Matrix ((Unit × Live.State X₁ Z₁ S M) × A) ((Unit × Live.State X₁ Z₁ S M) × A) ℂ :=
    (SubInstrument.relabel d).branch () σ.matrix
  have hpos : σ'.PosSemidef := (SubInstrument.relabel d).posSemidef_branch_apply () σ.posSemidef
  have hs : QuerySupportedOn Prod.fst {a : Unit × Live.State X₁ Z₁ S M | a.2 ∈ f} σ' := by
    refine (hσ.branch_relabel d).imp fun a ha ↦ ?_
    obtain ⟨w, rfl⟩ := d.surjective a
    rw [Function.comp_apply, Equiv.symm_apply_apply] at ha
    exact ha
  have hb : diagMass {a | a.2 ∈ Q v} (qpost m₀ c σ (res v m)).matrix =
      diagMass {a : (Unit × Live.State X₁ Z₁ S M) × A | a.1 ∈ {b : Unit × Live.State X₁ Z₁ S M | b.2 ∈ Q v}}
        ((MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ K v m)).amplify A σ') := by
    rw [qpost_matrix, ← hstep]
    exact diag_relabel (queryEquivOut Unit (Live.State X₁ Z₁ S M) A) {a | a.2 ∈ Q v} _
  have hL : ((1 : Matrix Unit Unit ℂ) ⊗ₖ K v m * setProj {a : Unit × Live.State X₁ Z₁ S M | a.2 ∈ f})ᴴ *
      setProj {b : Unit × Live.State X₁ Z₁ S M | b.2 ∈ Q v} *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ K v m * setProj {a : Unit × Live.State X₁ Z₁ S M | a.2 ∈ f}) =
      (κ v : ℂ) • setProj {a : Unit × Live.State X₁ Z₁ S M | a.2 ∈ {s | s ∈ f ∧ s.2.2 = m}} := by
    rw [unit_proj, unit_proj, unit_proj, ← mul_kronecker_mul, conjTranspose_kronecker,
      ← mul_kronecker_mul, ← mul_kronecker_mul, hG, kronecker_smul]
    simp only [Matrix.mul_one, conjTranspose_one]
  have ht := Stopped.trace_kron_one_mul_amplify_conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ K v m)
    (setProj {b : Unit × Live.State X₁ Z₁ S M | b.2 ∈ Q v}) (fixes _ hs)
  rw [hL, smul_kronecker, Matrix.smul_mul, trace_smul, smul_eq_mul] at ht
  rw [hb, ← ofReal_trace_setProj_mul _ (posSemidef_amplify_conj _ hpos), setProj_fst, ht,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul (hκ v), ← setProj_fst,
    ofReal_trace_setProj_mul _ hpos]
  congr 1
  have he := diag_relabel d.symm {a : A × Live.State X₁ Z₁ S M | a.2 ∈ f ∧ a.2.2.2 = m} σ'
  have hσ' : (SubInstrument.relabel d.symm).branch () σ' = σ.matrix := by
    ext a b
    simp only [σ', SubInstrument.relabel_branch_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [hσ'] at he
  rw [he]
  rfl

end generic

variable [Nonempty Z]

/-- **The `k` witness miss.** Over all outcomes of a fresh `k` read, the mass on which `k` does
not record the answer is at most `2 |Z|⁻¹` of the weight. -/
theorem miss_qK (x : X) {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh false x t} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ {t : St | t.1.2.1 x ≠ r.1}} (qK m₀ x σ r).matrix ≤
      2 * (Fintype.card Z : ℝ≥0∞)⁻¹ * wt σ := by
  have h0 (w : Finset S × M) :
      diagMass {a | a.2 ∈ {t : St | t.1.2.1 x ≠ (none : Option Z)}} (qK m₀ x σ (none, w)).matrix = 0 := by
    rw [show (qK m₀ x σ (none, w)).matrix = 0 from none_readK m₀ w hσ, diagMass_zero]
  have h1 (z : Z) (w : Finset S × M) :
      diagMass {a | a.2 ∈ {t : St | t.1.2.1 x ≠ some z}} (qK m₀ x σ (some z, w)).matrix =
        ENNReal.ofReal ((Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z)) *
          diagMass {a | a.2 ∈ {t | Fresh false x t} ∧ a.2.2.2 = w} σ.matrix :=
    diag_qpost_set m₀ (liftRead (.readK x keepR)) (fun z m ↦ (some z, m))
      (fun z m ↦ Live.step false x (fun m o ↦ (m.1, keepR m.2 o)) (some z, m)) (fun _ _ ↦ rfl)
      {t | Fresh false x t} (fun z ↦ {t : St | t.1.2.1 x ∈ {o : Option Z | o ≠ some z}})
      (fun z ↦ (Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z))
      (fun z ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (setW_nonneg _ _))
      (fun z m ↦ by
        rw [gramK_set x _ z m]
        exact congrArg₂ (· • ·)
          (by rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast])
          (congrArg setProj (Set.ext fun _ ↦ Iff.rfl))) hσ z w
  have hc (z : Z) : ENNReal.ofReal ((Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
    have hN : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (setW_miss_le z)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have h2 (z : Z) : ∑ w, diagMass {a | a.2 ∈ {t : St | t.1.2.1 x ≠ some z}} (qK m₀ x σ (some z, w)).matrix ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹ * wt σ) := by
    simp only [h1]
    rw [← Finset.mul_sum, show (∑ w, diagMass {a : A × St | a.2 ∈ {t | Fresh false x t} ∧ a.2.2.2 = w}
      σ.matrix) = diagMass {a : A × St | a.2 ∈ {t | Fresh false x t}} σ.matrix from
      sum_diag_mem {a : A × St | a.2 ∈ {t | Fresh false x t}} (fun a : A × St ↦ a.2.2.2) σ.matrix]
    have hw : diagMass {a : A × St | a.2 ∈ {t | Fresh false x t}} σ.matrix ≤ wt σ :=
      diagMass_le (σ := σ.matrix) _ σ.posSemidef
    exact (mul_le_mul' (hc z) hw).trans (le_of_eq (by ring))
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  exact (Finset.sum_le_sum fun z _ ↦ h2 z).trans (le_of_eq (sum_inv_card _))

/-- **The `k'` witness miss.** -/
theorem miss_qK' (x : X) {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh true x t} σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ {t : St | t.1.2.2 x ≠ r.1}} (qK' m₀ x σ r).matrix ≤
      2 * (Fintype.card Z : ℝ≥0∞)⁻¹ * wt σ := by
  have h0 (w : Finset S × M) :
      diagMass {a | a.2 ∈ {t : St | t.1.2.2 x ≠ (none : Option Z)}} (qK' m₀ x σ (none, w)).matrix = 0 := by
    rw [show (qK' m₀ x σ (none, w)).matrix = 0 from none_readK' m₀ w hσ, diagMass_zero]
  have h1 (z : Z) (w : Finset S × M) :
      diagMass {a | a.2 ∈ {t : St | t.1.2.2 x ≠ some z}} (qK' m₀ x σ (some z, w)).matrix =
        ENNReal.ofReal ((Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z)) *
          diagMass {a | a.2 ∈ {t | Fresh true x t} ∧ a.2.2.2 = w} σ.matrix :=
    diag_qpost_set m₀ (liftRead (.readK' x keepR)) (fun z m ↦ (some z, m))
      (fun z m ↦ Live.step true x (fun m o ↦ (m.1, keepR m.2 o)) (some z, m)) (fun _ _ ↦ rfl)
      {t | Fresh true x t} (fun z ↦ {t : St | t.1.2.2 x ∈ {o : Option Z | o ≠ some z}})
      (fun z ↦ (Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z))
      (fun z ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (setW_nonneg _ _))
      (fun z m ↦ by
        rw [gramK'_set x _ z m]
        exact congrArg₂ (· • ·)
          (by rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast])
          (congrArg setProj (Set.ext fun _ ↦ Iff.rfl))) hσ z w
  have hc (z : Z) : ENNReal.ofReal ((Fintype.card Z : ℝ)⁻¹ * setW {o : Option Z | o ≠ some z} (some z)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) := by
    have hN : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (setW_miss_le z)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have h2 (z : Z) : ∑ w, diagMass {a | a.2 ∈ {t : St | t.1.2.2 x ≠ some z}} (qK' m₀ x σ (some z, w)).matrix ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹ * wt σ) := by
    simp only [h1]
    rw [← Finset.mul_sum, show (∑ w, diagMass {a : A × St | a.2 ∈ {t | Fresh true x t} ∧ a.2.2.2 = w}
      σ.matrix) = diagMass {a : A × St | a.2 ∈ {t | Fresh true x t}} σ.matrix from
      sum_diag_mem {a : A × St | a.2 ∈ {t | Fresh true x t}} (fun a : A × St ↦ a.2.2.2) σ.matrix]
    have hw : diagMass {a : A × St | a.2 ∈ {t | Fresh true x t}} σ.matrix ≤ wt σ :=
      diagMass_le (σ := σ.matrix) _ σ.posSemidef
    exact (mul_le_mul' (hc z) hw).trans (le_of_eq (by ring))
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  exact (Finset.sum_le_sum fun z _ ↦ h2 z).trans (le_of_eq (sum_inv_card _))

end leanSphincs.QuantumGame.Qrpm.Trial
