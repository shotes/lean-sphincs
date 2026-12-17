module

public import Proof.Quantum.Stopped.RecordFresh
public import Proof.Quantum.StaticWave.Project

@[expose] public section

/-!
# Aggregated trace bound for a masked family of fresh reads

A family of Kraus operators `T z m` (outcome `m` of a read at position `z`) acts on a register `A`
with an arbitrary entangled workspace `E`. On the fresh states `f` the read is an exact uniform
draw (`hG`: the Gram operator of `T z m` on `f` is `|Z|⁻¹` times the projector on the fresh states
with memory `m`), and `T z m` never moves a basis state into or out of the bad set `bad z` (`hb`).

* `diagMass_bad_amplify`: **exact per-outcome bad weight**; after outcome `(z, m)` the bad mass is
  `|Z|⁻¹` times the mass, before the read, of the fresh states with memory `m` already in `bad z`.
* `ofReal_trace_amplify`: the outcome `(z, m)` has weight `|Z|⁻¹` times the fresh mass of memory
  `m`.
* `mask_bound`: **aggregated bound**; if every fresh basis state carrying mass lies in at most `n`
  of the bad sets, the total bad mass over all outcomes is at most `n |Z|⁻¹ tr ρ`.
-/

open Matrix
open scoped Classical Kronecker ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrpm.Live

open _root_.Quantum _root_.Quantum.Xmss.Hybrid

section proj

variable {A : Type} [Fintype A] [DecidableEq A]

theorem setProj_mul_setProj (S S' : Set A) : setProj S * setProj S' = setProj (S ∩ S') := by
  rw [setProj, setProj, setProj, diagonal_mul_diagonal]
  congr 1
  funext a
  by_cases h : a ∈ S <;> by_cases h' : a ∈ S' <;> simp [h, h']

/-- The projector on a set of the first factor, framed by a workspace. -/
theorem setProj_fst {E : Type} [Fintype E] [DecidableEq E] (S : Set A) :
    setProj {a : A × E | a.1 ∈ S} = setProj S ⊗ₖ (1 : Matrix E E ℂ) := by
  ext ⟨a, e⟩ ⟨a', e'⟩
  by_cases ha : a = a'
  · subst ha
    by_cases he : e = e'
    · subst he
      by_cases hS : a ∈ S <;> simp [setProj, hS]
    · simp [setProj, he]
  · simp [setProj, ha]

/-- An operator that never moves a basis state into or out of `S` commutes with its projector. -/
theorem setProj_mul_comm_of_preserve {T : Matrix A A ℂ} {S : Set A}
    (h : ∀ a' a, T a' a ≠ 0 → (a' ∈ S ↔ a ∈ S)) : setProj S * T = T * setProj S := by
  ext a' a
  rw [setProj, diagonal_mul, mul_diagonal]
  by_cases hT : T a' a = 0
  · simp [hT]
  · by_cases ha : a ∈ S
    · simp [ha, (h a' a hT).2 ha]
    · simp [ha, mt (h a' a hT).1 ha]

/-- The Gram operator of `G` weighted by a projector commuting with `G`. -/
theorem conjTranspose_mul_setProj_mul {G : Matrix A A ℂ} {S : Set A}
    (h : setProj S * G = G * setProj S) :
    Gᴴ * setProj S * G = setProj S * (Gᴴ * G) * setProj S := by
  have h' : Gᴴ * setProj S = setProj S * Gᴴ := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_setProj] at this
  calc Gᴴ * setProj S * G = Gᴴ * (setProj S * setProj S) * G := by rw [setProj_mul_self]
    _ = Gᴴ * setProj S * (setProj S * G) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h', h]; simp only [Matrix.mul_assoc]

end proj

theorem ofReal_re_inv_mul {N : ℕ} (hN : 0 < N) (x : ℂ) :
    ENNReal.ofReal ((N : ℂ)⁻¹ * x).re = (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal x.re := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hN), ENNReal.ofReal_natCast]

section mask

variable {A E Z M : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] [Nonempty Z]
  {T : Z → M → Matrix A A ℂ} {f : Set A} {mem : A → M} {bad : Z → Set A}
  {ρ : Matrix (A × E) (A × E) ℂ}

/-- **Exact bad trace of one outcome, with a workspace.** -/
theorem trace_bad_amplify (hf : (MatrixMap.conj (setProj f)).amplify E ρ = ρ) (z : Z) (m : M)
    (hG : (T z m * setProj f)ᴴ * (T z m * setProj f) =
      (Fintype.card Z : ℂ)⁻¹ • setProj {a | a ∈ f ∧ mem a = m})
    (hb : ∀ a' a, T z m a' a ≠ 0 → (a' ∈ bad z ↔ a ∈ bad z)) :
    ((setProj (bad z) ⊗ₖ (1 : Matrix E E ℂ)) * (MatrixMap.conj (T z m)).amplify E ρ).trace =
      (Fintype.card Z : ℂ)⁻¹ *
        ((setProj {a | a ∈ f ∧ mem a = m ∧ a ∈ bad z} ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace := by
  have hPG : setProj (bad z) * (T z m * setProj f) = T z m * setProj f * setProj (bad z) := by
    rw [← Matrix.mul_assoc, setProj_mul_comm_of_preserve hb, Matrix.mul_assoc,
      Matrix.mul_assoc, setProj_mul_setProj, setProj_mul_setProj, Set.inter_comm]
  have hS : bad z ∩ {a | a ∈ f ∧ mem a = m} ∩ bad z = {a | a ∈ f ∧ mem a = m ∧ a ∈ bad z} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [Stopped.trace_kron_one_mul_amplify_conj _ _ hf, conjTranspose_mul_setProj_mul hPG, hG,
    Matrix.mul_smul, Matrix.smul_mul, setProj_mul_setProj, setProj_mul_setProj, hS,
    smul_kronecker, Matrix.smul_mul, trace_smul, smul_eq_mul]

theorem posSemidef_amplify_conj (K : Matrix A A ℂ) (hρ : ρ.PosSemidef) :
    ((MatrixMap.conj K).amplify E ρ).PosSemidef := by
  rw [MatrixMap.amplify_conj, MatrixMap.conj_apply]
  exact hρ.mul_mul_conjTranspose_same _

/-- **Exact per-outcome bad mass for a fresh read**: after outcome `(z, m)` the mass of `bad z` is
`|Z|⁻¹` times the mass, before the read, of the fresh states with memory `m` in `bad z`. -/
theorem diagMass_bad_amplify (hρ : ρ.PosSemidef)
    (hf : (MatrixMap.conj (setProj f)).amplify E ρ = ρ) (z : Z) (m : M)
    (hG : (T z m * setProj f)ᴴ * (T z m * setProj f) =
      (Fintype.card Z : ℂ)⁻¹ • setProj {a | a ∈ f ∧ mem a = m})
    (hb : ∀ a' a, T z m a' a ≠ 0 → (a' ∈ bad z ↔ a ∈ bad z)) :
    diagMass {a : A × E | a.1 ∈ bad z} ((MatrixMap.conj (T z m)).amplify E ρ) =
      (Fintype.card Z : ℝ≥0∞)⁻¹ *
        diagMass {a : A × E | a.1 ∈ f ∧ mem a.1 = m ∧ a.1 ∈ bad z} ρ := by
  have e2 : setProj {a : A × E | a.1 ∈ f ∧ mem a.1 = m ∧ a.1 ∈ bad z} =
      setProj {a | a ∈ f ∧ mem a = m ∧ a ∈ bad z} ⊗ₖ (1 : Matrix E E ℂ) :=
    setProj_fst {a | a ∈ f ∧ mem a = m ∧ a ∈ bad z}
  rw [← ofReal_trace_setProj_mul _ (posSemidef_amplify_conj _ hρ), ← ofReal_trace_setProj_mul _ hρ,
    setProj_fst, e2, trace_bad_amplify hf z m hG hb, ofReal_re_inv_mul Fintype.card_pos]

/-- **Exact weight of one outcome of a fresh read**: `|Z|⁻¹` times the fresh mass of memory `m`. -/
theorem ofReal_trace_amplify (hρ : ρ.PosSemidef)
    (hf : (MatrixMap.conj (setProj f)).amplify E ρ = ρ) (z : Z) (m : M)
    (hG : (T z m * setProj f)ᴴ * (T z m * setProj f) =
      (Fintype.card Z : ℂ)⁻¹ • setProj {a | a ∈ f ∧ mem a = m}) :
    ENNReal.ofReal ((MatrixMap.conj (T z m)).amplify E ρ).trace.re =
      (Fintype.card Z : ℝ≥0∞)⁻¹ * diagMass {a : A × E | a.1 ∈ f ∧ mem a.1 = m} ρ := by
  have e2 : setProj {a : A × E | a.1 ∈ f ∧ mem a.1 = m} =
      setProj {a | a ∈ f ∧ mem a = m} ⊗ₖ (1 : Matrix E E ℂ) := setProj_fst {a | a ∈ f ∧ mem a = m}
  have h := Stopped.trace_kron_one_mul_amplify_conj (T z m) (1 : Matrix A A ℂ) hf
  rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one, hG, smul_kronecker, Matrix.smul_mul,
    trace_smul, smul_eq_mul] at h
  rw [h, ofReal_re_inv_mul Fintype.card_pos, ← ofReal_trace_setProj_mul _ hρ, e2]

/-- **Aggregated masked trace bound.** If every fresh basis state carrying diagonal mass lies in at
most `n` of the bad sets `bad z`, the bad mass summed over all outcomes `(z, m)` of the fresh reads
is at most `n |Z|⁻¹ tr ρ`, whatever the entanglement with the workspace `E`. -/
theorem mask_bound (hρ : ρ.PosSemidef) (hf : (MatrixMap.conj (setProj f)).amplify E ρ = ρ)
    (hG : ∀ z m, (T z m * setProj f)ᴴ * (T z m * setProj f) =
      (Fintype.card Z : ℂ)⁻¹ • setProj {a | a ∈ f ∧ mem a = m})
    (hb : ∀ z m a' a, T z m a' a ≠ 0 → (a' ∈ bad z ↔ a ∈ bad z)) (n : ℕ)
    (hn : ∀ a, a ∈ f → (∃ e, ρ (a, e) (a, e) ≠ 0) →
      (Finset.univ.filter (fun z ↦ a ∈ bad z)).card ≤ n) :
    ∑ z, ∑ m, diagMass {a : A × E | a.1 ∈ bad z} ((MatrixMap.conj (T z m)).amplify E ρ) ≤
      (n : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.trace.re := by
  have hpt : ∀ a : A × E, ∑ z, ∑ m,
      {x : A × E | x.1 ∈ f ∧ mem x.1 = m ∧ x.1 ∈ bad z}.indicator
        (fun a ↦ ENNReal.ofReal (ρ a a).re) a ≤ n * ENNReal.ofReal (ρ a a).re := by
    rintro ⟨a, e⟩
    have hm : ∀ z, ∑ m, {x : A × E | x.1 ∈ f ∧ mem x.1 = m ∧ x.1 ∈ bad z}.indicator
        (fun a ↦ ENNReal.ofReal (ρ a a).re) (a, e) =
        if a ∈ f ∧ a ∈ bad z then ENNReal.ofReal (ρ (a, e) (a, e)).re else 0 := by
      intro z
      rw [Finset.sum_eq_single (mem a)]
      · by_cases h : a ∈ f ∧ a ∈ bad z
        · simp [h]
        · have hx : (a, e) ∉ {x : A × E | x.1 ∈ f ∧ mem x.1 = mem a ∧ x.1 ∈ bad z} :=
            fun hx ↦ h ⟨hx.1, hx.2.2⟩
          simp only [Set.indicator_of_notMem hx, h, ite_false]
      · intro m _ hm'
        have hx : (a, e) ∉ {x : A × E | x.1 ∈ f ∧ mem x.1 = m ∧ x.1 ∈ bad z} :=
          fun hx ↦ hm' hx.2.1.symm
        exact Set.indicator_of_notMem hx _
      · simp
    simp only [hm]
    by_cases hfa : a ∈ f
    · simp only [hfa, true_and]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      by_cases hg : ENNReal.ofReal (ρ (a, e) (a, e)).re = 0
      · simp [hg]
      · gcongr
        exact_mod_cast hn a hfa ⟨e, fun h ↦ hg (by simp [h])⟩
    · simp [hfa]
  have htr : ∑ a, ENNReal.ofReal (ρ a a).re = ENNReal.ofReal ρ.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦
      (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := a))).1).symm
  calc ∑ z, ∑ m, diagMass {a : A × E | a.1 ∈ bad z} ((MatrixMap.conj (T z m)).amplify E ρ)
      = (Fintype.card Z : ℝ≥0∞)⁻¹ *
          ∑ z, ∑ m, diagMass {a : A × E | a.1 ∈ f ∧ mem a.1 = m ∧ a.1 ∈ bad z} ρ := by
        simp only [diagMass_bad_amplify hρ hf _ _ (hG _ _) (hb _ _), Finset.mul_sum]
    _ = (Fintype.card Z : ℝ≥0∞)⁻¹ * ∑ a, ∑ z, ∑ m,
          {x : A × E | x.1 ∈ f ∧ mem x.1 = m ∧ x.1 ∈ bad z}.indicator
            (fun a ↦ ENNReal.ofReal (ρ a a).re) a := by
        simp only [diagMass]
        congr 1
        exact (Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ * ∑ a, (n : ℝ≥0∞) * ENNReal.ofReal (ρ a a).re := by
        gcongr with a
        exact hpt a
    _ = (n : ℝ≥0∞) * (Fintype.card Z : ℝ≥0∞)⁻¹ * ENNReal.ofReal ρ.trace.re := by
        rw [← Finset.mul_sum, htr]
        ring

end mask

end leanSphincs.QuantumGame.Qrpm.Live
