module

public import Proof.Quantum.Stopped.RecordFresh
public import Proof.Quantum.Hybrid.Kraus

@[expose] public section

/-!
# The Gram operator of a fresh read of `k` or `k'`

A read of cell `x` of `k` (`b = false`) or `k'` (`b = true`) on the states where the cell is
neither hardwired nor recorded (`Fresh b x`) is, outcome by outcome, `|Z|^(-1/2)` times the
one-cell compression of `x` after the classical record of the drawn value. Its Gram operator is
therefore exactly `|Z|⁻¹` times the projector on the fresh states with the given memory (`gram`);
the outcome `none` never occurs (`none_zero`).
-/

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Qrpm.Live

open Quantum Quantum.Sponge Quantum.Xmss.Hybrid

/-- **Gram operator of a compressed record.** If the columns of `A` on `T` are `c` times the
columns of an isometry `U` at an injective relabelling `rec`, and `A` vanishes off `T`, then
`Aᴴ A = |c|² Π_T`. -/
theorem gram_of_columns {n : Type} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ) (T : Set n)
    (rec : n → n) (c : ℂ) (hU : Uᴴ * U = 1)
    (hrec : ∀ t ∈ T, ∀ s ∈ T, rec t = rec s → t = s)
    (hA : ∀ s ∈ T, ∀ s', A s' s = c * U s' (rec s)) (hA0 : ∀ s ∉ T, ∀ s', A s' s = 0) :
    Aᴴ * A = (star c * c) • setProj T := by
  ext t s
  rw [Matrix.mul_apply, setProj, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  simp only [conjTranspose_apply]
  by_cases hs : s ∈ T
  · by_cases ht : t ∈ T
    · have hUe := congrFun (congrFun hU (rec t)) (rec s)
      rw [Matrix.mul_apply] at hUe
      simp only [conjTranspose_apply] at hUe
      simp only [hA t ht, hA s hs, star_mul']
      calc ∑ a, star c * star (U a (rec t)) * (c * U a (rec s))
          = star c * c * ∑ a, star (U a (rec t)) * U a (rec s) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = _ := by
            rw [hUe, Matrix.one_apply]
            by_cases hts : t = s
            · subst hts
              simp [ht]
            · rw [ite_eq_right fun h ↦ hts (hrec t ht s hs h), ite_eq_right hts, mul_zero]
    · rw [Finset.sum_eq_zero fun a _ ↦ by rw [hA0 t ht a, star_zero, zero_mul],
        ite_eq_right fun h : t = s ↦ ht (h ▸ hs), mul_zero]
  · rw [Finset.sum_eq_zero fun a _ ↦ by rw [hA0 s hs a, mul_zero]]
    by_cases hts : t = s
    · subst hts
      simp [hs]
    · rw [ite_eq_right hts, mul_zero]

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

/-- Cell `x` of `k'` (`b = true`) or of `k` (`b = false`) is fresh: neither recorded in the
compressed database nor hardwired. -/
def Fresh (b : Bool) (x : X) (s : HwReg X Z M) : Prop :=
  if b then s.1.2.2 x = none ∧ s.2.1.2.2 x = none else s.1.2.1 x = none ∧ s.2.1.2.1 x = none

/-- The read of cell `x` of `k'` (`b = true`) or of `k` (`b = false`). -/
noncomputable def step (b : Bool) (x : X) (upd : M → Option Z → M) (r : Option Z × M) :
    Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  if b then readKrausK' x upd r else readKrausK x upd r

/-- **Exact uniform fresh read of `k` or `k'`.** On the fresh states, the Gram operator of the
outcome `(some z, m)` is `|Z|⁻¹` times the projector on the fresh states with memory `m`. -/
theorem gram [Nonempty Z] (b : Bool) (x : X) (upd : M → Option Z → M) (z : Z) (m : M) :
    (step b x upd (some z, m) * setProj {s | Fresh b x s})ᴴ *
        (step b x upd (some z, m) * setProj {s | Fresh b x s}) =
      (Fintype.card Z : ℂ)⁻¹ • setProj {s : HwReg X Z M | Fresh b x s ∧ s.2.2 = m} := by
  have hc : (Fintype.card Z : ℂ)⁻¹ = star (cellAmp Z) * cellAmp Z := by
    rw [star_cellAmp, cellAmp_mul_self]
  rw [hc]
  cases b
  · refine gram_of_columns _ (((1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
        (compressAt Z x ⊗ₖ (1 : Matrix (Database X Z) (Database X Z) ℂ))) ⊗ₖ
        (1 : Matrix (Hw X Z × M) (Hw X Z × M) ℂ)) _
      (fun s ↦ ((s.1.1, Function.update s.1.2.1 x (some z), s.1.2.2), s.2.1, upd s.2.2 (some z)))
      _ ?_ ?_ ?_ ?_
    · simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAt,
        ← mul_kronecker_mul, Matrix.one_mul, compressAt_mul_self, one_kronecker_one]
    · rintro t ⟨ht, htm⟩ s ⟨hs, hsm⟩ h
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at ht hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄, -⟩ := h
      exact Prod.ext (Prod.ext h₁ (Prod.ext (update_eq_update_iff (ht.1.trans hs.1.symm) h₂) h₃))
        (Prod.ext h₄ (htm.trans hsm.symm))
    · rintro s ⟨hs, rfl⟩ s'
      rw [setProj, mul_diagonal, Set.indicator_of_mem (show s ∈ {s | Fresh false x s} from hs),
        Pi.one_apply, mul_one]
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [step, Bool.false_eq_true, ↓reduceIte, readKrausK, clsKraus_apply, kroneckerMap_apply]
      rw [Stopped.cellRead_some_apply_fresh _ hs.2 z _ hs.1, Matrix.one_apply]
      by_cases h2 : s'.2 = (s.2.1, upd s.2.2 (some z)) <;> simp [h2, Matrix.one_apply]
    · intro s hs s'
      rw [setProj, mul_diagonal]
      by_cases hf : s ∈ {s | Fresh false x s}
      · have hm : s.2.2 ≠ m := fun h ↦ hs ⟨hf, h⟩
        simp [step, Bool.false_eq_true, ↓reduceIte, readKrausK, clsKraus_apply, hm]
      · rw [Set.indicator_of_notMem hf, mul_zero]
  · refine gram_of_columns _ (((1 : Matrix (Database Z X) (Database Z X) ℂ) ⊗ₖ
        ((1 : Matrix (Database X Z) (Database X Z) ℂ) ⊗ₖ compressAt Z x)) ⊗ₖ
        (1 : Matrix (Hw X Z × M) (Hw X Z × M) ℂ)) _
      (fun s ↦ ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some z)), s.2.1, upd s.2.2 (some z)))
      _ ?_ ?_ ?_ ?_
    · simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAt,
        ← mul_kronecker_mul, Matrix.one_mul, compressAt_mul_self, one_kronecker_one]
    · rintro t ⟨ht, htm⟩ s ⟨hs, hsm⟩ h
      simp only [Fresh, ↓reduceIte] at ht hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄, -⟩ := h
      exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ (update_eq_update_iff (ht.1.trans hs.1.symm) h₃)))
        (Prod.ext h₄ (htm.trans hsm.symm))
    · rintro s ⟨hs, rfl⟩ s'
      rw [setProj, mul_diagonal, Set.indicator_of_mem (show s ∈ {s | Fresh true x s} from hs),
        Pi.one_apply, mul_one]
      simp only [Fresh, ↓reduceIte] at hs
      simp only [step, ↓reduceIte, readKrausK', clsKraus_apply, kroneckerMap_apply]
      rw [Stopped.cellRead_some_apply_fresh _ hs.2 z _ hs.1, Matrix.one_apply]
      by_cases h2 : s'.2 = (s.2.1, upd s.2.2 (some z)) <;> simp [h2, Matrix.one_apply]
    · intro s hs s'
      rw [setProj, mul_diagonal]
      by_cases hf : s ∈ {s | Fresh true x s}
      · have hm : s.2.2 ≠ m := fun h ↦ hs ⟨hf, h⟩
        simp [step, ↓reduceIte, readKrausK', clsKraus_apply, hm]
      · rw [Set.indicator_of_notMem hf, mul_zero]

/-- The outcome `none` never occurs on the fresh states. -/
theorem none_zero (b : Bool) (x : X) (upd : M → Option Z → M) (m : M) :
    step b x upd (none, m) * setProj {s : HwReg X Z M | Fresh b x s} = 0 := by
  ext s' s
  rw [setProj, mul_diagonal, Matrix.zero_apply]
  by_cases hs : s ∈ {s : HwReg X Z M | Fresh b x s}
  · rw [Set.indicator_of_mem hs, Pi.one_apply, mul_one]
    cases b
    · simp only [Set.mem_ofPred_eq, Fresh, Bool.false_eq_true, ↓reduceIte] at hs
      simp only [step, Bool.false_eq_true, ↓reduceIte, readKrausK, clsKraus_apply]
      split_ifs <;> simp [kroneckerMap_apply, Stopped.cellRead_none_apply_fresh _ hs.2 _ hs.1]
    · simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte] at hs
      simp only [step, ↓reduceIte, readKrausK', clsKraus_apply]
      split_ifs <;> simp [kroneckerMap_apply, Stopped.cellRead_none_apply_fresh _ hs.2 _ hs.1]
  · rw [Set.indicator_of_notMem hs, mul_zero]

end leanSphincs.QuantumGame.Qrpm.Live
