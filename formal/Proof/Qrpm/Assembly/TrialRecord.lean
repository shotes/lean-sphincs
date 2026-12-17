module

public import Proof.Qrpm.Assembly.TrialGuard
public import Proof.Qrpm.Assembly.TrialCross

@[expose] public section

/-!
# Witness guards: the `k` and `k'` databases record the measured answers

After a fresh read of `k` (or `k'`) at `x` with outcome `(some z, m)`, the compressed database
records `z` at `x` up to its one-cell compression. The mass on which it does not
(`{s | s.1.2.1 x ≠ some z}`, resp. `s.1.2.2`) is exactly `|Z|⁻¹ (1 - (1 - |Z|⁻¹)²)` times the
fresh mass of memory `m` (`gram_unrecK`, `gram_unrecK'`). Over all outcomes it is at most
`2 |Z|⁻¹` of the weight (`miss_witnessK`, `miss_witnessK'`). With these witness guards the `h`
cell of a call is visibly the end of the chain `k`, `π`, `k'` from its input.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

section gram

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Weighted Gram operator of a compressed record.** -/
theorem gramQ_of_columns (A U Q : Matrix n n ℂ) (T : Set n) (rec : n → n) (c κ : ℂ)
    (hA : ∀ s ∈ T, ∀ s', A s' s = c * U s' (rec s)) (hA0 : ∀ s ∉ T, ∀ s', A s' s = 0)
    (hQ : ∀ t ∈ T, ∀ s ∈ T, (Uᴴ * Q * U) (rec t) (rec s) = if t = s then κ else 0) :
    Aᴴ * Q * A = (star c * c * κ) • setProj T := by
  ext t s
  rw [Matrix.smul_apply, setProj, diagonal_apply, smul_eq_mul]
  by_cases hs : s ∈ T
  · by_cases ht : t ∈ T
    · have e : (Aᴴ * Q * A) t s = star c * c * (Uᴴ * Q * U) (rec t) (rec s) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, hA t ht, hA s hs, star_mul',
          Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      rw [e, hQ t ht s hs]
      by_cases hts : t = s
      · subst hts
        simp [ht]
      · simp [hts]
    · have e : (Aᴴ * Q * A) t s = 0 := by
        simp only [Matrix.mul_apply, conjTranspose_apply, hA0 t ht, star_zero, zero_mul,
          Finset.sum_const_zero]
      rw [e, ite_eq_right (fun h : t = s ↦ ht (h ▸ hs)), mul_zero]
  · have e : (Aᴴ * Q * A) t s = 0 := by
      simp only [Matrix.mul_apply, hA0 s hs, mul_zero, Finset.sum_const_zero]
    rw [e]
    by_cases hts : t = s
    · subst hts
      simp [hs]
    · rw [ite_eq_right hts, mul_zero]

end gram

section compress

variable {A' Y : Type} [Fintype A'] [DecidableEq A'] [Fintype Y] [DecidableEq Y]

theorem compressAt_rec (a : A') (z : Y) {e e' : Database A' Y} (he : e a = some z)
    (he' : e' a = some z) :
    compressAt Y a e e' = if e = e' then 1 - (Fintype.card Y : ℂ)⁻¹ else 0 := by
  rw [Quantum.compressAt_apply, he, he', cellCompress_some_some, ite_eq_left rfl]
  by_cases h : e = e'
  · subst h
    simp
  · rw [ite_eq_right h, ite_eq_right]
    intro hag
    refine h (funext fun j ↦ ?_)
    by_cases hj : j = a
    · subst hj
      rw [he, he']
    · exact hag j hj

/-- The indicator of a record at a cell. -/
noncomputable def recD (a : A') (z : Y) : Matrix (Database A' Y) (Database A' Y) ℂ :=
  diagonal fun e ↦ if e a = some z then 1 else 0

/-- The compression of a recorded cell, sandwiching the projector on the record. -/
theorem compress_rec (a : A') (z : Y) {d d' : Database A' Y} (hd : d a = some z)
    (hd' : d' a = some z) :
    (compressAt Y a * recD a z * compressAt Y a) d d' =
      if d = d' then (1 - (Fintype.card Y : ℂ)⁻¹) ^ 2 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · rw [recD, mul_diagonal, ite_eq_left hd, mul_one, compressAt_rec a z hd hd, ite_eq_left rfl,
      compressAt_rec a z hd hd']
    by_cases h : d = d' <;> simp [h, sq]
  · intro k _ hk
    rw [recD, mul_diagonal]
    by_cases hka : k a = some z
    · rw [compressAt_rec a z hd hka, ite_eq_right (Ne.symm hk)]
      simp
    · rw [ite_eq_right hka]
      simp
  · simp

end compress

section reads

variable {X₀ Z₀ M : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype M] [DecidableEq M] [Nonempty Z₀]

/-- The compression of the `k` cell `x`. -/
noncomputable def UK (x : X₀) : Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ :=
  ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
    (compressAt Z₀ x ⊗ₖ (1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ))) ⊗ₖ
    (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ)

/-- The compression of the `k'` cell `x`. -/
noncomputable def UK' (x : X₀) : Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ :=
  ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
    ((1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ) ⊗ₖ compressAt Z₀ x)) ⊗ₖ
    (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ)

theorem UK_self (x : X₀) : (UK (M := M) (Z₀ := Z₀) x)ᴴ * UK x = 1 := by
  simp only [UK, conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, Matrix.one_mul, compressAt_mul_self, one_kronecker_one]

theorem UK'_self (x : X₀) : (UK' (M := M) (Z₀ := Z₀) x)ᴴ * UK' x = 1 := by
  simp only [UK', conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, Matrix.one_mul, compressAt_mul_self, one_kronecker_one]

theorem setProj_recK (x : X₀) (z : Z₀) :
    setProj {s : HwReg X₀ Z₀ M | s.1.2.1 x = some z} =
      ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
        (recD x z ⊗ₖ (1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ))) ⊗ₖ
        (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ) := by
  ext p q
  simp only [setProj, recD, diagonal_apply, kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄, Set.indicator]

theorem setProj_recK' (x : X₀) (z : Z₀) :
    setProj {s : HwReg X₀ Z₀ M | s.1.2.2 x = some z} =
      ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
        ((1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ) ⊗ₖ recD x z)) ⊗ₖ
        (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ) := by
  ext p q
  simp only [setProj, recD, diagonal_apply, kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄, Set.indicator]

theorem UK_rec (x : X₀) (z : Z₀) {p q : HwReg X₀ Z₀ M} (hp : p.1.2.1 x = some z)
    (hq : q.1.2.1 x = some z) :
    ((UK (M := M) x)ᴴ * setProj {s : HwReg X₀ Z₀ M | s.1.2.1 x = some z} * UK x :
      Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ) p q =
      if p = q then (1 - (Fintype.card Z₀ : ℂ)⁻¹) ^ 2 else 0 := by
  rw [setProj_recK, UK, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  simp only [kroneckerMap_apply, Matrix.one_apply]
  rw [compress_rec x z hp hq]
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄]

theorem UK'_rec (x : X₀) (z : Z₀) {p q : HwReg X₀ Z₀ M} (hp : p.1.2.2 x = some z)
    (hq : q.1.2.2 x = some z) :
    ((UK' (M := M) x)ᴴ * setProj {s : HwReg X₀ Z₀ M | s.1.2.2 x = some z} * UK' x :
      Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ) p q =
      if p = q then (1 - (Fintype.card Z₀ : ℂ)⁻¹) ^ 2 else 0 := by
  rw [setProj_recK', UK', conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  simp only [kroneckerMap_apply, Matrix.one_apply]
  rw [compress_rec x z hp hq]
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄]

end reads

section cellset

open scoped Classical

variable {A' Y : Type} [Fintype A'] [DecidableEq A'] [Fintype Y] [DecidableEq Y]

theorem piKron_single_apply (a : A') (W : Matrix (Option Y) (Option Y) ℂ) (d d' : Database A' Y) :
    piKron (Pi.mulSingle a W) d d' = if ∀ j ≠ a, d j = d' j then W (d a) (d' a) else 0 := by
  rw [piKron_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Pi.mulSingle_eq_same,
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply],
    Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, mul_boole]

theorem eq_of_agree {a : A'} {d d' : Database A' Y} (hag : ∀ j ≠ a, d j = d' j) (ha : d a = d' a) :
    d = d' :=
  funext fun j ↦ by
    by_cases hj : j = a
    · subst hj
      exact ha
    · exact hag j hj

/-- The projector on the databases whose cell `a` lies in `S`. -/
noncomputable def cellD (a : A') (S : Set (Option Y)) : Matrix (Database A' Y) (Database A' Y) ℂ :=
  piKron (Pi.mulSingle a (diagonal fun o ↦ if o ∈ S then 1 else 0))

theorem cellD_apply (a : A') (S : Set (Option Y)) (d d' : Database A' Y) :
    cellD a S d d' = if d = d' then (if d a ∈ S then 1 else 0) else 0 := by
  rw [cellD, piKron_single_apply, diagonal_apply]
  by_cases h : d = d'
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases hag : ∀ j ≠ a, d j = d' j
    · rw [ite_eq_left hag, ite_eq_right fun he ↦ h (eq_of_agree hag he)]
    · rw [ite_eq_right hag]

/-- The weight a compressed cell at `o` puts in `S`. -/
noncomputable def setW (S : Set (Option Y)) (o : Option Y) : ℝ :=
  ∑ o', if o' ∈ S then Complex.normSq (cellCompress Y o' o) else 0

theorem setW_nonneg (S : Set (Option Y)) (o : Option Y) : 0 ≤ setW S o :=
  Finset.sum_nonneg fun o' _ ↦ by split <;> simp [Complex.normSq_nonneg]

theorem compress_set (a : A') (S : Set (Option Y)) {d d' : Database A' Y} (hdd : d a = d' a) :
    (compressAt Y a * cellD a S * compressAt Y a) d d' =
      if d = d' then (setW S (d a) : ℂ) else 0 := by
  have hm : compressAt Y a * cellD a S * compressAt Y a =
      piKron (Pi.mulSingle a (cellCompress Y * diagonal (fun o ↦ if o ∈ S then (1 : ℂ) else 0) *
        cellCompress Y)) := by
    rw [compressAt, cellD, piKron_mul, piKron_mul]
    congr 1
    funext i
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Pi.mulSingle_eq_of_ne hi]
  rw [hm, piKron_single_apply]
  have he : (cellCompress Y * diagonal (fun o ↦ if o ∈ S then (1 : ℂ) else 0) * cellCompress Y)
      (d a) (d a) = (setW S (d a) : ℂ) := by
    rw [setW, Complex.ofReal_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun o' _ ↦ ?_
    rw [mul_diagonal]
    have hs : cellCompress Y (d a) o' = star (cellCompress Y o' (d a)) := by
      conv_lhs => rw [← conjTranspose_cellCompress]
      rfl
    by_cases ho : o' ∈ S
    · rw [ite_eq_left ho, ite_eq_left ho, mul_one, hs, Complex.normSq_eq_conj_mul_self]
      rfl
    · rw [ite_eq_right ho, ite_eq_right ho, mul_zero, zero_mul, Complex.ofReal_zero]
  by_cases h : d = d'
  · subst h
    rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl, he]
  · rw [ite_eq_right h, ite_eq_right fun hag ↦ h (eq_of_agree hag hdd)]

end cellset

section readsets

open scoped Classical

variable {X₀ Z₀ M : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype M] [DecidableEq M] [Nonempty Z₀]

theorem setProj_cellK (x : X₀) (S : Set (Option Z₀)) :
    setProj {s : HwReg X₀ Z₀ M | s.1.2.1 x ∈ S} =
      ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
        (cellD x S ⊗ₖ (1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ))) ⊗ₖ
        (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ) := by
  ext p q
  simp only [setProj, cellD_apply, diagonal_apply, kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄, Set.indicator]

theorem setProj_cellK' (x : X₀) (S : Set (Option Z₀)) :
    setProj {s : HwReg X₀ Z₀ M | s.1.2.2 x ∈ S} =
      ((1 : Matrix (Database Z₀ X₀) (Database Z₀ X₀) ℂ) ⊗ₖ
        ((1 : Matrix (Database X₀ Z₀) (Database X₀ Z₀) ℂ) ⊗ₖ cellD x S)) ⊗ₖ
        (1 : Matrix (Hw X₀ Z₀ × M) (Hw X₀ Z₀ × M) ℂ) := by
  ext p q
  simp only [setProj, cellD_apply, diagonal_apply, kroneckerMap_apply, Matrix.one_apply]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄, Set.indicator]

theorem UK_set (x : X₀) (S : Set (Option Z₀)) {p q : HwReg X₀ Z₀ M} (hpq : p.1.2.1 x = q.1.2.1 x) :
    ((UK (M := M) x)ᴴ * setProj {s : HwReg X₀ Z₀ M | s.1.2.1 x ∈ S} * UK x :
      Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ) p q =
      if p = q then (setW S (p.1.2.1 x) : ℂ) else 0 := by
  rw [setProj_cellK, UK, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  simp only [kroneckerMap_apply, Matrix.one_apply]
  rw [compress_set x S hpq]
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄]

theorem UK'_set (x : X₀) (S : Set (Option Z₀)) {p q : HwReg X₀ Z₀ M} (hpq : p.1.2.2 x = q.1.2.2 x) :
    ((UK' (M := M) x)ᴴ * setProj {s : HwReg X₀ Z₀ M | s.1.2.2 x ∈ S} * UK' x :
      Matrix (HwReg X₀ Z₀ M) (HwReg X₀ Z₀ M) ℂ) p q =
      if p = q then (setW S (p.1.2.2 x) : ℂ) else 0 := by
  rw [setProj_cellK', UK', conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one, conjTranspose_one, conjTranspose_compressAt,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  obtain ⟨⟨a, b, c⟩, w⟩ := p
  obtain ⟨⟨a', b', c'⟩, w'⟩ := q
  simp only [kroneckerMap_apply, Matrix.one_apply]
  rw [compress_set x S hpq]
  by_cases h₁ : a = a' <;> by_cases h₂ : b = b' <;> by_cases h₃ : c = c' <;> by_cases h₄ : w = w' <;>
    simp [h₁, h₂, h₃, h₄]

/-- **Where a fresh `k` read leaves its cell.** -/
theorem gramK_set (x : X₀) (upd : M → Option Z₀ → M) (z : Z₀) (m : M) (S : Set (Option Z₀)) :
    (Live.step false x upd (some z, m) * setProj {s : HwReg X₀ Z₀ M | Fresh false x s})ᴴ *
        setProj {s : HwReg X₀ Z₀ M | s.1.2.1 x ∈ S} *
        (Live.step false x upd (some z, m) * setProj {s : HwReg X₀ Z₀ M | Fresh false x s}) =
      ((Fintype.card Z₀ : ℂ)⁻¹ * setW S (some z)) • setProj {s | Fresh false x s ∧ s.2.2 = m} := by
  have hc : (Fintype.card Z₀ : ℂ)⁻¹ = star (cellAmp Z₀) * cellAmp Z₀ := by
    rw [star_cellAmp, cellAmp_mul_self]
  rw [hc]
  refine gramQ_of_columns _ (UK x) _ _
    (fun s ↦ ((s.1.1, Function.update s.1.2.1 x (some z), s.1.2.2), s.2.1, upd s.2.2 (some z)))
    _ _ ?_ ?_ ?_
  · rintro s ⟨hs, rfl⟩ s'
    rw [setProj, mul_diagonal, Set.indicator_of_mem (show s ∈ {s | Fresh false x s} from hs),
      Pi.one_apply, mul_one]
    simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at hs
    simp only [Live.step, Bool.false_eq_true, ↓reduceIte, readKrausK, clsKraus_apply, kroneckerMap_apply, UK]
    rw [Stopped.cellRead_some_apply_fresh _ hs.2 z _ hs.1, Matrix.one_apply]
    by_cases h2 : s'.2 = (s.2.1, upd s.2.2 (some z)) <;> simp [h2, Matrix.one_apply]
  · intro s hs s'
    rw [setProj, mul_diagonal]
    by_cases hf : s ∈ {s | Fresh false x s}
    · have hm : s.2.2 ≠ m := fun h ↦ hs ⟨hf, h⟩
      simp [Live.step, Bool.false_eq_true, ↓reduceIte, readKrausK, clsKraus_apply, hm]
    · rw [Set.indicator_of_notMem hf, mul_zero]
  · rintro t ⟨ht, htm⟩ s ⟨hs, hsm⟩
    rw [UK_set x S (by simp)]
    simp only [Function.update_self]
    by_cases hts : t = s
    · subst hts
      simp
    · rw [ite_eq_right hts, ite_eq_right]
      intro h
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at ht hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄, -⟩ := h
      exact hts (Prod.ext (Prod.ext h₁ (Prod.ext (update_eq_update_iff (ht.1.trans hs.1.symm) h₂) h₃))
        (Prod.ext h₄ (htm.trans hsm.symm)))

/-- **Where a fresh `k'` read leaves its cell.** -/
theorem gramK'_set (x : X₀) (upd : M → Option Z₀ → M) (z : Z₀) (m : M) (S : Set (Option Z₀)) :
    (Live.step true x upd (some z, m) * setProj {s : HwReg X₀ Z₀ M | Fresh true x s})ᴴ *
        setProj {s : HwReg X₀ Z₀ M | s.1.2.2 x ∈ S} *
        (Live.step true x upd (some z, m) * setProj {s : HwReg X₀ Z₀ M | Fresh true x s}) =
      ((Fintype.card Z₀ : ℂ)⁻¹ * setW S (some z)) • setProj {s | Fresh true x s ∧ s.2.2 = m} := by
  have hc : (Fintype.card Z₀ : ℂ)⁻¹ = star (cellAmp Z₀) * cellAmp Z₀ := by
    rw [star_cellAmp, cellAmp_mul_self]
  rw [hc]
  refine gramQ_of_columns _ (UK' x) _ _
    (fun s ↦ ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some z)), s.2.1, upd s.2.2 (some z)))
    _ _ ?_ ?_ ?_
  · rintro s ⟨hs, rfl⟩ s'
    rw [setProj, mul_diagonal, Set.indicator_of_mem (show s ∈ {s | Fresh true x s} from hs),
      Pi.one_apply, mul_one]
    simp only [Fresh, ↓reduceIte] at hs
    simp only [Live.step, ↓reduceIte, readKrausK', clsKraus_apply, kroneckerMap_apply, UK']
    rw [Stopped.cellRead_some_apply_fresh _ hs.2 z _ hs.1, Matrix.one_apply]
    by_cases h2 : s'.2 = (s.2.1, upd s.2.2 (some z)) <;> simp [h2, Matrix.one_apply]
  · intro s hs s'
    rw [setProj, mul_diagonal]
    by_cases hf : s ∈ {s | Fresh true x s}
    · have hm : s.2.2 ≠ m := fun h ↦ hs ⟨hf, h⟩
      simp [Live.step, ↓reduceIte, readKrausK', clsKraus_apply, hm]
    · rw [Set.indicator_of_notMem hf, mul_zero]
  · rintro t ⟨ht, htm⟩ s ⟨hs, hsm⟩
    rw [UK'_set x S (by simp)]
    simp only [Function.update_self]
    by_cases hts : t = s
    · subst hts
      simp
    · rw [ite_eq_right hts, ite_eq_right]
      intro h
      simp only [Fresh, ↓reduceIte] at ht hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄, -⟩ := h
      exact hts (Prod.ext (Prod.ext h₁ (Prod.ext h₂ (update_eq_update_iff (ht.1.trans hs.1.symm) h₃)))
        (Prod.ext h₄ (htm.trans hsm.symm)))

end readsets

end leanSphincs.QuantumGame.Qrpm.Trial
