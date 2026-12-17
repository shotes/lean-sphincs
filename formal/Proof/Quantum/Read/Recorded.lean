module

public import Proof.Quantum.Read.NoBot
public import Proof.Quantum.Sponge.Oracle.Hardwired.Reads

@[expose] public section

/-!
# Reads recorded: decompressed reads against the compressed databases

An operator whose decompressed form is supported on databases with no empty cell whose view
through the hardwired cells holds a log has weight at least `1 - readError` on the compressed
databases whose view holds the log (`readsRecorded`). The proof is the sandwich identity
`hw_sandwich` in the decompressed basis, block by block of the classical part
(`goodDiag_mul_agreeDiag_mul_goodDiag`, `goodReg_mul_agreeReg_mul_goodReg`).
-/

open Matrix OracleComp OracleSpec
open scoped Kronecker ComplexOrder

namespace Quantum.Sponge

open Quantum

section sandwich

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- `NoBotDb`, decided cell by cell. -/
instance noBotDbDec : DecidablePred (NoBotDb (X := X) (Z := Z)) :=
  fun D ↦ inferInstanceAs (Decidable ((∀ z, (D.1 z).isSome) ∧ (∀ x, (D.2.1 x).isSome) ∧
    ∀ x, (D.2.2 x).isSome))

/-- The compressed databases whose view through the hardwired cells `W` holds the log. -/
noncomputable def agreeDiag (W : Hw X Z) (log : QueryLog (spongeOSpec X Z)) :
    Matrix (DbReg X Z) (DbReg X Z) ℂ :=
  diagonal fun D ↦ if DbReg.Agrees log (hwView W D) then 1 else 0

/-- The databases with no empty cell whose view through `W` holds the log. -/
noncomputable def goodDiag (W : Hw X Z) (log : QueryLog (spongeOSpec X Z)) :
    Matrix (DbReg X Z) (DbReg X Z) ℂ :=
  diagonal fun D ↦ if NoBotDb D ∧ DbReg.Agrees log (hwView W D) then 1 else 0

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem noBotDb_iff (D : DbReg X Z) : NoBotDb D ↔ ∃ t, ofFunDbs t = D := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(fun z ↦ (D.1 z).get (h₁ z), fun x ↦ (D.2.1 x).get (h₂ x),
      fun x ↦ (D.2.2 x).get (h₃ x)), ?_⟩
    refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)) <;>
      simp [ofFunDbs, Database.ofFun]
  · rintro ⟨t, rfl⟩
    simp [NoBotDb, ofFunDbs, Database.ofFun]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem dbAns_ofFunDbs (t : (Z → X) × (X → Z) × (X → Z)) (q : SpongeQuery X Z) :
    dbAns (ofFunDbs t) q = some (spongeAns t q) := by
  cases q <;> rfl

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem agrees_hwView_ofFunDbs (W : Hw X Z) (t : (Z → X) × (X → Z) × (X → Z))
    (log : QueryLog (spongeOSpec X Z)) :
    DbReg.Agrees log (hwView W (ofFunDbs t)) ↔
      ∀ e ∈ log, spongeAns (overwrite W t) e.1 = e.2 := by
  refine forall₂_congr fun e _ ↦ ?_
  rw [dbAns_hwView, dbAns_ofFunDbs, spongeAns_overwrite]
  rcases dbAns W e.1 with _ | v <;> simp

/-- The tabulated functions consistent with the log, as databases. -/
theorem basis_mul_logProjector_mul_basis (W : Hw X Z) (log : QueryLog (spongeOSpec X Z)) :
    basisMatrix (ofFunDbs (X := X) (Z := Z)) *
        logProjector (fun t ↦ spongeAns (overwrite W t)) log *
        (basisMatrix (ofFunDbs (X := X) (Z := Z)))ᴴ = goodDiag W log := by
  ext D' D
  rw [Matrix.mul_apply]
  simp only [logProjector, Matrix.mul_diagonal, conjTranspose_apply, basisMatrix_apply]
  rw [goodDiag, diagonal_apply]
  by_cases hD : ∃ t, ofFunDbs t = D
  · obtain ⟨t0, rfl⟩ := hD
    rw [Finset.sum_eq_single t0 (fun t _ ht ↦ by
      simp [show ¬ ofFunDbs t0 = ofFunDbs t from fun h ↦ ht (ofFunDbs_injective h).symm])
      (by simp)]
    have hnb : NoBotDb (ofFunDbs t0) := (noBotDb_iff _).2 ⟨t0, rfl⟩
    have hiff := agrees_hwView_ofFunDbs W t0 log
    by_cases h' : D' = ofFunDbs t0
    · subst h'
      by_cases hc : ∀ e ∈ log, spongeAns (overwrite W t0) e.1 = e.2
      · simp only [hnb, hiff.2 hc, and_self, ↓reduceIte]
        simpa using fun x y h ↦ hc ⟨x, y⟩ h
      · have hc' : ¬ DbReg.Agrees log (hwView W (ofFunDbs t0)) := fun h ↦ hc (hiff.1 h)
        simp [hc, hc']
    · simp [h']
  · have hnb : ¬ NoBotDb D := fun h ↦ hD ((noBotDb_iff D).1 h)
    rw [Finset.sum_eq_zero fun t _ ↦ by
      simp [show ¬ D = ofFunDbs t from fun h ↦ hD ⟨t, h.symm⟩]]
    split_ifs with h1 h2
    · exact absurd (h1 ▸ h2.1) hnb
    · rfl
    · rfl

variable [Nonempty X] [Nonempty Z]

/-- **The sandwich identity in the decompressed database basis**: on the databases with no empty
cell whose view holds the log, the compressed projector of the log is the consistency scalar of
its free entries (`hw_sandwich`). -/
theorem goodDiag_mul_agreeDiag_mul_goodDiag (W : Hw X Z) (log : QueryLog (spongeOSpec X Z)) :
    goodDiag W log * (compressDbs X Z * agreeDiag W log * compressDbs X Z) * goodDiag W log =
      (spongeScalar X Z (freeLog W log) : ℂ) • goodDiag W log := by
  have h := hw_sandwich W log
  rw [conjTranspose_mul, conjTranspose_compressDbs] at h
  rw [← basis_mul_logProjector_mul_basis]
  set B := basisMatrix (ofFunDbs (X := X) (Z := Z))
  set Lt := logProjector (fun t ↦ spongeAns (overwrite W t)) log
  calc B * Lt * Bᴴ * (compressDbs X Z * agreeDiag W log * compressDbs X Z) * (B * Lt * Bᴴ)
      = B * (Lt * (Bᴴ * compressDbs X Z) * agreeDiag W log * (compressDbs X Z * B) * Lt) * Bᴴ := by
        simp only [Matrix.mul_assoc]
    _ = B * ((spongeScalar X Z (freeLog W log) : ℂ) • Lt) * Bᴴ := by rw [← h]; rfl
    _ = (spongeScalar X Z (freeLog W log) : ℂ) • (B * Lt * Bᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

variable {M' : Type} [Fintype M'] [DecidableEq M']

/-- The compressed registers whose databases, viewed through their hardwired cells, hold the
log. -/
noncomputable def agreeReg (log : QueryLog (spongeOSpec X Z)) :
    Matrix (HwReg X Z M') (HwReg X Z M') ℂ :=
  diagonal fun s ↦ if DbReg.Agrees log (hwView s.2.1 s.1) then 1 else 0

/-- The registers with no empty database cell whose view holds the log. -/
noncomputable def goodReg (log : QueryLog (spongeOSpec X Z)) :
    Matrix (HwReg X Z M') (HwReg X Z M') ℂ :=
  diagonal fun s ↦ if NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1) then 1 else 0

omit [Nonempty X] [Nonempty Z] [Fintype M'] in
theorem compressReg_eq_blockDiagonal :
    compressReg X Z M' = blockDiagonal fun _ : Hw X Z × M' ↦ compressDbs X Z := by
  ext ⟨D', b'⟩ ⟨D, b⟩
  simp only [compressReg, kroneckerMap_apply, blockDiagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Nonempty X] [Nonempty Z] [Fintype M'] in
theorem diagonal_eq_blockDiagonal (f : HwReg X Z M' → ℂ) :
    (diagonal f : Matrix (HwReg X Z M') (HwReg X Z M') ℂ) =
      blockDiagonal fun b ↦ diagonal fun D ↦ f (D, b) := by
  ext ⟨D', b'⟩ ⟨D, b⟩
  simp only [diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
  by_cases hb : b' = b
  · subst hb
    by_cases hD : D' = D <;> simp [hD]
  · simp [hb]

/-- **The sandwich identity on the register**, block by block of the classical part. -/
theorem goodReg_mul_agreeReg_mul_goodReg (log : QueryLog (spongeOSpec X Z)) :
    goodReg (M' := M') log * (compressReg X Z M' * agreeReg log * compressReg X Z M') *
        goodReg log =
      diagonal fun s : HwReg X Z M' ↦ (spongeScalar X Z (freeLog s.2.1 log) : ℂ) *
        if NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1) then 1 else 0 := by
  rw [goodReg, agreeReg, diagonal_eq_blockDiagonal, diagonal_eq_blockDiagonal,
    compressReg_eq_blockDiagonal]
  simp only [← blockDiagonal_mul]
  rw [diagonal_eq_blockDiagonal]
  congr 1
  funext b
  have h := goodDiag_mul_agreeDiag_mul_goodDiag b.1 log
  rw [goodDiag, agreeDiag] at h
  rw [h, ← diagonal_smul]
  rfl

/-- **Reads are recorded, up to the read error.** A state of the program register `A` and the
hardwired register whose decompressed form is supported on databases with no empty cell whose view
through the hardwired cells holds the log (the state after decompressed reads that returned the
log) has, in the compressed basis, weight at least `1 - readError` on the databases whose view
holds the log. -/
theorem readsRecorded [AddCommGroup X] [AddCommGroup Z] {A : Type} [Fintype A] [DecidableEq A]
    (log : QueryLog (spongeOSpec X Z))
    {lh lk lk' : ℕ} (hh : readCount .h log ≤ lh) (hk : readCount .k log ≤ lk)
    (hk' : readCount .k' log ≤ lk') {σ : Matrix (A × HwReg X Z M') (A × HwReg X Z M') ℂ}
    (hσ : σ.PosSemidef)
    (hsupp : QuerySupportedOn (fun x : A × HwReg X Z M' ↦ x.2)
      {s | NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1)}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M') σ)) :
    (1 - readError X Z lh lk lk') * σ.trace.re ≤
      (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * σ).trace.re := by
  set C1 := (1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M' with hC1
  have hC : C1ᴴ = C1 := by
    rw [hC1, conjTranspose_kronecker, conjTranspose_one, conjTranspose_compressReg]
  have hCC : C1 * C1 = 1 := by
    rw [hC1, ← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  set τ := MatrixMap.conj C1 σ with hτdef
  have hτ' : τ = C1 * σ * C1 := by rw [hτdef, MatrixMap.conj_apply, hC]
  have hτpsd : τ.PosSemidef := by
    rw [hτdef, MatrixMap.conj_apply]
    exact hσ.mul_mul_conjTranspose_same C1
  set g : A × HwReg X Z M' → ℂ := fun x ↦
    if NoBotDb x.2.1 ∧ DbReg.Agrees log (hwView x.2.2.1 x.2.1) then 1 else 0 with hg
  have hG1 : (1 : Matrix A A ℂ) ⊗ₖ goodReg log = diagonal g := by
    rw [goodReg, ← diagonal_one, diagonal_kronecker_diagonal]
    simp only [one_mul, hg]
  have hτG : diagonal g * τ * diagonal g = τ := by
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : τ x y = 0
    · simp [h]
    · obtain ⟨hx, hy⟩ := hsupp x y h
      simp only [Set.mem_ofPred_eq] at hx hy
      simp [hg, hx, hy]
  have hQ : (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * σ).trace =
      (((1 : Matrix A A ℂ) ⊗ₖ (compressReg X Z M' * agreeReg log * compressReg X Z M')) *
        τ).trace := by
    have hN : (1 : Matrix A A ℂ) ⊗ₖ (compressReg X Z M' * agreeReg log * compressReg X Z M') =
        C1 * ((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * C1 := by
      rw [hC1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
    rw [hN, hτ']
    calc (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * σ).trace
        = (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * σ * (C1 * C1)).trace := by
          rw [hCC, Matrix.mul_one]
      _ = (C1 * (((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * σ * C1)).trace := by
          rw [Matrix.trace_mul_comm C1, Matrix.mul_assoc _ C1 C1]
      _ = (C1 * ((1 : Matrix A A ℂ) ⊗ₖ agreeReg log) * C1 * (C1 * σ * C1)).trace := by
          congr 1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc C1 C1, hCC, Matrix.one_mul]
  set e : HwReg X Z M' → ℂ := fun s ↦ (spongeScalar X Z (freeLog s.2.1 log) : ℂ) *
    if NoBotDb s.1 ∧ DbReg.Agrees log (hwView s.2.1 s.1) then 1 else 0 with he
  have hE : (((1 : Matrix A A ℂ) ⊗ₖ (compressReg X Z M' * agreeReg log * compressReg X Z M')) *
      τ).trace = (diagonal (fun x : A × HwReg X Z M' ↦ e x.2) * τ).trace := by
    conv_lhs => rw [← hτG]
    have hD : diagonal g * ((1 : Matrix A A ℂ) ⊗ₖ
        (compressReg X Z M' * agreeReg log * compressReg X Z M')) * diagonal g =
        diagonal fun x : A × HwReg X Z M' ↦ e x.2 := by
      rw [← hG1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
        goodReg_mul_agreeReg_mul_goodReg, ← diagonal_one, diagonal_kronecker_diagonal]
      simp only [one_mul, he]
    rw [← hD]
    set N := (1 : Matrix A A ℂ) ⊗ₖ (compressReg X Z M' * agreeReg log * compressReg X Z M')
    set Dg := diagonal g
    rw [show N * (Dg * τ * Dg) = (N * Dg * τ) * Dg by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htr : σ.trace = τ.trace := by
    rw [hτ', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hCC, Matrix.mul_one]
  rw [hQ, hE, htr]
  simp only [Matrix.trace, diag_apply, diagonal_mul, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hnn : 0 ≤ (τ x x).re := by
    have := Complex.le_def.mp (hτpsd.diag_nonneg (i := x))
    simpa using this.1
  by_cases h0 : τ x x = 0
  · simp [h0]
  · obtain ⟨hx, -⟩ := hsupp x x h0
    simp only [Set.mem_ofPred_eq] at hx
    have hs := one_sub_readError_le_spongeScalar
      ((readCount_freeLog_le x.2.2.1 .h log).trans hh)
      ((readCount_freeLog_le x.2.2.1 .k log).trans hk)
      ((readCount_freeLog_le x.2.2.1 .k' log).trans hk')
    simp only [he, hx, and_self, ↓reduceIte, mul_one, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_right hs hnn

end sandwich

end Quantum.Sponge

end
