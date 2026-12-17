module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Persistence
public import VCVio.Quantum.Oracle.Compressed.Action

@[expose] public section

/-!
# One fresh read of `h` in the compressed hardwired runtime

A runtime read `readH z upd` (`Quantum.Sponge.readKrausH`) at a *fresh* cell `z` of `h`: not
hardwired and not recorded in the compressed database (`FreshH`). On such a state the read is
exactly a classical fresh uniform draw, recorded in the database up to the compression of the
cell:

* **Agreement with the fresh draw** (`readKrausH_mul_freshProj`): on the fresh states, the Kraus
  operator of the outcome `(some x, m)` is `|X|^(-1/2)` times the compression of cell `z`
  (`compH`) after the classical record `recordH` (cell `z ↦ some x`, memory `↦ upd m (some x)`).
  The outcome `none` never occurs (`readKrausH_none_mul_freshProj`).
* **Exact uniform law** (`gram_readKrausH_fresh`, `trace_readH_fresh`): the outcome `(some x, m)`
  has weight exactly `|X|⁻¹` times the weight of the fresh states with memory `m`, with an
  arbitrary workspace `E`; `trace_readH_none_fresh`: the outcome `none` has weight zero.
* **Conditioned state and the bad projection** (`gram_recProj_readKrausH_fresh`,
  `trace_recProj_readH_fresh`, `trace_unrecProj_readH_fresh`): after outcome `x` the compressed
  database records `x` at `z` with conditional weight exactly `(1 - |X|⁻¹)²`; the bad projection
  (cell `z` not recorded with `x`) has conditional weight exactly `1 - (1 - |X|⁻¹)² ≤ 2 / |X|`.
* **Persistence** (`decProj_queryStep_readH_fresh_eq_zero`): in the decompressed basis the cell
  holds `x` exactly, which persists until a program at `z`
  (`Quantum.Sponge.forallQueries_hwDecProj_eq_zero`).
* **Iteration** (`freshProj_mul_readKrausH_mul_freshProj`, `amplify_conj_readH_fresh_ne`): a read
  at `z` keeps every other cell `z' ≠ z` fresh, so consecutive reads at distinct fresh cells are
  each an exact fresh uniform draw.
* **The runtime call** (`trace_queryStep_readH_fresh`, `trace_queryStep_readH_none_fresh`): the
  same law for the call of the read port in the hardwired runtime extended by further ports.
-/

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Stopped

open Quantum Quantum.Sponge QuantumRuntime

/-! ## One cell of a database -/

section cell

variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]

/-- The read of a free empty cell with a value outcome: `|Y|^(-1/2)` times the column of the
one-cell compression at the database recording the value. -/
theorem cellRead_some_apply_fresh (w : Database A Y) {a : A} (hw : w a = none) (y : Y)
    (D' : Database A Y) {D : Database A Y} (hD : D a = none) :
    cellRead w a (some y) D' D =
      cellAmp Y * compressAt Y a D' (Function.update D a (some y)) := by
  simp only [cellRead, hw]
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update D a (some y))]
  · rw [mul_diagonal, Quantum.compressAt_apply Y a (Function.update D a (some y)) D,
      ite_eq_left fun j hj ↦ Function.update_of_ne hj _ _]
    simp [hD, mul_comm]
  · intro k _ hk
    rw [mul_diagonal]
    by_cases hka : k a = some y
    · have hag : ¬ ∀ j, j ≠ a → k j = D j := fun hagree ↦ hk (funext fun j ↦ by
        by_cases hj : j = a
        · subst hj
          simp [hka]
        · rw [hagree j hj, Function.update_of_ne hj])
      rw [Quantum.compressAt_apply Y a k D, ite_eq_right hag, mul_zero]
    · rw [ite_eq_right hka, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The read of a free empty cell never has the outcome `none`. -/
theorem cellRead_none_apply_fresh (w : Database A Y) {a : A} (hw : w a = none)
    (D' : Database A Y) {D : Database A Y} (hD : D a = none) :
    cellRead w a none D' D = 0 := by
  simp only [cellRead, hw]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_diagonal, Quantum.compressAt_apply Y a k D]
  by_cases hka : k a = none
  · simp [hka, hD]
  · simp [hka]

end cell

/-! ## Fresh cells, the record of a draw, the compression of one cell -/

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

/-- Cell `z` of `h` is fresh: neither hardwired nor recorded in the compressed database. -/
def FreshH (z : Z) (s : HwReg X Z M) : Prop :=
  s.2.1.1 z = none ∧ s.1.1 z = none

instance (z : Z) : DecidablePred (FreshH (X := X) (M := M) z) := fun s ↦
  inferInstanceAs (Decidable (s.2.1.1 z = none ∧ s.1.1 z = none))

/-- The projector on the states whose cell `z` of `h` is fresh. -/
noncomputable def freshProj (z : Z) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun s ↦ if FreshH z s then 1 else 0

/-- The projector on the states whose cell `z` of `h` is fresh and whose memory is `m`. -/
noncomputable def freshMemProj (z : Z) (m : M) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun s ↦ if FreshH z s ∧ s.2.2 = m then 1 else 0

/-- The projector on the states whose compressed database records `x` at cell `z` of `h`. -/
noncomputable def recProj (z : Z) (x : X) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun s ↦ if s.1.1 z = some x then 1 else 0

/-- **The classical record of a fresh draw `x` at cell `z` of `h`**: the database records `x` at
`z`, the memory becomes `upd m (some x)`, the hardwired cells are unchanged. -/
def recordH (z : Z) (x : X) (upd : M → Option X → M) (s : HwReg X Z M) : HwReg X Z M :=
  ((Function.update s.1.1 z (some x), s.1.2), s.2.1, upd s.2.2 (some x))

/-- The record of a fresh draw as an operator, from the fresh states with memory `m`. -/
noncomputable def recordMat (z : Z) (x : X) (upd : M → Option X → M) (m : M) :
    Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  Matrix.of fun s' s ↦ if FreshH z s ∧ s.2.2 = m ∧ s' = recordH z x upd s then 1 else 0

/-- The compression of cell `z` of `h`, the identity on the rest of the register. -/
noncomputable def compH (z : Z) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  (compressAt X z ⊗ₖ (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ))
    ⊗ₖ (1 : Matrix (Hw X Z × M) (Hw X Z × M) ℂ)

omit [Fintype M] in
theorem recordH_injective {z : Z} {x : X} {upd : M → Option X → M} {s t : HwReg X Z M}
    (hs : FreshH z s) (ht : FreshH z t) (hm : s.2.2 = t.2.2)
    (h : recordH z x upd s = recordH z x upd t) : s = t := by
  simp only [recordH, Prod.mk.injEq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := h
  exact Prod.ext (Prod.ext (update_eq_update_iff (hs.2.trans ht.2.symm) h₁) h₂)
    (Prod.ext h₃ hm)

theorem compH_apply (z : Z) (a k : HwReg X Z M) :
    compH z a k = (if ∀ j ≠ z, a.1.1 j = k.1.1 j then cellCompress X (a.1.1 z) (k.1.1 z) else 0) *
      (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ) a.1.2 k.1.2 *
        (1 : Matrix (Hw X Z × M) (Hw X Z × M) ℂ) a.2 k.2 := by
  rw [compH, kroneckerMap_apply, kroneckerMap_apply, Quantum.compressAt_apply]

/-- Two registers with the same content at cell `z` of `h`, but different, have a zero entry of
the compression of `z`. -/
theorem compH_apply_eq_zero {z : Z} {a k : HwReg X Z M} (hne : a ≠ k)
    (hz : a.1.1 z = k.1.1 z) : compH z a k = 0 := by
  rw [compH_apply]
  by_cases hag : ∀ j ≠ z, a.1.1 j = k.1.1 j
  · have h₁ : a.1.1 = k.1.1 := funext fun j ↦ by
      by_cases hj : j = z
      · subst hj
        exact hz
      · exact hag j hj
    by_cases h₂ : a.1.2 = k.1.2
    · have h₃ : a.2 ≠ k.2 := fun h₃ ↦ hne (Prod.ext (Prod.ext h₁ h₂) h₃)
      rw [Matrix.one_apply_ne h₃, mul_zero]
    · rw [Matrix.one_apply_ne h₂, mul_zero, zero_mul]
  · rw [ite_eq_right hag, zero_mul, zero_mul]

/-- The diagonal entry of the compression of `z` at a recorded value. -/
theorem compH_apply_self {z : Z} {x : X} {a : HwReg X Z M} (ha : a.1.1 z = some x) :
    compH z a a = 1 - (Fintype.card X : ℂ)⁻¹ := by
  rw [compH_apply, ite_eq_left fun _ _ ↦ rfl, ha, cellCompress_some_some, ite_eq_left rfl,
    Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]

omit [Fintype M] [DecidableEq M] in
theorem conjTranspose_compH (z : Z) [Fintype M] [DecidableEq M] :
    (compH (X := X) (M := M) z)ᴴ = compH z := by
  rw [compH, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_compressAt,
    conjTranspose_one, conjTranspose_one]

theorem compH_mul_self [Nonempty X] (z : Z) : compH (X := X) (M := M) z * compH z = 1 := by
  rw [compH, ← mul_kronecker_mul, ← mul_kronecker_mul, compressAt_mul_self, Matrix.one_mul,
    Matrix.one_mul, one_kronecker_one, one_kronecker_one]

/-! ## Sandwiching by the record -/

/-- A column of an operator after the record. -/
theorem mul_recordMat_apply (Q : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (z : Z) (x : X)
    (upd : M → Option X → M) (m : M) (a s : HwReg X Z M) :
    (Q * recordMat z x upd m) a s =
      if FreshH z s ∧ s.2.2 = m then Q a (recordH z x upd s) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hs : FreshH z s ∧ s.2.2 = m
  · rw [ite_eq_left hs, Finset.sum_eq_single (recordH z x upd s)]
    · simp [recordMat, hs.1, hs.2]
    · intro b _ hb
      simp [recordMat, hb]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp only [recordMat, of_apply]
    rw [ite_eq_right fun h ↦ hs ⟨h.1, h.2.1⟩, mul_zero]

/-- A row of an operator before the adjoint of the record. -/
theorem conjTranspose_recordMat_mul_apply (N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (z : Z)
    (x : X) (upd : M → Option X → M) (m : M) (t b : HwReg X Z M) :
    ((recordMat z x upd m)ᴴ * N) t b =
      if FreshH z t ∧ t.2.2 = m then N (recordH z x upd t) b else 0 := by
  rw [Matrix.mul_apply]
  by_cases ht : FreshH z t ∧ t.2.2 = m
  · rw [ite_eq_left ht, Finset.sum_eq_single (recordH z x upd t)]
    · simp [recordMat, conjTranspose_apply, ht.1, ht.2]
    · intro a _ ha
      simp [recordMat, conjTranspose_apply, ha]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [recordMat, conjTranspose_apply, of_apply]
    rw [ite_eq_right fun h ↦ ht ⟨h.1, h.2.1⟩, star_zero, zero_mul]

/-- **Sandwiching by the record** reads the operator at the two records. -/
theorem recordMat_sandwich_apply (Q : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (z : Z) (x : X)
    (upd : M → Option X → M) (m : M) (t s : HwReg X Z M) :
    ((recordMat z x upd m)ᴴ * Q * recordMat z x upd m) t s =
      if (FreshH z t ∧ t.2.2 = m) ∧ (FreshH z s ∧ s.2.2 = m) then
        Q (recordH z x upd t) (recordH z x upd s) else 0 := by
  rw [Matrix.mul_assoc, conjTranspose_recordMat_mul_apply, mul_recordMat_apply]
  by_cases ht : FreshH z t ∧ t.2.2 = m <;> by_cases hs : FreshH z s ∧ s.2.2 = m <;>
    simp [ht, hs]

/-- Two records from fresh states with memory `m` agree only for equal states. -/
theorem recordH_eq_iff {z : Z} {x : X} {upd : M → Option X → M} {m : M} {s t : HwReg X Z M}
    (ht : FreshH z t ∧ t.2.2 = m) (hs : FreshH z s ∧ s.2.2 = m) :
    recordH z x upd t = recordH z x upd s ↔ t = s :=
  ⟨recordH_injective ht.1 hs.1 (ht.2.trans hs.2.symm), fun h ↦ h ▸ rfl⟩

/-- **The record is an isometry from the fresh states with memory `m`.** -/
theorem conjTranspose_recordMat_mul_self (z : Z) (x : X) (upd : M → Option X → M) (m : M) :
    (recordMat z x upd m)ᴴ * recordMat z x upd m = freshMemProj z m := by
  ext t s
  rw [← Matrix.mul_one (recordMat z x upd m)ᴴ, recordMat_sandwich_apply, freshMemProj,
    diagonal_apply]
  by_cases ht : FreshH z t ∧ t.2.2 = m <;> by_cases hs : FreshH z s ∧ s.2.2 = m
  · rw [ite_eq_left ⟨ht, hs⟩, ite_eq_left ht, Matrix.one_apply]
    by_cases hts : t = s
    · rw [ite_eq_left hts, ite_eq_left (hts ▸ rfl)]
    · rw [ite_eq_right hts, ite_eq_right fun h ↦ hts ((recordH_eq_iff ht hs).mp h)]
  · rw [ite_eq_right fun h ↦ hs h.2, ite_eq_right fun h : t = s ↦ hs (h ▸ ht)]
  · rw [ite_eq_right fun h ↦ ht h.1, ite_eq_right fun h : t = s ↦ ht (h ▸ hs)]
  · rw [ite_eq_right fun h ↦ ht h.1]
    by_cases hts : t = s
    · rw [ite_eq_left hts, ite_eq_right ht]
    · rw [ite_eq_right hts]

/-! ## One read at a fresh cell -/

/-- The entry of a read of `h` with a value outcome at a fresh column. -/
theorem readKrausH_some_apply_fresh (z : Z) (upd : M → Option X → M) (x : X) (m : M)
    (s' : HwReg X Z M) {s : HwReg X Z M} (hs : FreshH z s) :
    readKrausH z upd (some x, m) s' s =
      if s.2.2 = m ∧ s'.2 = (s.2.1, upd m (some x)) then
        cellAmp X * compressAt X z s'.1.1 (Function.update s.1.1 z (some x)) *
          (1 : Matrix (Database X Z × Database X Z) (Database X Z × Database X Z) ℂ) s'.1.2 s.1.2
      else 0 := by
  simp only [readKrausH, clsKraus_apply]
  by_cases h : s.2.2 = m ∧ s'.2 = (s.2.1, upd m (some x))
  · rw [ite_eq_left h, ite_eq_left h, kroneckerMap_apply, cellRead_some_apply_fresh _ hs.1 _ _ hs.2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The entry of a read of `h` with the outcome `none` at a fresh column vanishes. -/
theorem readKrausH_none_apply_fresh (z : Z) (upd : M → Option X → M) (m : M)
    (s' : HwReg X Z M) {s : HwReg X Z M} (hs : FreshH z s) :
    readKrausH z upd (none, m) s' s = 0 := by
  simp only [readKrausH, clsKraus_apply]
  split_ifs
  · rw [kroneckerMap_apply, cellRead_none_apply_fresh _ hs.1 _ hs.2, zero_mul]
  · rfl

/-- **Agreement with the fresh draw.** On the fresh states, the read of `h` at `z` with outcome
`(some x, m)` is `|X|^(-1/2)` times the compression of cell `z` after the classical record of the
draw `x` from the states with memory `m`. -/
theorem readKrausH_mul_freshProj (z : Z) (upd : M → Option X → M) (x : X) (m : M) :
    readKrausH z upd (some x, m) * freshProj z =
      cellAmp X • (compH z * recordMat z x upd m) := by
  ext s' s
  rw [freshProj, mul_diagonal, Matrix.smul_apply, mul_recordMat_apply, smul_eq_mul]
  by_cases hs : FreshH z s
  · rw [ite_eq_left hs, mul_one, readKrausH_some_apply_fresh z upd x m s' hs]
    by_cases hm : s.2.2 = m
    · rw [ite_eq_left (show FreshH z s ∧ s.2.2 = m from ⟨hs, hm⟩), compH, kroneckerMap_apply,
        kroneckerMap_apply]
      by_cases h2 : s'.2 = (s.2.1, upd m (some x)) <;> simp [h2, Matrix.one_apply, recordH, hm]
    · rw [ite_eq_right fun h ↦ hm h.1, ite_eq_right fun h ↦ hm h.2, mul_zero]
  · rw [ite_eq_right hs, mul_zero, ite_eq_right fun h ↦ hs h.1, mul_zero]

/-- The outcome `none` never occurs on the fresh states. -/
theorem readKrausH_none_mul_freshProj (z : Z) (upd : M → Option X → M) (m : M) :
    readKrausH z upd (none, m) * freshProj (X := X) (M := M) z = 0 := by
  ext s' s
  rw [freshProj, mul_diagonal, Matrix.zero_apply]
  by_cases hs : FreshH z s
  · rw [readKrausH_none_apply_fresh z upd m s' hs, zero_mul]
  · rw [ite_eq_right hs, mul_zero]

/-- **Exact uniform fresh read.** On the fresh states, the Gram operator of the outcome
`(some x, m)` is `|X|⁻¹` times the projector on the fresh states with memory `m`. -/
theorem gram_readKrausH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X) (m : M) :
    (readKrausH z upd (some x, m) * freshProj z)ᴴ * (readKrausH z upd (some x, m) * freshProj z) =
      (Fintype.card X : ℂ)⁻¹ • freshMemProj z m := by
  rw [readKrausH_mul_freshProj, conjTranspose_smul, star_cellAmp, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, cellAmp_mul_self, conjTranspose_mul, conjTranspose_compH,
    Matrix.mul_assoc, ← Matrix.mul_assoc (compH z), compH_mul_self, Matrix.one_mul,
    conjTranspose_recordMat_mul_self]

/-- An operator whose entries at the records of fresh states with memory `m` are `c` on the
diagonal and `0` off it is sandwiched by the record into `c` times the fresh projector. -/
theorem recordMat_sandwich_eq_smul {Q : Matrix (HwReg X Z M) (HwReg X Z M) ℂ} {z : Z} {x : X}
    {upd : M → Option X → M} {m : M} {c : ℂ}
    (hQ : ∀ t s, FreshH z t ∧ t.2.2 = m → FreshH z s ∧ s.2.2 = m →
      Q (recordH z x upd t) (recordH z x upd s) = if t = s then c else 0) :
    (recordMat z x upd m)ᴴ * Q * recordMat z x upd m = c • freshMemProj z m := by
  ext t s
  rw [recordMat_sandwich_apply, Matrix.smul_apply, freshMemProj, diagonal_apply, smul_eq_mul]
  by_cases ht : FreshH z t ∧ t.2.2 = m <;> by_cases hs : FreshH z s ∧ s.2.2 = m
  · rw [ite_eq_left ⟨ht, hs⟩, hQ t s ht hs]
    by_cases hts : t = s
    · rw [ite_eq_left hts, ite_eq_left hts, ite_eq_left ht, mul_one]
    · rw [ite_eq_right hts, ite_eq_right hts, mul_zero]
  · rw [ite_eq_right fun h ↦ hs h.2, ite_eq_right fun h : t = s ↦ hs (h ▸ ht), mul_zero]
  · rw [ite_eq_right fun h ↦ ht h.1, ite_eq_right fun h : t = s ↦ ht (h ▸ hs), mul_zero]
  · rw [ite_eq_right fun h ↦ ht h.1]
    by_cases hts : t = s
    · rw [ite_eq_left hts, ite_eq_right ht, mul_zero]
    · rw [ite_eq_right hts, mul_zero]

/-- The decompressed-in-one-cell event "cell `z` records `x`", at two registers recording `x`. -/
theorem compH_recProj_compH_apply {z : Z} {x : X} {a b : HwReg X Z M} (ha : a.1.1 z = some x)
    (hb : b.1.1 z = some x) :
    (compH z * recProj z x * compH z : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) a b =
      if a = b then (1 - (Fintype.card X : ℂ)⁻¹) ^ 2 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [recProj, mul_diagonal, ite_eq_left ha, mul_one, compH_apply_self ha]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, compH_apply_self ha, sq]
    · rw [ite_eq_right hab, compH_apply_eq_zero hab (ha.trans hb.symm), mul_zero]
  · intro k _ hka
    rw [recProj, mul_diagonal]
    by_cases hk : k.1.1 z = some x
    · rw [compH_apply_eq_zero (Ne.symm hka) (ha.trans hk.symm), zero_mul, zero_mul]
    · rw [ite_eq_right hk, mul_zero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

omit [Fintype M] in
theorem recordH_cell (z : Z) (x : X) (upd : M → Option X → M) (s : HwReg X Z M) :
    (recordH z x upd s).1.1 z = some x := by
  simp [recordH]

/-- **The conditioned state records the draw.** After the outcome `(some x, m)` from the fresh
states, the compressed database records `x` at `z` with weight exactly `(1 - |X|⁻¹)²` times the
weight of the outcome. -/
theorem gram_recProj_readKrausH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X)
    (m : M) :
    (readKrausH z upd (some x, m) * freshProj z)ᴴ * recProj z x *
        (readKrausH z upd (some x, m) * freshProj z) =
      ((Fintype.card X : ℂ)⁻¹ * (1 - (Fintype.card X : ℂ)⁻¹) ^ 2) • freshMemProj z m := by
  have hQ : ∀ t s, FreshH z t ∧ t.2.2 = m → FreshH z s ∧ s.2.2 = m →
      (compH z * recProj z x * compH z : Matrix (HwReg X Z M) (HwReg X Z M) ℂ)
        (recordH z x upd t) (recordH z x upd s) =
        if t = s then (1 - (Fintype.card X : ℂ)⁻¹) ^ 2 else 0 := fun t s ht hs ↦ by
    rw [compH_recProj_compH_apply (recordH_cell z x upd t) (recordH_cell z x upd s)]
    by_cases hts : t = s
    · rw [ite_eq_left ((recordH_eq_iff ht hs).mpr hts), ite_eq_left hts]
    · rw [ite_eq_right fun h ↦ hts ((recordH_eq_iff ht hs).mp h), ite_eq_right hts]
  rw [readKrausH_mul_freshProj, conjTranspose_smul, star_cellAmp, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, cellAmp_mul_self, conjTranspose_mul,
    conjTranspose_compH,
    show (recordMat z x upd m)ᴴ * compH z * recProj z x * (compH z * recordMat z x upd m) =
      (recordMat z x upd m)ᴴ * (compH z * recProj z x * compH z) * recordMat z x upd m by
        simp only [Matrix.mul_assoc],
    recordMat_sandwich_eq_smul hQ, smul_smul]

/-- **The bad projection.** After the outcome `(some x, m)` from the fresh states, the compressed
database fails to record `x` at `z` with weight exactly `1 - (1 - |X|⁻¹)²` times the weight of the
outcome. -/
theorem gram_unrecProj_readKrausH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X)
    (m : M) :
    (readKrausH z upd (some x, m) * freshProj z)ᴴ * (1 - recProj z x) *
        (readKrausH z upd (some x, m) * freshProj z) =
      ((Fintype.card X : ℂ)⁻¹ * (1 - (1 - (Fintype.card X : ℂ)⁻¹) ^ 2)) • freshMemProj z m := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, gram_readKrausH_fresh,
    gram_recProj_readKrausH_fresh, ← sub_smul]
  congr 1
  ring

/-- The conditional bad weight is at most `2 / |X|`. -/
theorem one_sub_one_sub_inv_sq_le (N : ℕ) :
    1 - (1 - (N : ℝ)⁻¹) ^ 2 ≤ 2 * (N : ℝ)⁻¹ := by
  nlinarith [sq_nonneg ((N : ℝ)⁻¹)]

/-! ## Iteration: other cells stay fresh -/

/-- **A read at `z` keeps every other cell fresh**, whatever the outcome. -/
theorem freshProj_mul_readKrausH_mul_freshProj {z z' : Z} (hz : z' ≠ z) (upd : M → Option X → M)
    (r : Option X × M) :
    freshProj z' * readKrausH z upd r * freshProj z' = readKrausH z upd r * freshProj z' := by
  ext s' s
  rw [freshProj, mul_diagonal, diagonal_mul, mul_diagonal]
  by_cases hK : readKrausH z upd r s' s = 0
  · simp [hK]
  · by_cases hs : FreshH z' s
    · have hs' : FreshH z' s' := by
        simp only [readKrausH, clsKraus_apply] at hK
        split_ifs at hK with hc
        · rw [kroneckerMap_apply] at hK
          have hW : s'.2.1 = s.2.1 := by rw [hc.2]
          have hD := cellRead_apply_ne_zero (left_ne_zero_of_mul hK) z' hz
          exact ⟨by rw [hW]; exact hs.1, by rw [hD]; exact hs.2⟩
        · exact absurd rfl hK
      rw [ite_eq_left hs, ite_eq_left hs', one_mul]
    · rw [ite_eq_right hs, mul_zero, mul_zero]

/-! ## With a workspace -/

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- Two Kraus maps framed by a workspace compose. -/
theorem amplify_conj_conj {α β γ E : Type} [Fintype α] [Fintype β] (A : Matrix γ β ℂ)
    (B : Matrix β α ℂ) (ρ : Matrix (α × E) (α × E) ℂ) :
    (MatrixMap.conj A).amplify E ((MatrixMap.conj B).amplify E ρ) =
      (MatrixMap.conj (A * B)).amplify E ρ := by
  rw [MatrixMap.conj_mul, MatrixMap.amplify_comp, LinearMap.comp_apply]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- Support in a projector `W` gives support in any `V` with `V W = W`. -/
theorem amplify_conj_eq_of_mul_eq {α E : Type} [Fintype α] {V W : Matrix α α ℂ} (hVW : V * W = W)
    {ρ : Matrix (α × E) (α × E) ℂ} (hρ : (MatrixMap.conj W).amplify E ρ = ρ) :
    (MatrixMap.conj V).amplify E ρ = ρ := by
  rw [← hρ, amplify_conj_conj, hVW]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- **Weights after a Kraus step, with a workspace.** On an operator supported in `W`, the weight
of `Q` after the Kraus map of `K` is the weight of `(K W)ᴴ Q (K W)` before. -/
theorem trace_kron_one_mul_amplify_conj {α β E : Type} [Fintype α] [Fintype β] [Fintype E]
    [DecidableEq E] (K : Matrix β α ℂ) {W : Matrix α α ℂ} (Q : Matrix β β ℂ)
    {ρ : Matrix (α × E) (α × E) ℂ} (hρ : (MatrixMap.conj W).amplify E ρ = ρ) :
    ((Q ⊗ₖ (1 : Matrix E E ℂ)) * (MatrixMap.conj K).amplify E ρ).trace =
      ((((K * W)ᴴ * Q * (K * W)) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace := by
  have hL : ((K * W) ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (Q ⊗ₖ (1 : Matrix E E ℂ)) *
      ((K * W) ⊗ₖ (1 : Matrix E E ℂ)) = ((K * W)ᴴ * Q * (K * W)) ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one]
  conv_lhs => rw [← hρ]
  rw [amplify_conj_conj, MatrixMap.amplify_conj, MatrixMap.conj_apply, ← hL, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem hwReadKraus_readH (z : Z) (upd : M → Option X → M) (r : Option X × M) :
    hwReadKraus (.readH z upd) r = (1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausH z upd r :=
  rfl

/-- The weight of an event after a read of `h` at a fresh cell, from its Gram operator. -/
theorem trace_readH_fresh_of_gram (z : Z) (upd : M → Option X → M) (r : Option X × M)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ)
    (Q P : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (c : ℂ)
    (hQ : (readKrausH z upd r * freshProj z)ᴴ * Q * (readKrausH z upd r * freshProj z) = c • P) :
    ((((1 : Matrix Unit Unit ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix E E ℂ)) *
        (MatrixMap.conj (hwReadKraus (.readH z upd) r)).amplify E ρ).trace =
      c * ((((1 : Matrix Unit Unit ℂ) ⊗ₖ P) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace := by
  rw [trace_kron_one_mul_amplify_conj _ _ hρ, hwReadKraus_readH, ← mul_kronecker_mul,
    Matrix.mul_one (1 : Matrix Unit Unit ℂ), conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one]
  rw [hQ, kronecker_smul, smul_kronecker, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Exact uniform fresh read, with a workspace.** On an operator whose cell `z` of `h` is fresh,
the read outcome `(some x, m)` has weight `|X|⁻¹` times the weight of memory `m`. -/
theorem trace_readH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X) (m : M)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ) :
    ((MatrixMap.conj (hwReadKraus (.readH z upd) (some x, m))).amplify E ρ).trace =
      (Fintype.card X : ℂ)⁻¹ *
        ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshMemProj z m) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace := by
  rw [← trace_readH_fresh_of_gram z upd (some x, m) hρ 1 _ _ (by
    rw [Matrix.mul_one]; exact gram_readKrausH_fresh z upd x m), one_kronecker_one,
    one_kronecker_one, Matrix.one_mul]

/-- On an operator whose cell `z` of `h` is fresh, the read outcome `none` has weight zero. -/
theorem trace_readH_none_fresh (z : Z) (upd : M → Option X → M) (m : M)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ) :
    ((MatrixMap.conj (hwReadKraus (.readH z upd) (none, m))).amplify E ρ).trace = 0 := by
  have h := trace_readH_fresh_of_gram z upd (none, m) hρ 1 0 0 (by
    rw [readKrausH_none_mul_freshProj]
    simp)
  rwa [one_kronecker_one, one_kronecker_one, Matrix.one_mul, zero_mul] at h

/-- **The recorded weight of the conditioned state, with a workspace.** -/
theorem trace_recProj_readH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X) (m : M)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ) :
    ((((1 : Matrix Unit Unit ℂ) ⊗ₖ recProj z x) ⊗ₖ (1 : Matrix E E ℂ)) *
        (MatrixMap.conj (hwReadKraus (.readH z upd) (some x, m))).amplify E ρ).trace =
      ((Fintype.card X : ℂ)⁻¹ * (1 - (Fintype.card X : ℂ)⁻¹) ^ 2) *
        ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshMemProj z m) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace :=
  trace_readH_fresh_of_gram z upd (some x, m) hρ _ _ _ (gram_recProj_readKrausH_fresh z upd x m)

/-- **The bad projection of the conditioned state, with a workspace**: the weight on which the
compressed database does not record the draw. -/
theorem trace_unrecProj_readH_fresh [Nonempty X] (z : Z) (upd : M → Option X → M) (x : X) (m : M)
    {E : Type} [Fintype E] [DecidableEq E]
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ) :
    ((((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 - recProj z x)) ⊗ₖ (1 : Matrix E E ℂ)) *
        (MatrixMap.conj (hwReadKraus (.readH z upd) (some x, m))).amplify E ρ).trace =
      ((Fintype.card X : ℂ)⁻¹ * (1 - (1 - (Fintype.card X : ℂ)⁻¹) ^ 2)) *
        ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshMemProj z m) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace :=
  trace_readH_fresh_of_gram z upd (some x, m) hρ _ _ _ (gram_unrecProj_readKrausH_fresh z upd x m)

/-- **Iteration with a workspace.** A read at `z` keeps an operator supported where `z' ≠ z` is
fresh supported there. -/
theorem amplify_conj_readH_fresh_ne {z z' : Z} (hz : z' ≠ z) (upd : M → Option X → M)
    (r : Option X × M) {E : Type}
    {ρ : Matrix ((Unit × HwReg X Z M) × E) ((Unit × HwReg X Z M) × E) ℂ}
    (hρ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z')).amplify E ρ = ρ) :
    (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z')).amplify E
        ((MatrixMap.conj (hwReadKraus (.readH z upd) r)).amplify E ρ) =
      (MatrixMap.conj (hwReadKraus (.readH z upd) r)).amplify E ρ := by
  have h : ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z') * hwReadKraus (.readH z upd) r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z') =
        hwReadKraus (.readH z upd) r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z') := by
    rw [hwReadKraus_readH, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, freshProj_mul_readKrausH_mul_freshProj hz]
  conv_lhs => rw [← hρ]
  rw [amplify_conj_conj, amplify_conj_conj, h, ← amplify_conj_conj, hρ]

/-! ## The call of the read port -/

/-- Fresh states have a free read cell. -/
theorem free_mul_freshProj (z : Z) (upd : M → Option X → M) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ
        diagonal fun s : HwReg X Z M ↦ if (HwRead.readH z upd).Free s.2 then 1 else 0) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z) = (1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z := by
  rw [← mul_kronecker_mul, Matrix.one_mul, freshProj, diagonal_mul_diagonal]
  congr 1
  congr 1
  funext s
  by_cases hs : FreshH z s
  · rw [ite_eq_left hs, ite_eq_left (show (HwRead.readH z upd).Free s.2 from hs.1), one_mul]
  · rw [ite_eq_right hs, mul_zero]

section runtime

variable [AddCommGroup X] [AddCommGroup Z]

/-- The weight of a branch of a call of a read port: the weight of its Kraus map on the relabelled
operator, framed by the workspace. -/
theorem trace_queryStep_read {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (c : HwRead X Z M) (r : ((hwSpec X Z M).sum t).Result (.inl (.inl (.inr c)))) {B : QReg}
    (E' : QReg) (ℓ : B ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr c))) × E')
    (ρ : Matrix (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)
      (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D) ℂ) :
    ((((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep (.inl (.inl (.inr c))) E'
        ℓ).branch r ρ).trace =
      ((MatrixMap.conj (hwReadKraus c r)).amplify E'
        ((SubInstrument.relabel (queryEquivIn ℓ
          ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ)).trace := by
  have hb : (((spongeHardwiredRuntime X Z W₀ m₀).extend step).step
      (.inl (.inl (.inr c)))).branch r = MatrixMap.conj (hwReadKraus c r) :=
    spongeHardwiredRuntime_step_read W₀ m₀ c r
  rw [queryStep_branch_apply, SubInstrument.trace_relabel_branch_apply,
    DSubInstrument.branch_frame_apply, hb]
  rfl

/-- **Exact uniform fresh read at the call.** In the hardwired runtime extended by `step`, a call
of `readH z upd` presented an operator whose cell `z` of `h` is fresh (with any workspace `E'`)
has outcome `(some x, m)` with weight `|X|⁻¹` times the weight of memory `m`. -/
theorem trace_queryStep_readH_fresh {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (z : Z) (upd : M → Option X → M) (x : X) (m : M) {B : QReg} (E' : QReg)
    (ℓ : B ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : Matrix (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)
      (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D) ℂ)
    (hσ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E'
          ((SubInstrument.relabel (queryEquivIn ℓ
            ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) =
        (SubInstrument.relabel (queryEquivIn ℓ
          ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) :
    ((((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep (.inl (.inl (.inr (.readH z upd))))
        E' ℓ).branch (some x, m) ρ).trace =
      (Fintype.card X : ℂ)⁻¹ *
        ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshMemProj (X := X) z m) ⊗ₖ (1 : Matrix E' E' ℂ)) *
          show Matrix ((Unit × HwReg X Z M) × E') ((Unit × HwReg X Z M) × E') ℂ from
            (SubInstrument.relabel (queryEquivIn ℓ
              ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ).trace :=
  (trace_queryStep_read W₀ m₀ step (.readH z upd) (some x, m) E' ℓ ρ).trans
    (trace_readH_fresh z upd x m hσ)

/-- At the call of `readH z upd` on a fresh cell, the outcome `none` has weight zero. -/
theorem trace_queryStep_readH_none_fresh {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (z : Z) (upd : M → Option X → M) (m : M) {B : QReg} (E' : QReg)
    (ℓ : B ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : Matrix (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)
      (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D) ℂ)
    (hσ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E'
          ((SubInstrument.relabel (queryEquivIn ℓ
            ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) =
        (SubInstrument.relabel (queryEquivIn ℓ
          ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) :
    ((((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep (.inl (.inl (.inr (.readH z upd))))
        E' ℓ).branch (none, m) ρ).trace = 0 :=
  (trace_queryStep_read W₀ m₀ step (.readH z upd) (none, m) E' ℓ ρ).trans
    (trace_readH_none_fresh z upd m hσ)

/-- **Persistence of the draw.** After the call of `readH z upd` on a fresh cell with outcome
`(some x, m)`, the decompressed cell `z` of `h` holds `x` exactly: the decompressed event
"cell `z` does not hold `x`" has weight zero, which persists until a program at `z`
(`Quantum.Sponge.forallQueries_hwDecProj_eq_zero`). -/
theorem decProj_queryStep_readH_fresh_eq_zero {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z)
    (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (z : Z) (upd : M → Option X → M) (x : X) (m : M) {B : QReg} (E' : QReg)
    (ℓ : B ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : Matrix (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)
      (B × ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D) ℂ)
    (hσ : (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E'
          ((SubInstrument.relabel (queryEquivIn ℓ
            ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) =
        (SubInstrument.relabel (queryEquivIn ℓ
          ((spongeHardwiredRuntime X Z W₀ m₀).extend step).D)).branch () ρ) :
    (MatrixMap.conj (hwDecProj {s : HwReg X Z M | s.1.1 z ≠ some x})).amplifyLeft _
      ((((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep
        (.inl (.inl (.inr (.readH z upd)))) E' ℓ).branch (some x, m) ρ) = 0 :=
  conj_queryStep_read_eq_zero W₀ m₀ step _ (fun D ↦ D.1 z ≠ some x) (fun _ ↦ Iff.rfl)
    (.readH z upd) (some x, m) (fun _ hD hF ↦ hF hD) E' ℓ ρ
    (amplify_conj_eq_of_mul_eq (free_mul_freshProj z upd) hσ)

end runtime

end leanSphincs.QuantumGame.Stopped
