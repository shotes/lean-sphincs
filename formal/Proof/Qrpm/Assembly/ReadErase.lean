module

public import Proof.Qrpm.Assembly.FixedSplitQrpm
public import Proof.Qrom.Assembly.TrialDec
public import Proof.Quantum.Sponge.Oracle.Hardwired.Persistence

@[expose] public section

/-!
# Erasing a held read: the empty-column amplitude

A cell whose decompressed content is a fixed value `v` has compressed content `⊥` with amplitude
`⟨⊥|C|v⟩ = |Y|^(-1/2)` only. So any projection requiring the compressed cell to be empty keeps at
most `1/|Y|` of the weight:

* **One cell** (`cellFix_mul_conjBot_mul`): `Πᵥ (C Π⊥ C) Πᵥ = |Y|⁻¹ Πᵥ`.
* **A register** (`trace_liftCell_bot`): for an involution `C` acting on the split cell as the
  one-cell compression, `tr(Π⊥ σ) = |Y|⁻¹ tr σ` whenever `C σ C` holds the value `v` at the cell.
* **The three kinds of cells** (`trace_botH`, `trace_botK`, `trace_botK'`) and, on substates
  (`wt_retain_le_h`, `wt_retain_le_k`, `wt_retain_le_k'`): if `Trial.DSupp {s | cell s = some v} ρ`
  and every state of `G` has the compressed cell empty, `wt (Cut.retain G ρ) ≤ |Y|⁻¹ wt ρ`
  (`|Y| = |X|` for cells of `h`, `|Z|` for cells of `k`, `k'`).
* **Clear projections overlapping a held registry** (`wt_retain_clear_le_of_not_clean`): when the
  window of `(m, w)` is not clean for `B` (`¬FixedSplit.Clean`) and the decompressed support fixes
  every cell of `B` (`CellsFixed B S`, `Trial.DSupp S ρ`), the clear projection keeps at most
  `max |X|⁻¹ |Z|⁻¹` of the weight: its states have an empty compressed cell of `B`
  (`clear_cells_none`).
-/

open Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumGame.Qrpm.ReadErase

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid StaticWave

/-! ## One cell -/

section cell

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The empty-column amplitude on one cell**: `Πᵥ (C Π⊥ C) Πᵥ = |Y|⁻¹ Πᵥ`. -/
theorem cellFix_mul_conjBot_mul (v : Y) :
    cellIndProj (· = some v) *
        (cellCompress Y * cellIndProj (· = (none : Option Y)) * cellCompress Y) *
      cellIndProj (· = some v) = (Fintype.card Y : ℂ)⁻¹ • cellIndProj (· = some v) := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [cellIndProj]
  rw [mul_diagonal, diagonal_mul]
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · by_cases ha : a = v
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp [diagonal_apply, Matrix.mul_apply, cellAmp_mul_self]
      · simp [hb, Ne.symm hb]
    · simp [diagonal_apply, ha]

end cell

/-! ## A register -/

/-- **The empty-column amplitude on a register.** Let `e` split a cell off the register and `C` be
an involution acting on the cell as the one-cell compression around the empty-cell projector. If
`C σ C` holds the value `v` at the cell, the empty-cell weight of `σ` is `|Y|⁻¹ tr σ`. -/
theorem trace_liftCell_bot {N Y R : Type} [Fintype N] [DecidableEq N] [Fintype Y] [DecidableEq Y]
    (e : N ≃ Option Y × R) {C : Matrix N N ℂ} (hCC : C * C = 1)
    (hCPC : C * liftCell e (cellIndProj (· = (none : Option Y))) * C =
      liftCell e (cellCompress Y * cellIndProj (· = (none : Option Y)) * cellCompress Y))
    (v : Y) {σ : Matrix N N ℂ}
    (hfix : ∀ a b, (C * σ * C) a b ≠ 0 → (e a).1 = some v ∧ (e b).1 = some v) :
    (liftCell e (cellIndProj (· = (none : Option Y))) * σ).trace =
      (Fintype.card Y : ℂ)⁻¹ * σ.trace := by
  set Pb := liftCell e (cellIndProj (· = (none : Option Y))) with hPb
  set Q := liftCell e (cellIndProj (· = some v)) with hQ
  set L := liftCell e (cellCompress Y * cellIndProj (· = (none : Option Y)) * cellCompress Y)
  set σ' := C * σ * C with hσ'
  have hcomp : (Pb * σ).trace = (C * Pb * C * σ').trace := by
    have h : C * Pb * C * (C * σ * C) = C * (Pb * σ) * C := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc C C (σ * C), hCC, Matrix.one_mul]
    rw [hσ', h, Matrix.trace_mul_comm (C * (Pb * σ)) C, ← Matrix.mul_assoc C C (Pb * σ), hCC,
      Matrix.one_mul]
  have htr : σ.trace = σ'.trace := by
    rw [hσ', Matrix.trace_mul_comm (C * σ) C, ← Matrix.mul_assoc C C σ, hCC, Matrix.one_mul]
  have hQd : Q = diagonal fun a ↦ if (e a).1 = some v then 1 else 0 := liftCell_diagonal e _
  have hQl : Q * σ' = σ' := by
    rw [hQd]
    ext a b
    rw [diagonal_mul]
    by_cases h : σ' a b = 0
    · rw [h, mul_zero]
    · rw [ite_eq_left (hfix a b h).1, one_mul]
  have hQr : σ' * Q = σ' := by
    rw [hQd]
    ext a b
    rw [mul_diagonal]
    by_cases h : σ' a b = 0
    · rw [h, zero_mul]
    · rw [ite_eq_left (hfix a b h).2, mul_one]
  rw [hcomp, hCPC, htr]
  calc (L * σ').trace = (L * (Q * σ' * Q)).trace := by rw [hQl, hQr]
    _ = (Q * L * Q * σ').trace := by
      rw [show L * (Q * σ' * Q) = L * Q * σ' * Q by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Q * (L * Q * σ') = Q * L * Q * σ' by
          simp only [Matrix.mul_assoc]]
    _ = (((Fintype.card Y : ℂ)⁻¹ • Q) * σ').trace := by
      rw [hQ, liftCell_mul, liftCell_mul, cellFix_mul_conjBot_mul, liftCell_smul]
    _ = (Fintype.card Y : ℂ)⁻¹ * σ'.trace := by
      rw [Matrix.smul_mul, hQl, Matrix.trace_smul, smul_eq_mul]

/-! ## The cells of the hardwired register -/

section kinds

variable {X Z M n : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Fintype M] [DecidableEq M] [Fintype n] [DecidableEq n]

/-- **The empty weight at a held cell `z` of `h`** is `|X|⁻¹` of the trace. -/
theorem trace_botH (z : Z) (v : X) {σ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (hfix : QuerySupportedOn (fun a : n × HwReg X Z M ↦ a.2) {s | s.1.1 z = some v}
      (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M) σ)) :
    (((1 : Matrix n n ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦ if s.1.1 z = none then 1 else 0) *
      σ).trace = (Fintype.card X : ℂ)⁻¹ * σ.trace := by
  rw [one_kron_diagonal_eq_liftCell (n := n) (lensH n M z) (fun s ↦ s.1.1 z) (fun _ ↦ rfl)
    fun o ↦ if o = none then 1 else 0]
  refine trace_liftCell_bot (lensH n M z) one_kron_compressReg_mul_self (conj_lensH z _) v
    fun a b h ↦ ?_
  rw [MatrixMap.conj_apply, conjTranspose_one_kron_compressReg] at hfix
  exact hfix a b h

/-- **The empty weight at a held cell `x` of `k`** is `|Z|⁻¹` of the trace. -/
theorem trace_botK (x : X) (v : Z) {σ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (hfix : QuerySupportedOn (fun a : n × HwReg X Z M ↦ a.2) {s | s.1.2.1 x = some v}
      (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M) σ)) :
    (((1 : Matrix n n ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦ if s.1.2.1 x = none then 1 else 0) *
      σ).trace = (Fintype.card Z : ℂ)⁻¹ * σ.trace := by
  rw [one_kron_diagonal_eq_liftCell (n := n) (lensK n M x) (fun s ↦ s.1.2.1 x) (fun _ ↦ rfl)
    fun o ↦ if o = none then 1 else 0]
  refine trace_liftCell_bot (lensK n M x) one_kron_compressReg_mul_self (conj_lensK x _) v
    fun a b h ↦ ?_
  rw [MatrixMap.conj_apply, conjTranspose_one_kron_compressReg] at hfix
  exact hfix a b h

/-- **The empty weight at a held cell `x` of `k'`** is `|Z|⁻¹` of the trace. -/
theorem trace_botK' (x : X) (v : Z) {σ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (hfix : QuerySupportedOn (fun a : n × HwReg X Z M ↦ a.2) {s | s.1.2.2 x = some v}
      (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M) σ)) :
    (((1 : Matrix n n ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦ if s.1.2.2 x = none then 1 else 0) *
      σ).trace = (Fintype.card Z : ℂ)⁻¹ * σ.trace := by
  rw [one_kron_diagonal_eq_liftCell (n := n) (lensK' n M x) (fun s ↦ s.1.2.2 x) (fun _ ↦ rfl)
    fun o ↦ if o = none then 1 else 0]
  refine trace_liftCell_bot (lensK' n M x) one_kron_compressReg_mul_self (conj_lensK' x _) v
    fun a b h ↦ ?_
  rw [MatrixMap.conj_apply, conjTranspose_one_kron_compressReg] at hfix
  exact hfix a b h

variable [Nonempty X] [Nonempty Z]

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
theorem dsupp_conj {S : Set (HwReg X Z M)} {σ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (h : Qrom.Assembly.Trial.DSupp S σ) :
    QuerySupportedOn (fun a : n × HwReg X Z M ↦ a.2) S
      (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M) σ) := by
  unfold Qrom.Assembly.Trial.DSupp Qrom.Assembly.Trial.Supp Qrom.Assembly.Trial.dec at h
  rwa [MatrixMap.amplifyLeft_conj] at h

omit [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z] in
/-- The weight of a projection inside the empty set of a cell, as a trace. -/
theorem wt_retain_le_trace {inst : DecidableEq (n × HwReg X Z M)}
    {G E : Set (n × HwReg X Z M)} (hG : G ⊆ E)
    (ρ : SubState (n × HwReg X Z M)) :
    Cut.wt (@Cut.retain _ _ inst G ρ) ≤ ENNReal.ofReal (setProj E * ρ.matrix).trace.re := by
  rw [@Cut.wt_retain _ _ inst G ρ, ofReal_trace_setProj_mul _ ρ.posSemidef]
  exact Finset.sum_le_sum fun a _ ↦ Set.indicator_le_indicator_of_subset hG (fun _ ↦ by simp) a

omit [AddCommGroup X] [AddCommGroup Z] [Fintype M] [Fintype n] [Nonempty X] [Nonempty Z] in
theorem setProj_cell {Y : Type} (cell : HwReg X Z M → Option Y) :
    setProj {a : n × HwReg X Z M | cell a.2 = none} =
      (1 : Matrix n n ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦ if cell s = none then 1 else 0 := by
  rw [setProj, ← diagonal_one, diagonal_kronecker_diagonal]
  congr 1
  funext a
  by_cases h : cell a.2 = none <;> simp [h]

omit [AddCommGroup X] [AddCommGroup Z] [DecidableEq M] [DecidableEq n] [Nonempty X]
  [Nonempty Z] in
theorem ofReal_inv_mul_trace {Y : Type} [Fintype Y] [Nonempty Y] (ρ : SubState (n × HwReg X Z M)) :
    ENNReal.ofReal (((Fintype.card Y : ℂ)⁻¹ * ρ.matrix.trace).re) =
      (Fintype.card Y : ℝ≥0∞)⁻¹ * Cut.wt ρ := by
  rw [show (Fintype.card Y : ℂ)⁻¹ = (((Fintype.card Y : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
  rfl

omit [Nonempty Z] in
/-- **Erasing a held read of `h`**: if the decompressed content of cell `z` is `v` and every
state of `G` has cell `z` compressed empty, `G` keeps at most `|X|⁻¹` of the weight. -/
theorem wt_retain_le_h (z : Z) (v : X) {inst : DecidableEq (n × HwReg X Z M)}
    {G : Set (n × HwReg X Z M)}
    (hG : ∀ a ∈ G, a.2.1.1 z = none) (ρ : SubState (n × HwReg X Z M))
    (hρ : Qrom.Assembly.Trial.DSupp {s : HwReg X Z M | s.1.1 z = some v} ρ.matrix) :
    Cut.wt (@Cut.retain _ _ inst G ρ) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ * Cut.wt ρ := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  refine (wt_retain_le_trace (E := {a | a.2.1.1 z = none}) hG ρ).trans (le_of_eq ?_)
  rw [setProj_cell (fun s ↦ s.1.1 z), trace_botH z v (dsupp_conj hρ), ofReal_inv_mul_trace]

omit [Nonempty X] in
/-- **Erasing a held read of `k`**: as `wt_retain_le_h`, with `|Z|⁻¹`. -/
theorem wt_retain_le_k (x : X) (v : Z) {inst : DecidableEq (n × HwReg X Z M)}
    {G : Set (n × HwReg X Z M)}
    (hG : ∀ a ∈ G, a.2.1.2.1 x = none) (ρ : SubState (n × HwReg X Z M))
    (hρ : Qrom.Assembly.Trial.DSupp {s : HwReg X Z M | s.1.2.1 x = some v} ρ.matrix) :
    Cut.wt (@Cut.retain _ _ inst G ρ) ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ * Cut.wt ρ := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  refine (wt_retain_le_trace (E := {a | a.2.1.2.1 x = none}) hG ρ).trans (le_of_eq ?_)
  rw [setProj_cell (fun s ↦ s.1.2.1 x), trace_botK x v (dsupp_conj hρ), ofReal_inv_mul_trace]

omit [Nonempty X] in
/-- **Erasing a held read of `k'`**: as `wt_retain_le_h`, with `|Z|⁻¹`. -/
theorem wt_retain_le_k' (x : X) (v : Z) {inst : DecidableEq (n × HwReg X Z M)}
    {G : Set (n × HwReg X Z M)}
    (hG : ∀ a ∈ G, a.2.1.2.2 x = none) (ρ : SubState (n × HwReg X Z M))
    (hρ : Qrom.Assembly.Trial.DSupp {s : HwReg X Z M | s.1.2.2 x = some v} ρ.matrix) :
    Cut.wt (@Cut.retain _ _ inst G ρ) ≤ (Fintype.card Z : ℝ≥0∞)⁻¹ * Cut.wt ρ := by
  obtain rfl : inst = instDecidableEqProd := Subsingleton.elim _ _
  refine (wt_retain_le_trace (E := {a | a.2.1.2.2 x = none}) hG ρ).trans (le_of_eq ?_)
  rw [setProj_cell (fun s ↦ s.1.2.2 x), trace_botK' x v (dsupp_conj hρ), ofReal_inv_mul_trace]

/-- Every cell of the registry `B` has a fixed content on the states of `S`. -/
def CellsFixed (B : StaticWave.Triple.Registry X Z) (S : Set (HwReg X Z M)) : Prop :=
  (∀ z ∈ B.1, ∃ v, S ⊆ {s | s.1.1 z = some v}) ∧
    (∀ x ∈ B.2.1, ∃ v, S ⊆ {s | s.1.2.1 x = some v}) ∧
    (∀ x ∈ B.2.2, ∃ v, S ⊆ {s | s.1.2.2 x = some v})

/-- **Erasing a held read of a registry**: if the decompressed support fixes every cell of `B`
and every state of `G` has some cell of `B` compressed empty (one cell for all of `G`), `G` keeps
at most `max |X|⁻¹ |Z|⁻¹` of the weight. -/
theorem wt_retain_le_of_cellsFixed {B : StaticWave.Triple.Registry X Z} {S : Set (HwReg X Z M)}
    (hS : CellsFixed B S) {inst : DecidableEq (n × HwReg X Z M)}
    {G : Set (n × HwReg X Z M)}
    (hG : (∃ z ∈ B.1, ∀ a ∈ G, a.2.1.1 z = none) ∨ (∃ x ∈ B.2.1, ∀ a ∈ G, a.2.1.2.1 x = none) ∨
      (∃ x ∈ B.2.2, ∀ a ∈ G, a.2.1.2.2 x = none))
    (ρ : SubState (n × HwReg X Z M)) (hρ : Qrom.Assembly.Trial.DSupp S ρ.matrix) :
    Cut.wt (@Cut.retain _ _ inst G ρ) ≤
      max (Fintype.card X : ℝ≥0∞)⁻¹ (Fintype.card Z)⁻¹ * Cut.wt ρ := by
  rcases hG with ⟨z, hz, hG⟩ | ⟨x, hx, hG⟩ | ⟨x, hx, hG⟩
  · obtain ⟨v, hv⟩ := hS.1 z hz
    exact (wt_retain_le_h z v hG ρ (hρ.mono hv)).trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨v, hv⟩ := hS.2.1 x hx
    exact (wt_retain_le_k x v hG ρ (hρ.mono hv)).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨v, hv⟩ := hS.2.2 x hx
    exact (wt_retain_le_k' x v hG ρ (hρ.mono hv)).trans (by gcongr; exact le_max_right _ _)

end kinds

/-! ## Clear projections overlapping a held registry -/

section clear

open StaticWave.Triple StaticWave.GraphSigner _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly Stopped Private Paths Core GraphLabels Load Spec
  GraphRuntime.Staged GraphRuntime.Staged.Pruning QuantumBridge Security FixedSplit
open scoped Classical

variable {M : Type} (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (y : @Round p.params → X) (f : JointKey)

/-- **A clear state has the frozen cells of every window label compressed empty.** -/
theorem clear_cells_none {A : QReg} {m : Req} {w : Word} {d : Lab}
    (hd : letI := p.params; d ∈ window (Prod.mk m) (base w) (limit p)) {a : A × Store p M}
    (ha : a ∈ clear π p P y f M A m w) :
    a.2.1.1 (capCell (keys f).1 (keys f).2 π (hmIn P.toList (rootBytes p y) d)) = none ∧
      a.2.1.2.1 (hmIn P.toList (rootBytes p y) d).1 = none ∧
      a.2.1.2.2 (rateOut (keys f).1 π (hmIn P.toList (rootBytes p y) d)) = none := by
  simp only [clear, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and] at ha
  have h := ha d
  rw [Finset.mem_union, Finset.mem_union, mem_touched] at h
  have hn : ¬incident P.toList (rootBytes p y) (keys f).1 (keys f).2 π a.2.1 d := fun hi ↦
    h (Or.inl (Or.inl hi)) hd
  simp only [incident, mem_supp_iff, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hn
  exact hn

/-- **A clear projection overlapping a held registry keeps at most `max |X|⁻¹ |Z|⁻¹` of the
weight**: when the window of `(m, w)` is not clean for `B` and the decompressed support fixes every
cell of `B`. -/
theorem wt_retain_clear_le_of_not_clean [Fintype M] [DecidableEq M] {A : QReg} {m : Req}
    {w : Word} {B : Registry X Z}
    (hB : ¬Clean π p P y f B m w) {S : Set (Store p M)} (hS : CellsFixed B S)
    (ρ : SubState (A × Store p M)) (hρ : Qrom.Assembly.Trial.DSupp S ρ.matrix) :
    Cut.wt (Cut.retain (clear π p P y f M A m w) ρ) ≤
      max (Fintype.card X : ℝ≥0∞)⁻¹ (Fintype.card Z)⁻¹ * Cut.wt ρ := by
  simp only [Clean, not_forall] at hB
  obtain ⟨d, hd, hoff⟩ := hB
  refine wt_retain_le_of_cellsFixed hS ?_ ρ hρ
  simp only [LabOff, not_and_or, not_not] at hoff
  rcases hoff with h | h | h
  · exact .inl ⟨_, h, fun a ha ↦ (clear_cells_none π p P y f hd ha).1⟩
  · exact .inr (.inl ⟨_, h, fun a ha ↦ (clear_cells_none π p P y f hd ha).2.1⟩)
  · exact .inr (.inr ⟨_, h, fun a ha ↦ (clear_cells_none π p P y f hd ha).2.2⟩)

end clear

end leanSphincs.QuantumGame.Qrpm.ReadErase

end
