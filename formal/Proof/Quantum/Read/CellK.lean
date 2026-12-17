module

public import Proof.Quantum.Read.FlipCost

@[expose] public section

/-!
# Reads of `k` and `k'` cells as cell reads

The read ports of `k` and `k'` at a cell `x` are cell reads (`cellRead_readK`,
`cellRead_readK'`): the state splits into the cell and its rest (`cellSplitK`, `cellSplitK'`),
the rest being active when the cell is not hardwired (`actK`, `actK'`). For reads that keep the
memory the change weight of a rest is at most the number of cell contents that flip the event
(`chw_le_card_of_keep`), so their flip cost is at most the flip counts over `|Z|`
(`flipCost_readK_le`, `flipCost_readK'_le`).
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Quantum.Sponge

open Quantum

section readK

/-- **The change weight of a read that keeps the rest**: at most the number of cell contents that
change the event. The outcome only moves the cell. -/
theorem chw_le_card_of_keep {n Y R : Type} [Fintype n] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {e : n ≃ Option Y × R} {τ : Option Y → R → R} (S : Set n) [DecidablePred (· ∈ S)] (r : R)
    (hτ : ∀ y, τ (some y) r = r) :
    chw e τ S r ≤ (Finset.univ.filter fun b : Y ↦ ind S (e.symm (some b, r)) ≠ q0 e S r).card := by
  have hrow : ∀ b : Y, ∑ y : Y, cr (some b) (some y) ^ 2 ≤ 1 := fun b ↦ by
    rw [← sum_cr_sq b, Fintype.sum_option]
    simp only [cr_comm (some b)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [chw, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [dw, hτ]
  rw [Finset.sum_comm, Fintype.sum_option]
  have hnone : ∑ y : Y, cr none (some y) ^ 2 *
      (if ind S (e.symm (none, r)) = q0 e S r then (0 : ℝ) else 1) = 0 := by
    simp [q0]
  rw [hnone, zero_add]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [← Finset.sum_mul]
  by_cases h1 : ind S (e.symm (some b, r)) = q0 e S r
  · simp [h1]
  · simpa [h1] using hrow b

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem readKrausK_apply [Nonempty Z] (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    (s' s : HwReg X Z M) (hw : s.2.1.2.1 x = none) :
    readKrausK x upd r s' s = if s.2.2 = r.2 ∧ s'.2 = (s.2.1, upd r.2 r.1) ∧
      (∀ b, b ≠ x → s'.1.2.1 b = s.1.2.1 b) ∧ s'.1.1 = s.1.1 ∧ s'.1.2.2 = s.1.2.2 then
        ((cr (s'.1.2.1 x) r.1 * cr r.1 (s.1.2.1 x) : ℝ) : ℂ) else 0 := by
  rw [readKrausK, clsKraus_apply, kroneckerMap_apply, kroneckerMap_apply, cellRead_apply_none hw,
    Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

omit [Fintype M] in
theorem readKrausK_hw (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    {s' s : HwReg X Z M} (h : readKrausK x upd r s' s ≠ 0) : s'.2.1 = s.2.1 := by
  rw [readKrausK, clsKraus_apply] at h
  split_ifs at h with hc
  · rw [hc.2]
  · exact absurd rfl h

variable (x : X)

variable (X Z M) in
/-- The rest of a state of the hardwired register beside the cell `x` of `k`: the other cells of
`k`, the databases of `h` and `k'`, the hardwired cells and the memory. -/
abbrev RestK := ({j // j ≠ x} → Option Z) × Database Z X × Database X Z × Hw X Z × M

instance restKDecEqFun : DecidableEq ({j // j ≠ x} → Option Z) := Fintype.decidablePiFintype

instance restKDecEq : DecidableEq (RestK X Z M x) :=
  @instDecidableEqProd _ _ inferInstance <| @instDecidableEqProd _ _ inferInstance <|
    @instDecidableEqProd _ _ inferInstance <| @instDecidableEqProd _ _ inferInstance inferInstance

instance restKFintype : Fintype (RestK X Z M x) := by
  unfold RestK Hw DbReg Database
  infer_instance

/-- Splitting a state (with the trivial public register) into the cell `x` of `k` and the rest. -/
def cellSplitK (x : X) : Unit × HwReg X Z M ≃ Option Z × RestK X Z M x where
  toFun q := (q.2.1.2.1 x, (fun j ↦ q.2.1.2.1 j, q.2.1.1, q.2.1.2.2, q.2.2.1, q.2.2.2))
  invFun p := ((), ((p.2.2.1, fun y ↦ if h : y = x then p.1 else p.2.1 ⟨y, h⟩, p.2.2.2.1),
    p.2.2.2.2.1, p.2.2.2.2.2))
  left_inv q := by
    obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
    simp only [Prod.mk.injEq, and_true, true_and]
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  right_inv p := by
    obtain ⟨a, f, dh, dk', W, m⟩ := p
    simp only [↓reduceDIte, Prod.mk.injEq, true_and, and_true]
    funext j
    simp [j.2]

/-- The memory of a rest. -/
def memK (r : RestK X Z M x) : M := r.2.2.2.2

/-- A rest whose cell `x` of `k` is not hardwired. -/
def actK (r : RestK X Z M x) : Prop := r.2.2.2.1.2.1 x = none

/-- The move of a rest under a read with outcome `o`: the memory is updated. -/
def tauK (upd : M → Option Z → M) (o : Option Z) (r : RestK X Z M x) : RestK X Z M x :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2.1, upd r.2.2.2.2 o)

omit [Fintype M] in
/-- **The read port of `k` at cell `x` is a cell read.** -/
theorem cellRead_readK [Nonempty Z] (upd : M → Option Z → M) :
    CellRead (cellSplitK x) (actK x) (memK x) (tauK x upd)
      (fun r : Option Z × M ↦ hwReadKraus (.readK x upd) r) where
  entry o m0 t s hs := by
    obtain ⟨⟨⟩, ⟨dh', dk', dk₂'⟩, W', m'⟩ := t
    obtain ⟨⟨⟩, ⟨dh, dk, dk₂⟩, W, m⟩ := s
    change W.2.1 x = none at hs
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x upd (o, m0)) _ _ = _
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, readKrausK_apply _ _ _ _ _ hs]
    simp only [cellSplitK, Equiv.coe_fn_mk, memK, tauK]
    refine ite_cond_congr (propext ?_)
    have hf : ((fun j : {j // j ≠ x} ↦ dk' j) = fun j : {j // j ≠ x} ↦ dk j) ↔
        ∀ b, b ≠ x → dk' b = dk b :=
      ⟨fun h b hb ↦ congrFun h ⟨b, hb⟩, fun h ↦ funext fun j ↦ h j j.2⟩
    simp only [Prod.mk.injEq, hf]
    constructor
    · rintro ⟨rfl, ⟨rfl, rfl⟩, h3, rfl, rfl⟩
      exact ⟨rfl, h3, rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, h3, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨rfl, rfl⟩, h3, rfl, rfl⟩
  inj o r r' hμ hτ := by
    obtain ⟨f, dh, dk', W, m⟩ := r
    obtain ⟨f', dh₁, dk₁', W', m'⟩ := r'
    simp only [tauK, Prod.mk.injEq] at hτ
    simp only [memK] at hμ
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hτ
    rw [hμ]
  act_τ o r h := h
  off i t' t ht hK := by
    have h := readKrausK_hw x upd i (s' := t'.2) (s := t.2) fun h0 ↦ hK (by
      change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK x upd i) _ _ = 0
      rw [kroneckerMap_apply, h0, mul_zero])
    change ¬ t'.2.2.1.2.1 x = none
    rw [h]
    exact ht

omit [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
/-- Rebuilding a state from its rest and a cell content. -/
theorem cellSplitK_symm_fill (q : Unit × HwReg X Z M) (a : Option Z) :
    (cellSplitK x).symm (a, (cellSplitK x q).2) =
      ((), ((q.2.1.1, Function.update q.2.1.2.1 x a, q.2.1.2.2), q.2.2.1, q.2.2.2)) := by
  obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
  simp only [cellSplitK, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq, and_true, true_and]
  funext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

omit [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
theorem cellSplitK_symm_none (q : Unit × HwReg X Z M) (hq : q.2.1.2.1 x = none) :
    (cellSplitK x).symm (none, (cellSplitK x q).2) = q := by
  rw [cellSplitK_symm_fill]
  obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
  simp only [Prod.mk.injEq, and_true, true_and]
  rw [← hq, Function.update_eq_self]

/-- **The flip cost of a read of a `k` cell that keeps the memory.** Let `SR` select states whose
cell `x` of `k` is neither recorded nor hardwired, and at most `c s` contents of the cell move a
selected state outside `S` into `S`, while a selected state in `S` stays in `S`. Then with
`P = readPs SR`, `ε, ε' ≤ E = ∑_{SR, ∉ S} c / |Z| · σ_ss`. -/
theorem flipCost_readK_le [Nonempty Z] (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (upd : M → Option Z → M) (hupd : ∀ m o, upd m o = m) (SR : HwReg X Z M → Prop)
    [DecidablePred SR] (c : HwReg X Z M → ℕ)
    (hSR : ∀ s, SR s → s.1.2.1 x = none ∧ s.2.1.2.1 x = none)
    (hcnt : ∀ s, SR s → s ∉ S → (Finset.univ.filter fun b : Z ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈ S).card ≤ c s)
    (hmono : ∀ s b, SR s → s ∈ S →
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈ S)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    flipCost S (hwReadKraus (.readK x upd)) (readPs SR) σ ≤
      ENNReal.ofReal (∑ q, if SR q.2 ∧ q.2 ∉ S then
          (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0) +
        ENNReal.ofReal (readPs SR * σ).trace.re +
      2 * (ENNReal.ofReal (∑ q, if SR q.2 ∧ q.2 ∉ S then
          (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0) *
        ENNReal.ofReal (readPs SR * σ).trace.re) ^ (2⁻¹ : ℝ) := by
  set gd : RestK X Z M x → Prop := fun r ↦ SR ((cellSplitK x).symm (none, r)).2
  have : DecidablePred gd := fun r ↦ inferInstanceAs (Decidable (SR _))
  have hgd_iff : ∀ q, (gd (cellSplitK x q).2 ∧ (cellSplitK x q).1 = none) ↔ SR q.2 := fun q ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : q.2.1.2.1 x = none := h2
      simpa only [gd, cellSplitK_symm_none x q h0] using h1
    · intro hq
      have h0 := (hSR _ hq).1
      exact ⟨by simpa only [gd, cellSplitK_symm_none x q h0] using hq, h0⟩
  have hP : readPs SR = readP (cellSplitK x) gd := by
    unfold readPs readP pp
    congr 1
    funext q
    exact ite_cond_congr (propext (hgd_iff q)).symm
  have hgdact : ∀ r, gd r → actK x r := fun r h ↦ (hSR _ h).2
  have hcell := cellRead_readK (M := M) x upd
  have hF : (∑ r : (HwRead.readK x upd : HwRead X Z M).Result,
      (hwReadKraus (.readK x upd) r)ᴴ * indProj (liftSet S) * hwReadKraus (.readK x upd) r -
        indProj (liftSet S)) =
      flipOp (fun r : Option Z × M ↦ hwReadKraus (.readK x upd) r) (liftSet S) := by
    rw [flipOp]
  have hN : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.2 Fintype.card_pos
  have hτ : ∀ (r : RestK X Z M x) (y : Z), tauK x upd (some y) r = r := fun r y ↦ by
    simp only [tauK, hupd]
  have hchw : ∀ q : Unit × HwReg X Z M, SR q.2 →
      chw (cellSplitK x) (tauK x upd) (liftSet S) (cellSplitK x q).2 ≤
        if q.2 ∈ S then 0 else (c q.2 : ℝ) := by
    intro q hq
    refine (chw_le_card_of_keep (liftSet S) _ fun y ↦ hτ _ y).trans ?_
    have hq0 : q0 (cellSplitK x) (liftSet S) (cellSplitK x q).2 = if q.2 ∈ S then 1 else 0 := by
      rw [q0, cellSplitK_symm_none x q (hSR _ hq).1]
      rfl
    have hy : ∀ b : Z, ind (liftSet S) ((cellSplitK x).symm (some b, (cellSplitK x q).2)) =
        if ((q.2.1.1, Function.update q.2.1.2.1 x (some b), q.2.1.2.2), q.2.2.1, q.2.2.2) ∈ S
          then 1 else 0 := fun b ↦ by
      rw [cellSplitK_symm_fill]
      rfl
    simp only [hq0, hy]
    by_cases hS : q.2 ∈ S
    · simp only [hS, ↓reduceIte]
      rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb
      exact hb (ite_eq_left (hmono q.2 b hq hS))
    · simp only [hS, ↓reduceIte]
      rw [Nat.cast_le]
      refine (Finset.card_le_card fun b hb ↦ ?_).trans (hcnt q.2 hq hS)
      have hb' := (Finset.mem_filter.1 hb).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      exact hb' (ite_eq_right hn)
  have hE : (∑ q, if gd (cellSplitK x q).2 ∧ (cellSplitK x q).1 = none then
        chw (cellSplitK x) (tauK x upd) (liftSet S) (cellSplitK x q).2 / Fintype.card Z * (σ q q).re
          else 0) ≤
      ∑ q, if SR q.2 ∧ q.2 ∉ S then (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0 := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [ite_cond_congr (propext (hgd_iff q))]
    have hre : 0 ≤ (σ q q).re := (Complex.nonneg_iff.1 hσ.diag_nonneg).1
    by_cases hq : SR q.2
    · have hc := hchw q hq
      by_cases hS : q.2 ∈ S
      · rw [ite_eq_left hS] at hc
        rw [ite_eq_left hq, ite_eq_right fun h ↦ h.2 hS]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc hN.le) hre
      · rw [ite_eq_right hS] at hc
        rw [ite_eq_left hq, ite_eq_left ⟨hq, hS⟩]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hN.le) hre
    · rw [ite_eq_right hq, ite_eq_right fun h ↦ hq h.1]
  apply flipCost_le_of
  · rw [hF, hP]
    exact (re_trace_eps_le (liftSet S) gd hcell hgdact hσ).trans hE
  · rw [hF, hP]
    exact (re_trace_eps'_le (liftSet S) gd hcell hgdact hσ).trans hE

end readK

section readK'

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

omit [Fintype M] in
theorem readKrausK'_apply [Nonempty Z] (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    (s' s : HwReg X Z M) (hw : s.2.1.2.2 x = none) :
    readKrausK' x upd r s' s = if s.2.2 = r.2 ∧ s'.2 = (s.2.1, upd r.2 r.1) ∧
      (∀ b, b ≠ x → s'.1.2.2 b = s.1.2.2 b) ∧ s'.1.1 = s.1.1 ∧ s'.1.2.1 = s.1.2.1 then
        ((cr (s'.1.2.2 x) r.1 * cr r.1 (s.1.2.2 x) : ℝ) : ℂ) else 0 := by
  rw [readKrausK', clsKraus_apply, kroneckerMap_apply, kroneckerMap_apply, cellRead_apply_none hw,
    Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp_all

omit [Fintype M] in
theorem readKrausK'_hw (x : X) (upd : M → Option Z → M) (r : Option Z × M)
    {s' s : HwReg X Z M} (h : readKrausK' x upd r s' s ≠ 0) : s'.2.1 = s.2.1 := by
  rw [readKrausK', clsKraus_apply] at h
  split_ifs at h with hc
  · rw [hc.2]
  · exact absurd rfl h

variable (x : X)

/-- Splitting a state (with the trivial public register) into the cell `x` of `k'` and the rest
(`RestK`: the other cells of `k'`, the databases of `h` and `k`, the hardwired cells, the
memory). -/
def cellSplitK' (x : X) : Unit × HwReg X Z M ≃ Option Z × RestK X Z M x where
  toFun q := (q.2.1.2.2 x, (fun j ↦ q.2.1.2.2 j, q.2.1.1, q.2.1.2.1, q.2.2.1, q.2.2.2))
  invFun p := ((), ((p.2.2.1, p.2.2.2.1, fun y ↦ if h : y = x then p.1 else p.2.1 ⟨y, h⟩),
    p.2.2.2.2.1, p.2.2.2.2.2))
  left_inv q := by
    obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
    simp only [Prod.mk.injEq, and_true, true_and]
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [hy]
  right_inv p := by
    obtain ⟨a, f, dh, dk, W, m⟩ := p
    simp only [↓reduceDIte, Prod.mk.injEq, true_and, and_true]
    funext j
    simp [j.2]

/-- A rest whose cell `x` of `k'` is not hardwired. -/
def actK' (r : RestK X Z M x) : Prop := r.2.2.2.1.2.2 x = none

omit [Fintype M] in
/-- **The read port of `k'` at cell `x` is a cell read.** -/
theorem cellRead_readK' [Nonempty Z] (upd : M → Option Z → M) :
    CellRead (cellSplitK' x) (actK' x) (memK x) (tauK x upd)
      (fun r : Option Z × M ↦ hwReadKraus (.readK' x upd) r) where
  entry o m0 t s hs := by
    obtain ⟨⟨⟩, ⟨dh', dk', dk₂'⟩, W', m'⟩ := t
    obtain ⟨⟨⟩, ⟨dh, dk, dk₂⟩, W, m⟩ := s
    change W.2.2 x = none at hs
    change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x upd (o, m0)) _ _ = _
    rw [kroneckerMap_apply, Matrix.one_apply_eq, one_mul, readKrausK'_apply _ _ _ _ _ hs]
    simp only [cellSplitK', Equiv.coe_fn_mk, memK, tauK]
    refine ite_cond_congr (propext ?_)
    have hf : ((fun j : {j // j ≠ x} ↦ dk₂' j) = fun j : {j // j ≠ x} ↦ dk₂ j) ↔
        ∀ b, b ≠ x → dk₂' b = dk₂ b :=
      ⟨fun h b hb ↦ congrFun h ⟨b, hb⟩, fun h ↦ funext fun j ↦ h j j.2⟩
    simp only [Prod.mk.injEq, hf]
    constructor
    · rintro ⟨rfl, ⟨rfl, rfl⟩, h3, rfl, rfl⟩
      exact ⟨rfl, h3, rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, h3, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, ⟨rfl, rfl⟩, h3, rfl, rfl⟩
  inj o r r' hμ hτ := by
    obtain ⟨f, dh, dk, W, m⟩ := r
    obtain ⟨f', dh₁, dk₁, W', m'⟩ := r'
    simp only [tauK, Prod.mk.injEq] at hτ
    simp only [memK] at hμ
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hτ
    rw [hμ]
  act_τ o r h := h
  off i t' t ht hK := by
    have h := readKrausK'_hw x upd i (s' := t'.2) (s := t.2) fun h0 ↦ hK (by
      change ((1 : Matrix Unit Unit ℂ) ⊗ₖ readKrausK' x upd i) _ _ = 0
      rw [kroneckerMap_apply, h0, mul_zero])
    change ¬ t'.2.2.1.2.2 x = none
    rw [h]
    exact ht

omit [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
theorem cellSplitK'_symm_fill (q : Unit × HwReg X Z M) (a : Option Z) :
    (cellSplitK' x).symm (a, (cellSplitK' x q).2) =
      ((), ((q.2.1.1, q.2.1.2.1, Function.update q.2.1.2.2 x a), q.2.2.1, q.2.2.2)) := by
  obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
  simp only [cellSplitK', Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.mk.injEq, and_true, true_and]
  funext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

omit [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
theorem cellSplitK'_symm_none (q : Unit × HwReg X Z M) (hq : q.2.1.2.2 x = none) :
    (cellSplitK' x).symm (none, (cellSplitK' x q).2) = q := by
  rw [cellSplitK'_symm_fill]
  obtain ⟨⟨⟩, ⟨dh, dk, dk'⟩, W, m⟩ := q
  simp only [Prod.mk.injEq, and_true, true_and]
  rw [← hq, Function.update_eq_self]

/-- **The flip cost of a read of a `k'` cell that keeps the memory** (as `flipCost_readK_le`). -/
theorem flipCost_readK'_le [Nonempty Z] (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (upd : M → Option Z → M) (hupd : ∀ m o, upd m o = m) (SR : HwReg X Z M → Prop)
    [DecidablePred SR] (c : HwReg X Z M → ℕ)
    (hSR : ∀ s, SR s → s.1.2.2 x = none ∧ s.2.1.2.2 x = none)
    (hcnt : ∀ s, SR s → s ∉ S → (Finset.univ.filter fun b : Z ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈ S).card ≤ c s)
    (hmono : ∀ s b, SR s → s ∈ S →
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈ S)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    flipCost S (hwReadKraus (.readK' x upd)) (readPs SR) σ ≤
      ENNReal.ofReal (∑ q, if SR q.2 ∧ q.2 ∉ S then
          (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0) +
        ENNReal.ofReal (readPs SR * σ).trace.re +
      2 * (ENNReal.ofReal (∑ q, if SR q.2 ∧ q.2 ∉ S then
          (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0) *
        ENNReal.ofReal (readPs SR * σ).trace.re) ^ (2⁻¹ : ℝ) := by
  set gd : RestK X Z M x → Prop := fun r ↦ SR ((cellSplitK' x).symm (none, r)).2
  have : DecidablePred gd := fun r ↦ inferInstanceAs (Decidable (SR _))
  have hgd_iff : ∀ q, (gd (cellSplitK' x q).2 ∧ (cellSplitK' x q).1 = none) ↔ SR q.2 := fun q ↦ by
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : q.2.1.2.2 x = none := h2
      simpa only [gd, cellSplitK'_symm_none x q h0] using h1
    · intro hq
      have h0 := (hSR _ hq).1
      exact ⟨by simpa only [gd, cellSplitK'_symm_none x q h0] using hq, h0⟩
  have hP : readPs SR = readP (cellSplitK' x) gd := by
    unfold readPs readP pp
    congr 1
    funext q
    exact ite_cond_congr (propext (hgd_iff q)).symm
  have hgdact : ∀ r, gd r → actK' x r := fun r h ↦ (hSR _ h).2
  have hcell := cellRead_readK' (M := M) x upd
  have hF : (∑ r : (HwRead.readK' x upd : HwRead X Z M).Result,
      (hwReadKraus (.readK' x upd) r)ᴴ * indProj (liftSet S) * hwReadKraus (.readK' x upd) r -
        indProj (liftSet S)) =
      flipOp (fun r : Option Z × M ↦ hwReadKraus (.readK' x upd) r) (liftSet S) := by
    rw [flipOp]
  have hN : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.2 Fintype.card_pos
  have hτ : ∀ (r : RestK X Z M x) (y : Z), tauK x upd (some y) r = r := fun r y ↦ by
    simp only [tauK, hupd]
  have hchw : ∀ q : Unit × HwReg X Z M, SR q.2 →
      chw (cellSplitK' x) (tauK x upd) (liftSet S) (cellSplitK' x q).2 ≤
        if q.2 ∈ S then 0 else (c q.2 : ℝ) := by
    intro q hq
    refine (chw_le_card_of_keep (liftSet S) _ fun y ↦ hτ _ y).trans ?_
    have hq0 : q0 (cellSplitK' x) (liftSet S) (cellSplitK' x q).2 = if q.2 ∈ S then 1 else 0 := by
      rw [q0, cellSplitK'_symm_none x q (hSR _ hq).1]
      rfl
    have hy : ∀ b : Z, ind (liftSet S) ((cellSplitK' x).symm (some b, (cellSplitK' x q).2)) =
        if ((q.2.1.1, q.2.1.2.1, Function.update q.2.1.2.2 x (some b)), q.2.2.1, q.2.2.2) ∈ S
          then 1 else 0 := fun b ↦ by
      rw [cellSplitK'_symm_fill]
      rfl
    simp only [hq0, hy]
    by_cases hS : q.2 ∈ S
    · simp only [hS, ↓reduceIte]
      rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb
      exact hb (ite_eq_left (hmono q.2 b hq hS))
    · simp only [hS, ↓reduceIte]
      rw [Nat.cast_le]
      refine (Finset.card_le_card fun b hb ↦ ?_).trans (hcnt q.2 hq hS)
      have hb' := (Finset.mem_filter.1 hb).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      exact hb' (ite_eq_right hn)
  have hE : (∑ q, if gd (cellSplitK' x q).2 ∧ (cellSplitK' x q).1 = none then
        chw (cellSplitK' x) (tauK x upd) (liftSet S) (cellSplitK' x q).2 / Fintype.card Z *
          (σ q q).re
          else 0) ≤
      ∑ q, if SR q.2 ∧ q.2 ∉ S then (c q.2 : ℝ) / Fintype.card Z * (σ q q).re else 0 := by
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [ite_cond_congr (propext (hgd_iff q))]
    have hre : 0 ≤ (σ q q).re := (Complex.nonneg_iff.1 hσ.diag_nonneg).1
    by_cases hq : SR q.2
    · have hc := hchw q hq
      by_cases hS : q.2 ∈ S
      · rw [ite_eq_left hS] at hc
        rw [ite_eq_left hq, ite_eq_right fun h ↦ h.2 hS]
        exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc hN.le) hre
      · rw [ite_eq_right hS] at hc
        rw [ite_eq_left hq, ite_eq_left ⟨hq, hS⟩]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hN.le) hre
    · rw [ite_eq_right hq, ite_eq_right fun h ↦ hq h.1]
  apply flipCost_le_of
  · rw [hF, hP]
    exact (re_trace_eps_le (liftSet S) gd hcell hgdact hσ).trans hE
  · rw [hF, hP]
    exact (re_trace_eps'_le (liftSet S) gd hcell hgdact hσ).trans hE

end readK'

end Quantum.Sponge

end
