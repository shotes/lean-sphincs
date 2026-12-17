module

public import Proof.Quantum.Sponge.Oracle.Hardwired.ReadCost
public import Proof.Quantum.Read.Lin

@[expose] public section

/-!
# The refined read cost of `h`, linearized

ReadCost's `readCost` of a read port is `A + 2 √(E p)` (`readCost_eq`, with `p = readFlipP` the
flip-value recorded mass, at most the trace: `readFlipP_le_trace`). For a read of `h` that may
update the memory (`readCost_readH_le_lin`): for every `s > 0` the refined cost is at most
`(1 + s) readHA + (1 + 1/s) readHP`.

* `readHA`: on an empty cell `(2 f + 2) / |X|` with `f` the values that flip the event when read
  (`hFlip`), on a recorded cell `2 / |X|`, on a hardwired cell its classical move (`hCls`).
  The change weight of a recorded outcome is bounded by its own flip plus `2 / |X|`
  (`dw_le_diag`, `readA_readH_le_fine`).
* `readHP`: the recorded cells whose value flips the event against the emptied cell or moves the
  memory across it (`RecFlip`, `costP_readH_le`, `recFlip_of_hCls`).

Summed along a run by Lin's `totalWeight_le_sq_add`, the reads of a run cost at most
`(√Σ readHA + √Σ readHP)²`.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Quantum.Sponge

open Quantum

/-- A diagonal sum with coefficients at most `c` on the support: at most `c tr σ`. -/
theorem sum_mul_diag_re_le_trace {ι : Type*} [Fintype ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (f : ι → ℝ) {c : ℝ} (hf : ∀ i, σ i i ≠ 0 → f i ≤ c) :
    ∑ i, f i * (σ i i).re ≤ c * σ.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h0 : σ i i = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_right (hf i h0) (Complex.nonneg_iff.1 hσ.diag_nonneg).1

/-! ## The change weight of a recorded outcome, by its own state -/

theorem dw_le_diag {n Y R : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {e : n ≃ Option Y × R} {τ : Option Y → R → R} (S : Set n) [DecidablePred (· ∈ S)]
    (y : Y) (r : R) :
    dw e τ S y r ≤ (if ind S (e.symm (some y, τ (some y) r)) = q0 e S r then 0 else 1) +
      2 / Fintype.card Y := by
  have hN : (1 : ℝ) ≤ Fintype.card Y := Nat.one_le_cast.mpr Fintype.card_pos
  have hc : ∑ a, cr a (some y) ^ 2 - cr (some y) (some y) ^ 2 ≤ 2 / Fintype.card Y := by
    rw [sum_cr_sq]
    simp only [cr, ↓reduceIte]
    have : 0 < (Fintype.card Y : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    rw [div_eq_mul_inv]
    nlinarith
  have hyy : cr (some y) (some y) ^ 2 ≤ 1 := by
    simp only [cr, ↓reduceIte]
    have h0 : 0 ≤ (Fintype.card Y : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    have h1 : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
    nlinarith
  have hc01 : ∀ a : Option Y,
      0 ≤ (if ind S (e.symm (a, τ (some y) r)) = q0 e S r then (0 : ℝ) else 1) ∧
        (if ind S (e.symm (a, τ (some y) r)) = q0 e S r then (0 : ℝ) else 1) ≤ 1 :=
    fun a ↦ by split_ifs <;> norm_num
  have hrest : ∑ a ∈ Finset.univ.erase (some y), cr a (some y) ^ 2 *
      (if ind S (e.symm (a, τ (some y) r)) = q0 e S r then (0 : ℝ) else 1) ≤
      ∑ a, cr a (some y) ^ 2 - cr (some y) (some y) ^ 2 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (some y)), add_sub_cancel_right]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right (sq_nonneg _) (hc01 a).2
  have hlast : cr (some y) (some y) ^ 2 *
      (if ind S (e.symm (some y, τ (some y) r)) = q0 e S r then (0 : ℝ) else 1) ≤
      (if ind S (e.symm (some y, τ (some y) r)) = q0 e S r then (0 : ℝ) else 1) :=
    mul_le_of_le_one_left (hc01 _).1 hyy
  rw [dw, ← Finset.sum_erase_add _ _ (Finset.mem_univ (some y))]
  linarith


/-! ## The flip-recorded mass of a read port -/

section readP

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

/-- The flip-recorded mass `p` of a read port. -/
noncomputable def readFlipP (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] :
    HwRead X Z M → Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ → ℝ
  | .readH z upd, σ => costP (splitH' z) (actH z) (tauH z upd) (liftSet S) σ
  | .readK x upd, σ => costP (cellSplitK x) (actK x) (tauK x upd) (liftSet S) σ
  | .readK' x upd, σ => costP (cellSplitK' x) (actK' x) (tauK x upd) (liftSet S) σ

omit [DecidableEq M] in
/-- **The refined cost of a read port** is `A + 2 √(E p)`. -/
theorem readCost_eq (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] (c : HwRead X Z M)
    (σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ) :
    readCost S c σ = ENNReal.ofReal (readA S c σ) +
      2 * (ENNReal.ofReal (readE S c σ) * ENNReal.ofReal (readFlipP S c σ)) ^ (2⁻¹ : ℝ) := by
  cases c <;> rfl

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype M] [DecidableEq M] in
theorem pd_le_one {n Y R : Type} {e : n ≃ Option Y × R} {act : R → Prop} [DecidablePred act]
    {D : Y → R → Prop} [∀ y r, Decidable (D y r)] (t : n) : pd e act D t ≤ 1 := by
  rcases pd_mem (e := e) (act := act) D t with h0 | h0
  · rw [h0]
    norm_num
  · rw [h0]

omit [DecidableEq M] in
/-- The flip-recorded mass is at most the trace. -/
theorem readFlipP_le_trace (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] (c : HwRead X Z M)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    readFlipP S c σ ≤ σ.trace.re := by
  cases c with
  | readH z upd =>
    exact (sum_mul_diag_re_le_trace hσ _ fun q _ ↦ pd_le_one q).trans_eq (one_mul _)
  | readK x upd =>
    exact (sum_mul_diag_re_le_trace hσ _ fun q _ ↦ pd_le_one q).trans_eq (one_mul _)
  | readK' x upd =>
    exact (sum_mul_diag_re_le_trace hσ _ fun q _ ↦ pd_le_one q).trans_eq (one_mul _)

end readP

/-! ## A read of `h`, linearized -/

section readH

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M]

omit [Fintype X] [DecidableEq X] [Fintype Z] [Fintype M] [DecidableEq M] in
/-- **The recorded flip states of a read of `h` at `z`**: the cell is recorded with a value `y`
that flips the event against the emptied cell, or whose read moves the memory across the event
for some content of the cell. -/
def RecFlip (S : Set (HwReg X Z M)) (z : Z) (upd : M → Option X → M)
    (q : Unit × HwReg X Z M) : Prop :=
  ∃ y, q.2.1.1 z = some y ∧
    (¬ (q.2 ∈ S ↔ ((Function.update q.2.1.1 z none, q.2.1.2), q.2.2) ∈ S) ∨
      ∃ u : Option X, ¬ ((((Function.update q.2.1.1 z u, q.2.1.2), q.2.2.1,
        upd q.2.2.2 (some y)) ∈ S) ↔ (((Function.update q.2.1.1 z u, q.2.1.2), q.2.2) ∈ S)))

/-- **The linear part of a read of `h`**: `(2 f + 2) / |X|` on an empty cell (`f` the flipping
values `hFlip`), `2 / |X|` on a recorded cell, the classical move on a hardwired cell. -/
noncomputable def readHA (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] (z : Z)
    (upd : M → Option X → M) (σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ) : ℝ :=
  ∑ q, (if q.2.2.1.1 z = none then
      (if q.2.1.1 z = none then
        (2 * ((Finset.univ.filter (hFlip S z upd q)).card : ℝ) + 2) / Fintype.card X else
        2 / Fintype.card X) else
      if hCls S upd (q.2.2.1.1 z) q then 1 else 0) * (σ q q).re

open scoped Classical in
/-- **The flip-value recorded mass of a read of `h`**: the recorded, not hardwired, flip states. -/
noncomputable def readHP (S : Set (HwReg X Z M)) (z : Z) (upd : M → Option X → M)
    (σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ) : ℝ :=
  ∑ q, (if q.2.2.1.1 z = none ∧ RecFlip S z upd q then 1 else 0) * (σ q q).re

omit [DecidableEq M] in
/-- **The diagonal term of a read of `h`, with the empty cells by their own flips**: an empty cell
costs its flipping values over `|X|` plus `2 / |X|` (`dw_le_diag`); recorded and hardwired cells as
in `read_readH_le`. -/
theorem readA_readH_le_fine [Nonempty X] (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] (z : Z)
    (upd : M → Option X → M) {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ}
    (hσ : σ.PosSemidef) :
    readA S (.readH z upd) σ ≤ ∑ q, (if q.2.2.1.1 z = none then
      (if q.2.1.1 z = none then
        (((Finset.univ.filter (hFlip S z upd q)).card : ℝ) + 2) / Fintype.card X else
        2 / Fintype.card X + if hCls S upd (q.2.1.1 z) q then 1 else 0) else
      if hCls S upd (q.2.2.1.1 z) q then 1 else 0) * (σ q q).re := by
  have hre : ∀ q, 0 ≤ (σ q q).re := fun q ↦ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  have hsym := splitH'_symm_tau (M := M) z upd
  have hN0 : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold readA costA
  refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_ (hre q)
  by_cases ha : q.2.2.1.1 z = none
  · rw [ite_eq_left ha]
    have ha' : actH z (splitH' z q).2 := ha
    rcases h1 : q.2.1.1 z with _ | y
    · rw [ite_eq_left rfl]
      refine (fd_none_le (liftSet S) ha' h1).trans
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      have hq0 : q0 (splitH' z) (liftSet S) (splitH' z q).2 = ind (liftSet S) q := by
        rw [q0, splitH'_symm_none z q h1]
      calc chw (splitH' z) (tauH z upd) (liftSet S) (splitH' z q).2
          ≤ ∑ y : X, ((if ind (liftSet S) ((splitH' z).symm (some y,
              tauH z upd (some y) (splitH' z q).2)) = q0 (splitH' z) (liftSet S)
                (splitH' z q).2 then (0 : ℝ) else 1) + (2 : ℝ) / Fintype.card X) :=
            Finset.sum_le_sum fun y _ ↦ dw_le_diag (liftSet S) y _
        _ = ((Finset.univ.filter fun y : X ↦ ¬ ind (liftSet S) ((splitH' z).symm (some y,
              tauH z upd (some y) (splitH' z q).2)) = q0 (splitH' z) (liftSet S)
                (splitH' z q).2).card : ℝ) + 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Finset.card_filter, Nat.cast_sum]
            congr 1
            · exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
            · field_simp
        _ ≤ ((Finset.univ.filter (hFlip S z upd q)).card : ℝ) + 2 := by
            refine add_le_add (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ ?_)) le_rfl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rw [hsym, hq0] at hv
            replace hv := (ind_ne_iff _ _).1 hv
            unfold hFlip
            by_cases h2 : (((Function.update q.2.1.1 z (some v), q.2.1.2), q.2.2) ∈ S ↔ q.2 ∈ S)
            · exact .inr ⟨some v, fun h3 ↦ hv (h3.trans h2)⟩
            · exact .inl h2
    · rw [ite_eq_right (Option.some_ne_none y)]
      refine (fd_some_le (liftSet S) (τ := tauH z upd) (φ := phiH z upd) ha' h1).trans ?_
      rw [hsym]
      have hup : Function.update q.2.1.1 z (some y) = q.2.1.1 := by
        rw [← h1, Function.update_eq_self]
      rw [hup, add_comm]
      exact add_le_add le_rfl (ind_sub_ind_le _ q)
  · rw [ite_eq_right ha, fd_off (liftSet S) (show ¬ actH z (splitH' z q).2 from ha)]
    exact ind_sub_ind_le _ q

omit [DecidableEq M] in
/-- **The flip-value recorded mass of a read of `h`** is at most `readHP`. -/
theorem costP_readH_le (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)] (z : Z)
    (upd : M → Option X → M) {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ}
    (hσ : σ.PosSemidef) :
    readFlipP S (.readH z upd) σ ≤ readHP S z upd σ := by
  classical
  have hre : ∀ q, 0 ≤ (σ q q).re := fun q ↦ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  have hsym := splitH'_symm_tau (M := M) z upd
  have hsym0 : ∀ (q : Unit × HwReg X Z M) (a : Option X), (splitH' z).symm (a, (splitH' z q).2) =
      ((), ((Function.update q.2.1.1 z a, q.2.1.2), q.2.2.1, q.2.2.2)) := fun q a ↦
    splitH'_symm_tau z (fun m _ ↦ m) q a a
  show costP (splitH' z) (actH z) (tauH z upd) (liftSet S) σ ≤ _
  unfold costP readHP
  refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right ?_ (hre q)
  unfold pd
  by_cases ha : q.2.2.1.1 z = none
  · rw [ite_eq_left (show actH z (splitH' z q).2 from ha)]
    rcases h1 : (splitH' z q).1 with _ | y
    · simp only [Option.elim_none]
      split_ifs <;> norm_num
    · simp only [Option.elim_some]
      by_cases hf : Flip (splitH' z) (tauH z upd) (liftSet S) y (splitH' z q).2
      · rw [ite_eq_left hf]
        have hq : (splitH' z).symm (some y, (splitH' z q).2) = q := by
          rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]
        have hrf : RecFlip S z upd q := by
          refine ⟨y, h1, ?_⟩
          rcases hf with hf | ⟨a, hm⟩
          · rw [q0, hq, hsym0, ind_ne_iff] at hf
            exact .inl hf
          · rw [hsym, hsym0, ind_ne_iff] at hm
            exact .inr ⟨a, hm⟩
        rw [ite_eq_left ⟨ha, hrf⟩]
      · rw [ite_eq_right hf]
        split_ifs <;> norm_num
  · rw [ite_eq_right (show ¬ actH z (splitH' z q).2 from ha), ite_eq_right fun h' ↦ ha h'.1]

omit [Fintype X] [DecidableEq X] [Fintype Z] [Fintype M] [DecidableEq M] in
/-- A classical move with the recorded value is a recorded flip. -/
theorem recFlip_of_hCls {S : Set (HwReg X Z M)} {z : Z} {upd : M → Option X → M}
    {q : Unit × HwReg X Z M} (hD : q.2.1.1 z ≠ none) (h : hCls S upd (q.2.1.1 z) q) :
    RecFlip S z upd q := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hD
  refine ⟨y, hy, .inr ⟨some y, fun hiff ↦ h.1 ?_⟩⟩
  have hup : Function.update q.2.1.1 z (some y) = q.2.1.1 := by
    rw [← hy, Function.update_eq_self]
  rw [hup] at hiff
  have h2 := h.2
  rw [hy] at h2
  exact hiff.1 h2

omit [DecidableEq M] in
/-- **The refined cost of a read of `h`, linearized**: for every `s > 0`, at most
`(1 + s) readHA + (1 + 1/s) readHP` (`re_trace_flipOp_le`'s `A + 2 √(E p)` with `A ≤ readHA - E`
plus the recorded classical moves, `E ≤` the empty cells' flipping values over `|X|`, `p ≤ readHP`;
`2 √(E p) ≤ s E + p / s`). -/
theorem readCost_readH_le_lin [Nonempty X] (S : Set (HwReg X Z M)) [DecidablePred (· ∈ S)]
    (z : Z) (upd : M → Option X → M)
    {σ : Matrix (Unit × HwReg X Z M) (Unit × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) {s : ℝ}
    (hs : 0 < s) :
    readCost S (.readH z upd) σ ≤ ENNReal.ofReal (1 + s) * ENNReal.ofReal (readHA S z upd σ) +
      ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal (readHP S z upd σ) := by
  classical
  have hre : ∀ q, 0 ≤ (σ q q).re := fun q ↦ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  obtain ⟨hE, -, -⟩ := read_readH_le S z upd hσ
  have hA := readA_readH_le_fine S z upd hσ
  have hP := costP_readH_le S z upd hσ
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  set A0 : ℝ := ∑ q, (if q.2.2.1.1 z = none then
      (if q.2.1.1 z = none then
        (((Finset.univ.filter (hFlip S z upd q)).card : ℝ) + 2) / Fintype.card X else
        2 / Fintype.card X) else
      if hCls S upd (q.2.2.1.1 z) q then 1 else 0) * (σ q q).re with hA0
  set E0 : ℝ := ∑ q, (if q.2.2.1.1 z = none ∧ q.2.1.1 z = none then
      ((Finset.univ.filter (hFlip S z upd q)).card : ℝ) / Fintype.card X else 0) *
      (σ q q).re with hE0
  have hA' : readA S (.readH z upd) σ ≤ A0 + readHP S z upd σ := by
    refine hA.trans ?_
    rw [hA0, readHP, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hre q)
    by_cases hW : q.2.2.1.1 z = none
    · by_cases hD : q.2.1.1 z = none
      · simp only [ite_eq_left hW, ite_eq_left hD]
        split_ifs <;> norm_num
      · simp only [ite_eq_left hW, ite_eq_right hD]
        by_cases hc : hCls S upd (q.2.1.1 z) q
        · rw [ite_eq_left hc, ite_eq_left ⟨hW, recFlip_of_hCls hD hc⟩]
        · rw [ite_eq_right hc]
          split_ifs <;> norm_num
    · simp only [ite_eq_right hW]
      split_ifs <;> norm_num
  have hsum : A0 + E0 = readHA S z upd σ := by
    rw [hA0, hE0, readHA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hW : q.2.2.1.1 z = none
    · by_cases hD : q.2.1.1 z = none
      · simp only [ite_eq_left hW, ite_eq_left hD, ite_eq_left (And.intro hW hD)]
        ring
      · simp only [ite_eq_left hW, ite_eq_right hD, ite_eq_right fun h : _ ∧ _ ↦ hD h.2]
        ring
    · simp only [ite_eq_right hW, ite_eq_right fun h : _ ∧ _ ↦ hW h.1]
      ring
  have hE00 : 0 ≤ E0 := Finset.sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (hre q)
  have hA00 : 0 ≤ A0 := Finset.sum_nonneg fun q _ ↦ mul_nonneg (by
    split_ifs <;> positivity) (hre q)
  have hP0 : 0 ≤ readHP S z upd σ := Finset.sum_nonneg fun q _ ↦ mul_nonneg (by
    split_ifs <;> norm_num) (hre q)
  rw [readCost_eq]
  calc ENNReal.ofReal (readA S (.readH z upd) σ) +
        2 * (ENNReal.ofReal (readE S (.readH z upd) σ) *
          ENNReal.ofReal (readFlipP S (.readH z upd) σ)) ^ (2⁻¹ : ℝ)
      ≤ ENNReal.ofReal A0 + ENNReal.ofReal (readHP S z upd σ) +
          2 * (ENNReal.ofReal E0 * ENNReal.ofReal (readHP S z upd σ)) ^ (2⁻¹ : ℝ) :=
        add_le_add ((ENNReal.ofReal_le_ofReal hA').trans ENNReal.ofReal_add_le)
          (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow (mul_le_mul'
            (ENNReal.ofReal_le_ofReal hE) (ENNReal.ofReal_le_ofReal hP)) (by norm_num)) zero_le)
    _ ≤ ENNReal.ofReal (1 + s) * (ENNReal.ofReal A0 + ENNReal.ofReal E0) +
          ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal (readHP S z upd σ) :=
        cost_le_lin' hs hP0
    _ = _ := by rw [← ENNReal.ofReal_add hA00 hE00, hsum]

end readH

end Quantum.Sponge

end
