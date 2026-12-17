module

public import Proof.Qrpm.Multi.Meter
public import Proof.Quantum.Multi.Reserve

@[expose] public section

/-!
# Forecast-averaged metered books

The metered book whose bank is the completion average `tapeBank` of an event of the completed
disclosures and whose rate is the completion average `tapeRate` of a rate, under the **same**
completion (`Tapes.expect` at the residual `res cap` and the current disclosures `seen g`).
Validity, verifier coefficient, fixed amplitude and the per-attempt fee are arbitrary.

* `meterTape`, `meterTape_bound`: the book and its reserve.
* `meterTape_grows`: per-completion layer estimates with frozen targets give `Grows (√N)`; six
  sublayers at `N = m` chain to `6 √m` by `MeterBook.Grows.trans`.
* `meterTape_grows_coeff`: the same with an arbitrary coefficient `κ` in place of `√N`.
* `meterTape_grows_of_le`: a map below at every completion (no-sign flow, projections).
* `meterTape_attempt`: a reserve with one extra fee at the current forecast is the bound at meter
  `r + 1`.
* `meterTape_prim`: framed instruments contracting every completion contract the bank.
* `meterTape_memo`: a repeated request (memo hit, also after a failed search) consumes the
  residual by `Tapes.step`, discloses nothing, and is paid by the current forecast through
  `Tapes.memo`, branch by branch over the signer's responses.
* `meterTape_request`: a stopped search on fresh cells, branch by branch over physical
  trajectories with the kept view disclosed to its owner; the reference trajectory law weights the
  child event, rate and weight and `Tapes.reserve_request` returns the current forecast.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum StaticWave.Cut Stopped
open scoped ENNReal

variable {n : ℕ} {V : Type} [Fintype V] {C H Q : Type} {D : QReg} (T : Tapes n V)
  (res : (Q → ℕ) → T.Res) (seen : H → Fin n → Multiset V)
  (ev : H → (Fin n → Multiset V) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞)
  (rt : (Fin n → Multiset V) → ℝ≥0∞)
  (valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Q → ℕ) → SubState (A × D) → Prop)
  (verify fixed fee : ℝ≥0∞)

/-- The forecast-averaged metered book. -/
noncomputable def meterTape : MeterBook D C H Q where
  valid := valid
  bank := tapeBank T res seen ev
  rate := tapeRate T res seen rt
  verify := verify
  fixed := fixed
  fee := fee

variable {A B : QReg}

theorem meterTape_bound (c : ℝ≥0∞) (g : H) (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (A × D)) :
    (meterTape T res seen ev rt valid verify fixed fee).bound c g h r cap ρ =
      reserve (T.expect (res cap) (seen g) fun d ↦ ev g d ρ)
        (T.expect (res cap) (seen g) rt * wt ρ) (wt ρ) (verify + h * c) (fixed + r * fee) := rfl

/-- **A layer, averaged.** Per-completion estimates with coefficient `√N` and the rate of the
same completion give growth `√N`. -/
theorem meterTape_grows (N : ℝ≥0∞) {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hw : wt σ ≤ wt ρ)
    (hl : ∀ e,
      ev g e σ ^ (2⁻¹ : ℝ) ≤ ev g e ρ ^ (2⁻¹ : ℝ) + (N * rt e * wt ρ) ^ (2⁻¹ : ℝ)) :
    (meterTape T res seen ev rt valid verify fixed fee).Grows (N ^ (2⁻¹ : ℝ)) g cap ρ σ :=
  ⟨hw, tapeBank_layer T res seen ev N rt hl⟩

/-- **A layer, averaged, coefficient form.** Per-completion estimates
`√ev σ ≤ √ev ρ + κ √(rate · wt ρ)` (e.g. the compiled macro with `κ = 6 √m`) give growth `κ`. -/
theorem meterTape_grows_coeff (κ : ℝ≥0∞) {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hw : wt σ ≤ wt ρ)
    (hl : ∀ e,
      ev g e σ ^ (2⁻¹ : ℝ) ≤ ev g e ρ ^ (2⁻¹ : ℝ) + κ * (rt e * wt ρ) ^ (2⁻¹ : ℝ)) :
    (meterTape T res seen ev rt valid verify fixed fee).Grows κ g cap ρ σ := by
  have hκ : (κ ^ 2) ^ (2⁻¹ : ℝ) = κ := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have := meterTape_grows T res seen ev rt valid verify fixed fee (κ ^ 2) (cap := cap) hw fun e ↦ by
    rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), hκ]
    exact hl e
  rwa [hκ] at this

/-- **The whole macro.** Per-completion estimates of the six composed sublayers,
`√ev σ ≤ √ev ρ + 6 √(P · rate · wt ρ)`, give growth `6 √P`. -/
theorem meterTape_grows_six (P : ℕ) {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hw : wt σ ≤ wt ρ)
    (hl : ∀ e,
      ev g e σ ^ (2⁻¹ : ℝ) ≤ ev g e ρ ^ (2⁻¹ : ℝ) + 6 * (P * rt e * wt ρ) ^ (2⁻¹ : ℝ)) :
    (meterTape T res seen ev rt valid verify fixed fee).Grows (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) g cap
      ρ σ :=
  meterTape_grows_coeff T res seen ev rt valid verify fixed fee _ hw fun e ↦ by
    rw [mul_assoc 6, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc]
    exact hl e

/-- A map below the event at every completion grows at no cost. -/
theorem meterTape_grows_of_le (c : ℝ≥0∞) {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hw : wt σ ≤ wt ρ) (hd : ∀ e, ev g e σ ≤ ev g e ρ) :
    (meterTape T res seen ev rt valid verify fixed fee).Grows c g cap ρ σ :=
  MeterBook.Grows.of_le hw (tapeBank_le_of T res seen ev hd)

/-- **Local instruments.** A framed instrument contracting the event of every completion
contracts the bank. -/
theorem meterTape_prim {ι : Type} {Y : ι → QReg} (d : DSubInstrument (A × D) ι (fun i ↦ Y i × D))
    (g : H) (cap : Q → ℕ) (ρ : SubState (A × D))
    (hd : ∀ e, (∑' i, ev g e (A := Y i) (d.post ρ i)) ≤ ev g e ρ) :
    (∑' i, (meterTape T res seen ev rt valid verify fixed fee).bank (A := Y i) g cap
      (d.post ρ i)) ≤ (meterTape T res seen ev rt valid verify fixed fee).bank g cap ρ :=
  tapeBank_instrument T res seen ev d g cap ρ hd

variable {T res seen ev rt valid verify fixed fee}

/-- **The fee of an attempt, in reserve form.** A value bounded by the current forecast reserve
with additive amplitude `fixed + r fee + φ`, `φ ≤ fee`, is bounded at meter `r + 1`. -/
theorem meterTape_attempt (c : ℝ≥0∞) {g : H} {h r : ℕ} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {x φ : ℝ≥0∞} (hφ : φ ≤ fee)
    (hx : x ^ (2⁻¹ : ℝ) ≤ reserve (T.expect (res cap) (seen g) fun e ↦ ev g e ρ)
      (T.expect (res cap) (seen g) rt * wt ρ) (wt ρ) (verify + h * c) (fixed + r * fee + φ)) :
    x ^ (2⁻¹ : ℝ) ≤ (meterTape T res seen ev rt valid verify fixed fee).bound c g h (r+1) cap ρ := by
  rw [MeterBook.bound_succ]
  exact hx.trans (reserve_mono le_rfl le_rfl le_rfl le_rfl (add_le_add le_rfl hφ))

variable [Nonempty V]

/-- **A repeated request.** The signer's branches `σ i` with records `g' i` disclose nothing
(`seen (g' i) = seen g`), their events sum below the parent event at every completion and their
weights below the parent weight. The residual moves to `T.step (res cap) u`; the continuation
bounds at `cap'` are paid by the current bound. -/
theorem meterTape_memo {ι : Type} {Y : ι → QReg} (c : ℝ≥0∞) {g : H} (g' : ι → H) {h r : ℕ}
    {cap cap' : Q → ℕ} {u : Fin n} (hr : T.Allows (res cap) u) (hs : res cap' = T.step (res cap) u)
    {ρ : SubState (A × D)} (σ : ∀ i, SubState (Y i × D)) (hseen : ∀ i, seen (g' i) = seen g)
    (hm : Monotone fun e ↦ ev g e ρ) (hrt : Monotone rt)
    (hd : ∀ e, (∑' i, ev (g' i) e (A := Y i) (σ i)) ≤ ev g e ρ) (hw : (∑' i, wt (σ i)) ≤ wt ρ)
    {f : ι → ℝ≥0∞}
    (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤
      (meterTape T res seen ev rt valid verify fixed fee).bound (A := Y i) c (g' i) h r cap' (σ i)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤
      (meterTape T res seen ev rt valid verify fixed fee).bound c g h r cap ρ := by
  refine (meterTape T res seen ev rt valid verify fixed fee).tsum_step c g' σ hf ?_ ?_ hw
  · change (∑' i, T.expect (res cap') (seen (g' i)) fun e ↦ ev (g' i) e (σ i)) ≤
      T.expect (res cap) (seen g) fun e ↦ ev g e ρ
    simp only [hseen, hs]
    unfold Tapes.expect
    rw [← avg_tsum]
    refine (avg_mono fun t ↦ hd _).trans ?_
    exact Tapes.memo hr hm
  · change (∑' i, T.expect (res cap') (seen (g' i)) rt * wt (σ i)) ≤
      T.expect (res cap) (seen g) rt * wt ρ
    simp only [hseen, hs, ENNReal.tsum_mul_left]
    exact mul_le_mul' (Tapes.memo hr hrt) hw

variable {Dm Y : Type} [Fintype Dm] [DecidableEq Dm] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  {hit : Y → Bool} {view : Y → V} {k : ℕ} {ds : List Dm}

/-- **A fresh request.** Branch by branch over the physical trajectories `tr` of a stopped
search on the fresh cells `ds` at user `u`: the child record `g' tr` discloses the kept view to
`u`, its event at every completion is at most the trajectory probability times a parent event
`φ` (below the parent bank) at the **same** completion, and its weight at most the trajectory
probability times `w ≤ wt ρ`. Then the continuation bounds at `cap'`, with residual
`T.step (res cap) u`, are paid by the current bound. -/
theorem meterTape_request (c : ℝ≥0∞) {g : H} (g' : List (Dm × Y) → H) {h r : ℕ}
    {cap cap' : Q → ℕ} {u : Fin n} (hc : Fibers hit view k) (hn : ds.Nodup)
    (hr : T.Allows (res cap) u) (hs : res cap' = T.step (res cap) u)
    (hseen : ∀ tr, seen (g' tr) = Function.update (seen g) u
      (seen g u + disclose (kept hit view tr)))
    {Yr : List (Dm × Y) → QReg} {ρ : SubState (A × D)} (σ : ∀ tr, SubState (Yr tr × D))
    {φ : (Fin n → Multiset V) → ℝ≥0∞} (hφ : Monotone φ) (hrt : Monotone rt)
    (hφρ : ∀ e, φ e ≤ ev g e ρ)
    (hd : ∀ tr e, ev (g' tr) e (A := Yr tr) (σ tr) ≤ trajectory hit ds tr * φ e)
    {w : ℝ≥0∞} (hw : ∀ tr, wt (σ tr) ≤ trajectory hit ds tr * w) (hwρ : w ≤ wt ρ)
    {f : List (Dm × Y) → ℝ≥0∞}
    (hf : ∀ tr, f tr ^ (2⁻¹ : ℝ) ≤
      (meterTape T res seen ev rt valid verify fixed fee).bound (A := Yr tr) c (g' tr) h r cap'
        (σ tr)) :
    (∑' tr, f tr) ^ (2⁻¹ : ℝ) ≤
      (meterTape T res seen ev rt valid verify fixed fee).bound c g h r cap ρ := by
  refine (Tapes.reserve_request (T := T) (r := res cap) (d := seen g) hc hn hr hφ hrt
    (k := verify + h * c) (e := fixed + r * fee) (w := w) fun tr ↦ (hf tr).trans ?_).trans ?_
  · rw [meterTape_bound, hs, hseen tr]
    refine reserve_mono ?_ ?_ (hw tr) le_rfl le_rfl
    · rw [← Tapes.expect_mul]
      exact Tapes.expect_mono fun e ↦ hd tr e
    · rw [mul_comm (trajectory hit ds tr), mul_assoc]
      exact mul_le_mul_right ((hw tr).trans_eq (mul_comm _ _)) _
  · rw [meterTape_bound]
    exact reserve_mono (Tapes.expect_mono hφρ) (mul_le_mul_right hwρ _) hwρ le_rfl le_rfl

end leanSphincs.QuantumGame.Multi.Qrpm
