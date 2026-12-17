module

public import Proof.Quantum.Multi.Backward
public import Proof.Qrom.Multi.Pooled
public import Proof.Qrom.Multi.Separate

@[expose] public section

/-!
# Forecast-averaged reserve books

The bank of the grouped induction is the completion average (`Tapes.expect`) of an event mass of
the completed disclosures, and the rate the average of a rate, with the **same** completion in both
averages. The completion is evaluated at the residual capacity `res cap` of the tapes and at the
current disclosures `seen h` of the record.

* `tapeBook`: the reserve book of a completion, an event family and a rate.
* `tapeBank_instrument`, `tapeBank_le_of`, `le_tapeBank`: framed instruments and projections
  contract the bank; an event dominated by every completion is dominated by the bank.
* `tapeBank_step_le`, `tapeRate_step_le`: a memo hit consumes residual capacity and discloses
  nothing; the unused forecast head is discarded by monotonicity.
* `tapeBank_layer`: per-completion layer estimates with frozen targets average to one estimate
  with coefficient `√N`, the rate averaged under the same completion.
* `pooledRes`, `separateRes`: the residual of the pooled and separate tapes is the residual
  capacity of the book. A request decrements it by `Tapes.step`, saturating at zero for separate
  tapes, where requests remain allowed even after a user loses eligibility.
-/

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum StaticWave.Cut
open scoped ENNReal

variable {n : ℕ} {V : Type} [Fintype V] {H Q : Type} {D : QReg} (T : Tapes n V)
  (res : (Q → ℕ) → T.Res) (seen : H → Fin n → Multiset V)
  (ev : H → (Fin n → Multiset V) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞)

/-- The completion average of the event mass at the current disclosures. -/
noncomputable def tapeBank {A : QReg} (h : H) (cap : Q → ℕ) (ρ : SubState (A × D)) : ℝ≥0∞ :=
  T.expect (res cap) (seen h) fun d ↦ ev h d ρ

/-- The completion average of a rate at the current disclosures. -/
noncomputable def tapeRate (r : (Fin n → Multiset V) → ℝ≥0∞) (h : H) (cap : Q → ℕ) : ℝ≥0∞ :=
  T.expect (res cap) (seen h) r

/-- The forecast-averaged reserve book. -/
noncomputable def tapeBook {C : Type} (r : (Fin n → Multiset V) → ℝ≥0∞)
    (valid : ∀ {A : QReg}, H → C → (Q → ℕ) → SubState (A × D) → Prop) (verify fixed : ℝ≥0∞) :
    ReserveBook D C H Q where
  valid := valid
  bank := tapeBank T res seen ev
  rate := tapeRate T res seen r
  verify := verify
  fixed := fixed

variable {A : QReg}

/-- **Current domination.** A quantity below the event of every completion is below the bank. -/
theorem le_tapeBank {x : ℝ≥0∞} {h : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    (hx : ∀ t, x ≤ ev h (T.complete (res cap) t (seen h)) ρ) :
    x ≤ tapeBank T res seen ev h cap ρ := by
  rw [← avg_const (T := T.Tape (res cap)) x]
  exact avg_mono hx

theorem le_tapeRate {x : ℝ≥0∞} {r : (Fin n → Multiset V) → ℝ≥0∞} {h : H} {cap : Q → ℕ}
    (hx : ∀ t, x ≤ r (T.complete (res cap) t (seen h))) : x ≤ tapeRate T res seen r h cap := by
  rw [← avg_const (T := T.Tape (res cap)) x]
  exact avg_mono hx

/-- **Local instruments.** A contraction of each event under an instrument contracts the bank. -/
theorem tapeBank_instrument {ι : Type} {Y : ι → QReg}
    (d : DSubInstrument (A × D) ι (fun i ↦ Y i × D)) (h : H) (cap : Q → ℕ)
    (ρ : SubState (A × D)) (hd : ∀ e, (∑' i, ev h e (A := Y i) (d.post ρ i)) ≤ ev h e ρ) :
    (∑' i, tapeBank T res seen ev (A := Y i) h cap (d.post ρ i)) ≤
      tapeBank T res seen ev h cap ρ := by
  unfold tapeBank Tapes.expect
  rw [← avg_tsum]
  exact avg_mono fun _ ↦ hd _

/-- **State maps.** A decrease of each event decreases the bank, e.g. under a retained
projection. -/
theorem tapeBank_le_of {B : QReg} {h : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hd : ∀ e, ev h e σ ≤ ev h e ρ) :
    tapeBank T res seen ev h cap σ ≤ tapeBank T res seen ev h cap ρ :=
  avg_mono fun _ ↦ hd _

/-- **A layer, averaged.** With the target frozen during the layer at each completion, the
per-completion estimates mix into one; the rate is averaged under the same completion. -/
theorem tapeBank_layer {B : QReg} (N : ℝ≥0∞) (r : (Fin n → Multiset V) → ℝ≥0∞) {h : H}
    {cap : Q → ℕ} {ρ : SubState (A × D)} {σ : SubState (B × D)}
    (hl : ∀ e,
      ev h e σ ^ (2⁻¹ : ℝ) ≤ ev h e ρ ^ (2⁻¹ : ℝ) + (N * r e * wt ρ) ^ (2⁻¹ : ℝ)) :
    tapeBank T res seen ev h cap σ ^ (2⁻¹ : ℝ) ≤ tapeBank T res seen ev h cap ρ ^ (2⁻¹ : ℝ) +
      N ^ (2⁻¹ : ℝ) * (tapeRate T res seen r h cap * wt ρ) ^ (2⁻¹ : ℝ) := by
  refine (Tapes.expect_two (T := T) (r := res cap) (d := seen h)
    (Φ := fun e ↦ ev h e σ) (Ψ := fun e ↦ ev h e ρ) (Θ := fun e ↦ N * r e * wt ρ) hl).trans_eq ?_
  unfold tapeBank tapeRate
  rw [Tapes.expect_mul_right, Tapes.expect_mul, mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

section monotone

variable [Nonempty V] {T res seen ev}

/-- **Memo hit, bank.** A request that discloses nothing consumes one unit of the residual; the
unused head of the forecast is discarded by monotonicity. -/
theorem tapeBank_step_le {h : H} {cap cap' : Q → ℕ} {u : Fin n} (hr : T.Allows (res cap) u)
    (hs : res cap' = T.step (res cap) u) {ρ : SubState (A × D)}
    (hm : Monotone fun d ↦ ev h d ρ) :
    tapeBank T res seen ev h cap' ρ ≤ tapeBank T res seen ev h cap ρ := by
  unfold tapeBank
  rw [hs]
  exact Tapes.memo hr hm

/-- **Memo hit, rate.** -/
theorem tapeRate_step_le {r : (Fin n → Multiset V) → ℝ≥0∞} (hm : Monotone r) {h : H}
    {cap cap' : Q → ℕ} {u : Fin n} (hr : T.Allows (res cap) u)
    (hs : res cap' = T.step (res cap) u) :
    tapeRate T res seen r h cap' ≤ tapeRate T res seen r h cap := by
  unfold tapeRate
  rw [hs]
  exact Tapes.memo hr hm

end monotone

/-! ## The residual capacities of the two forecasts -/

section policies

variable [Nonempty V] {J : Type}

/-- The pooled residual is the single pooled capacity. -/
def pooledRes : (Unit → ℕ) → (Tapes.pooled n V).Res := fun cap ↦ cap ()

/-- The separate residual is the capacity vector. -/
def separateRes : (Fin n → ℕ) → (Tapes.separate n V).Res := id

theorem pooledRes_after (cap : Unit → ℕ) (u : Fin n) (m : Req) :
    pooledRes (V := V) (ReserveBook.after (pooledCost (J := J)) cap (.sign u m)) =
      (Tapes.pooled n V).step (pooledRes cap) u := rfl

theorem pooledRes_allows {cap : Unit → ℕ} {u : Fin n} {m : Req}
    (h : ∀ j, pooledCost (J := J) j (.sign u m) ≤ cap j) :
    (Tapes.pooled n V).Allows (pooledRes cap) u := h ()

theorem separateRes_after (cap : Fin n → ℕ) (u : Fin n) (m : Req) :
    separateRes (V := V) (ReserveBook.after (separateCost (J := J)) cap (.sign u m)) =
      (Tapes.separate n V).step (separateRes cap) u :=
  separate_after cap u m

theorem separateRes_allows {cap : Fin n → ℕ} {u : Fin n} :
    (Tapes.separate n V).Allows (separateRes cap) u := trivial

end policies

end leanSphincs.QuantumGame.Multi
