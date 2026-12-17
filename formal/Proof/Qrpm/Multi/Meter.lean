module

public import Proof.Quantum.Multi.Account

@[expose] public section

/-!
# The metered reserve book

The grouped book of `Multi.ReserveBook` with a physical meter. Besides the record `g : H`, the
classical context `C` and the residual signing capacities `cap : Q → ℕ`, validity is indexed by
the number `h` of direct layers left and the number `r` of signing attempts left, so that it can
carry the physical room the remaining process still needs. The additive amplitude is
`fixed + r * fee`: every attempt (fresh, repeated or failed) may spend `fee` once.

* `MeterBook.bound c g h r cap ρ`:
  `√bank + (verify + h c) √(rate wt) + (fixed + r fee) √wt`.
* `MeterBook.toReserve h r`: the constant-fee book at fixed meters; the bound is its bound.
* `MeterBook.Grows`: the bank of a state map grows by at most `c √(rate wt)` and the weight does
  not grow; `Grows.trans` chains sublayers, so six sublayers of coefficient `√m` give one whole
  layer of coefficient `6 √m`.
* `local_step`, `layer_step`, `tsum_step`, `avg_tsum_step`: the one-step inequalities.
* `pay_step`: an attempt whose value differs from a branch combination by at most `fee √wt` in
  amplitude is paid from the meter `r + 1`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum StaticWave.Cut
open scoped ENNReal

/-- The side state of the metered grouped induction. `valid g cl h r cap ρ` is validity with `h`
direct layers and `r` signing attempts left at residual capacities `cap`. -/
structure MeterBook (D : QReg) (C H Q : Type) where
  valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Q → ℕ) → SubState (A × D) → Prop
  bank : ∀ {A : QReg}, H → (Q → ℕ) → SubState (A × D) → ℝ≥0∞
  rate : H → (Q → ℕ) → ℝ≥0∞
  verify : ℝ≥0∞
  fixed : ℝ≥0∞
  fee : ℝ≥0∞

namespace MeterBook

variable {D : QReg} {C H Q : Type} (a : MeterBook D C H Q) {A B E : QReg}

/-- The constant-fee book at fixed meters `h` and `r`. -/
noncomputable def toReserve (h r : ℕ) : ReserveBook D C H Q where
  valid g cl cap ρ := a.valid g cl h r cap ρ
  bank := a.bank
  rate := a.rate
  verify := a.verify
  fixed := a.fixed + r * a.fee

/-- The metered reserve, with `h` layers each paid by `c` and `r` attempts each paid by `fee`. -/
noncomputable def bound (c : ℝ≥0∞) (g : H) (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (A × D)) :
    ℝ≥0∞ :=
  reserve (a.bank g cap ρ) (a.rate g cap * wt ρ) (wt ρ) (a.verify + h * c) (a.fixed + r * a.fee)

theorem bound_eq (c : ℝ≥0∞) (g : H) (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (A × D)) :
    a.bound c g h r cap ρ = (a.toReserve h r).bound c g h cap ρ := rfl

theorem bound_mono (c : ℝ≥0∞) (g : H) {h h' r r' : ℕ} (hh : h ≤ h') (hr : r ≤ r')
    (cap : Q → ℕ) (ρ : SubState (A × D)) : a.bound c g h r cap ρ ≤ a.bound c g h' r' cap ρ :=
  reserve_mono le_rfl le_rfl le_rfl
    (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hh) _))
    (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hr) _))

/-- One more attempt left adds one fee to the additive amplitude. -/
theorem bound_succ (c : ℝ≥0∞) (g : H) (h r : ℕ) (cap : Q → ℕ) (ρ : SubState (A × D)) :
    a.bound c g h (r+1) cap ρ =
      reserve (a.bank g cap ρ) (a.rate g cap * wt ρ) (wt ρ) (a.verify + h * c)
        (a.fixed + r * a.fee + a.fee) := by
  unfold bound
  rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem bound_zero_bank (c : ℝ≥0∞) {g : H} (h r : ℕ) {cap : Q → ℕ} {ρ : SubState (A × D)}
    (h0 : a.bank g cap ρ = 0) :
    a.bound c g h r cap ρ =
      (a.verify + h * c) * (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) +
        (a.fixed + r * a.fee) * wt ρ ^ (2⁻¹ : ℝ) :=
  (a.toReserve h r).bound_zero_bank c h h0

/-- **A local instrument.** The aggregate bank contracts; record, meters and capacities are
unchanged. -/
theorem local_step {ι : Type} {Y : ι → QReg} (c : ℝ≥0∞) {g : H} {h r : ℕ} {cap : Q → ℕ}
    {ρ : SubState (A × D)} (d : DSubInstrument (A × D) ι (fun i ↦ Y i × D))
    (hd : (∑' i, a.bank (A := Y i) g cap (d.post ρ i)) ≤ a.bank g cap ρ)
    {f : ι → ℝ≥0∞} (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c g h r cap (d.post ρ i)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ a.bound c g h r cap ρ :=
  (a.toReserve h r).local_step c d hd hf

/-! ## Growth of the bank under a state map -/

/-- The bank grows by at most `c √(rate wt)` from `ρ` to `σ`, and the weight does not grow. -/
structure Grows (c : ℝ≥0∞) (g : H) (cap : Q → ℕ) (ρ : SubState (A × D)) (σ : SubState (B × D)) :
    Prop where
  wt_le : wt σ ≤ wt ρ
  root_le : a.bank g cap σ ^ (2⁻¹ : ℝ) ≤
    a.bank g cap ρ ^ (2⁻¹ : ℝ) + c * (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ)

variable {a}

/-- A map that does not increase the bank or the weight grows at no cost. -/
theorem Grows.of_le {c : ℝ≥0∞} {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hw : wt σ ≤ wt ρ) (hb : a.bank g cap σ ≤ a.bank g cap ρ) :
    a.Grows c g cap ρ σ :=
  ⟨hw, (ENNReal.rpow_le_rpow hb (by norm_num)).trans le_self_add⟩

theorem Grows.mono {c c' : ℝ≥0∞} {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hg : a.Grows c g cap ρ σ) (hc : c ≤ c') : a.Grows c' g cap ρ σ :=
  ⟨hg.wt_le, hg.root_le.trans (add_le_add le_rfl (mul_le_mul_left hc _))⟩

/-- **Sublayers chain**: the coefficients add. -/
theorem Grows.trans {c₁ c₂ : ℝ≥0∞} {g : H} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} {τ : SubState (E × D)} (h₁ : a.Grows c₁ g cap ρ σ)
    (h₂ : a.Grows c₂ g cap σ τ) : a.Grows (c₁ + c₂) g cap ρ τ := by
  refine ⟨h₂.wt_le.trans h₁.wt_le, h₂.root_le.trans ?_⟩
  have hr : (a.rate g cap * wt σ) ^ (2⁻¹ : ℝ) ≤ (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) :=
    ENNReal.rpow_le_rpow (mul_le_mul_right h₁.wt_le _) (by norm_num)
  calc a.bank g cap σ ^ (2⁻¹ : ℝ) + c₂ * (a.rate g cap * wt σ) ^ (2⁻¹ : ℝ)
      ≤ a.bank g cap ρ ^ (2⁻¹ : ℝ) + c₁ * (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) +
          c₂ * (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) :=
        add_le_add h₁.root_le (mul_le_mul_right hr _)
    _ = a.bank g cap ρ ^ (2⁻¹ : ℝ) + (c₁ + c₂) * (a.rate g cap * wt ρ) ^ (2⁻¹ : ℝ) := by
        rw [add_mul, add_assoc]

/-- A map is reached from itself at no cost. -/
theorem Grows.refl (c : ℝ≥0∞) (g : H) (cap : Q → ℕ) (ρ : SubState (A × D)) : a.Grows c g cap ρ ρ :=
  Grows.of_le le_rfl le_rfl

variable (a)

/-- **A layer.** One fewer layer at the post-state costs `c`, the attempt meter is unchanged. -/
theorem layer_step (c : ℝ≥0∞) {g : H} {h r : ℕ} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {σ : SubState (B × D)} (hg : a.Grows c g cap ρ σ) :
    a.bound c g h r cap σ ≤ a.bound c g (h+1) r cap ρ := by
  have := (a.toReserve h r).layer_step (B := B) c (Nat.le_add_left 1 h) g cap hg.wt_le hg.root_le
  rwa [Nat.add_sub_cancel] at this

/-! ## Attempts -/

variable {ι : Type} {Y : ι → QReg}

/-- **Branches of an attempt.** Each branch may carry its own record; bank, rate and weight are
summed before taking roots. -/
theorem tsum_step (c : ℝ≥0∞) {g : H} (g' : ι → H) {h r : ℕ} {cap cap' : Q → ℕ}
    {ρ : SubState (A × D)} (σ : ∀ i, SubState (Y i × D)) {f : ι → ℝ≥0∞}
    (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c (g' i) h r cap' (σ i))
    (hb : (∑' i, a.bank (A := Y i) (g' i) cap' (σ i)) ≤ a.bank g cap ρ)
    (hr : (∑' i, a.rate (g' i) cap' * wt (σ i)) ≤ a.rate g cap * wt ρ)
    (hw : (∑' i, wt (σ i)) ≤ wt ρ) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ a.bound c g h r cap ρ :=
  (reserve_tsum hf).trans (reserve_mono hb hr hw le_rfl le_rfl)

/-- **A sampled attempt.** An average over a finite private start of branch sums. -/
theorem avg_tsum_step {Θ : Type} [Fintype Θ] (c : ℝ≥0∞) {g : H} (g' : Θ → ι → H) {h r : ℕ}
    {cap cap' : Q → ℕ} {ρ : SubState (A × D)} (σ : Θ → ∀ i, SubState (Y i × D))
    {f : Θ → ι → ℝ≥0∞}
    (hf : ∀ θ i, f θ i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c (g' θ i) h r cap' (σ θ i))
    (hb : avg (fun θ ↦ ∑' i, a.bank (A := Y i) (g' θ i) cap' (σ θ i)) ≤ a.bank g cap ρ)
    (hr : avg (fun θ ↦ ∑' i, a.rate (g' θ i) cap' * wt (σ θ i)) ≤ a.rate g cap * wt ρ)
    (hw : avg (fun θ ↦ ∑' i, wt (σ θ i)) ≤ wt ρ) :
    avg (fun θ ↦ ∑' i, f θ i) ^ (2⁻¹ : ℝ) ≤ a.bound c g h r cap ρ :=
  (reserve_avg fun θ ↦ reserve_tsum (hf θ)).trans (reserve_mono hb hr hw le_rfl le_rfl)

/-- **The fee of an attempt.** A value within `fee √wt` in amplitude of a quantity bounded at
meter `r` is bounded at meter `r + 1`. -/
theorem pay_step (c : ℝ≥0∞) {g : H} {h r : ℕ} {cap : Q → ℕ} {ρ : SubState (A × D)}
    {x y : ℝ≥0∞} (hx : x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) + a.fee * wt ρ ^ (2⁻¹ : ℝ))
    (hy : y ^ (2⁻¹ : ℝ) ≤ a.bound c g h r cap ρ) :
    x ^ (2⁻¹ : ℝ) ≤ a.bound c g h (r+1) cap ρ := by
  refine hx.trans ((add_le_add hy le_rfl).trans_eq ?_)
  rw [bound_succ]
  unfold bound reserve
  ring

/-- A quantity bounded at meter `r` is bounded at meter `r + 1`: an attempt that needs no fee. -/
theorem free_step (c : ℝ≥0∞) {g : H} {h r : ℕ} {cap : Q → ℕ} {ρ : SubState (A × D)} {x : ℝ≥0∞}
    (hx : x ≤ a.bound c g h r cap ρ) : x ≤ a.bound c g h (r+1) cap ρ :=
  hx.trans (a.bound_mono c g le_rfl (Nat.le_succ r) cap ρ)

end MeterBook

end leanSphincs.QuantumGame.Multi.Qrpm
