module

public import Proof.Quantum.Parallel.Backward

@[expose] public section

/-!
# The grouped book at residual signing capacities

The scalar `Cut.Account` charges a natural number of remaining signing requests. Here the residual
signing capacity is a vector `Q → ℕ`: `Q = Unit` is a pooled total cap and `Q = Fin n` the
per-user caps. The classical context `C` (log, memo) and the auxiliary record `H` (journals) are
arbitrary. There is no per-request allowance and no attempt counter: a request is paid by the bound
of each of its continuations at the decremented capacity.

* `ReserveBook.bound c h k cap ρ`: `√bank + (verify + k c) √(rate wt) + fixed √wt`, with `k`
  layers left.
* `ReserveBook.local_step`, `ReserveBook.layer_step`: a framed local instrument and one whole
  direct layer.
* `ReserveBook.tsum_step`, `ReserveBook.avg_tsum_step`: combine the branch masses, rates and
  weights of a request
  **before** taking roots, with an arbitrary record per branch.
-/

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum StaticWave.Cut
open scoped ENNReal

/-- The side state of the grouped induction, at residual signing capacities `Q → ℕ`. -/
structure ReserveBook (D : QReg) (C H Q : Type) where
  valid : ∀ {A : QReg}, H → C → (Q → ℕ) → SubState (A × D) → Prop
  bank : ∀ {A : QReg}, H → (Q → ℕ) → SubState (A × D) → ℝ≥0∞
  rate : H → (Q → ℕ) → ℝ≥0∞
  verify : ℝ≥0∞
  fixed : ℝ≥0∞

namespace ReserveBook

variable {D : QReg} {C H Q : Type} (a : ReserveBook D C H Q) {A B : QReg}

/-- The reserve with `k` layers left, each paid by a coefficient `c`. -/
noncomputable def bound (c : ℝ≥0∞) (h : H) (k : ℕ) (cap : Q → ℕ) (ρ : SubState (A × D)) :=
  reserve (a.bank h cap ρ) (a.rate h cap * wt ρ) (wt ρ) (a.verify + k * c) a.fixed

theorem bound_mono_layers (c : ℝ≥0∞) (h : H) {k k' : ℕ} (hk : k ≤ k') (cap : Q → ℕ)
    (ρ : SubState (A × D)) : a.bound c h k cap ρ ≤ a.bound c h k' cap ρ :=
  reserve_mono le_rfl le_rfl le_rfl
    (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 hk) _)) le_rfl

theorem bound_zero_bank (c : ℝ≥0∞) {h : H} (k : ℕ) {cap : Q → ℕ} {ρ : SubState (A × D)}
    (h0 : a.bank h cap ρ = 0) :
    a.bound c h k cap ρ =
      (a.verify + k * c) * (a.rate h cap * wt ρ) ^ (2⁻¹ : ℝ) + a.fixed * wt ρ ^ (2⁻¹ : ℝ) := by
  unfold bound reserve
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num), zero_add]

/-- **A local instrument.** The aggregate bank contracts; the record, capacity and number of
layers are unchanged. -/
theorem local_step {ι : Type} {Y : ι → QReg} (c : ℝ≥0∞) {h : H} {k : ℕ} {cap : Q → ℕ}
    {ρ : SubState (A × D)} (d : DSubInstrument (A × D) ι (fun i ↦ Y i × D))
    (hd : (∑' i, a.bank (A := Y i) h cap (d.post ρ i)) ≤ a.bank h cap ρ)
    {f : ι → ℝ≥0∞} (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c h k cap (d.post ρ i)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ a.bound c h k cap ρ :=
  (reserve_branches (p := fun i ↦ a.bank (A := Y i) h cap (d.post ρ i)) d ρ (a.rate h cap) hf).trans
    (reserve_mono hd le_rfl le_rfl le_rfl le_rfl)

/-- **A layer.** One fewer layer at the post-state costs one unit `c` of the coefficient,
whatever the width of the layer. -/
theorem layer_step (c : ℝ≥0∞) {k : ℕ} (hk : 1 ≤ k) (h : H) (cap : Q → ℕ)
    {ρ : SubState (A × D)} {σ : SubState (B × D)} (hm : wt σ ≤ wt ρ)
    (hd : a.bank h cap σ ^ (2⁻¹ : ℝ) ≤
      a.bank h cap ρ ^ (2⁻¹ : ℝ) + c * (a.rate h cap * wt ρ) ^ (2⁻¹ : ℝ)) :
    a.bound c h (k-1) cap σ ≤ a.bound c h k cap ρ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have he : a.verify + ((m+1 : ℕ) : ℝ≥0∞) * c = a.verify + ((m + 1 - 1 : ℕ) : ℝ≥0∞) * c + c := by
    rw [Nat.add_sub_cancel, Nat.cast_succ, add_mul, one_mul, add_assoc]
  unfold bound
  rw [he]
  exact (reserve_mono le_rfl (mul_le_mul_right hm _) hm le_rfl le_rfl).trans
    (reserve_spend_mul _ _ _ hd)

variable {ι : Type} {Y : ι → QReg}

/-- **Branches of a request.** Each branch may carry its own record; bank, rate and weight are
summed before taking roots. -/
theorem tsum_step (c : ℝ≥0∞) {h : H} (g : ι → H) {k : ℕ} {cap cap' : Q → ℕ}
    {ρ : SubState (A × D)} (σ : ∀ i, SubState (Y i × D)) {f : ι → ℝ≥0∞}
    (hf : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c (g i) k cap' (σ i))
    (hb : (∑' i, a.bank (A := Y i) (g i) cap' (σ i)) ≤ a.bank h cap ρ)
    (hr : (∑' i, a.rate (g i) cap' * wt (σ i)) ≤ a.rate h cap * wt ρ)
    (hw : (∑' i, wt (σ i)) ≤ wt ρ) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ a.bound c h k cap ρ :=
  (reserve_tsum hf).trans (reserve_mono hb hr hw le_rfl le_rfl)

/-- **A sampled request.** An average over a finite private start of branch sums. -/
theorem avg_tsum_step {Θ : Type} [Fintype Θ] (c : ℝ≥0∞) {h : H} (g : Θ → ι → H) {k : ℕ}
    {cap cap' : Q → ℕ} {ρ : SubState (A × D)} (σ : Θ → ∀ i, SubState (Y i × D))
    {f : Θ → ι → ℝ≥0∞}
    (hf : ∀ θ i, f θ i ^ (2⁻¹ : ℝ) ≤ a.bound (A := Y i) c (g θ i) k cap' (σ θ i))
    (hb : avg (fun θ ↦ ∑' i, a.bank (A := Y i) (g θ i) cap' (σ θ i)) ≤ a.bank h cap ρ)
    (hr : avg (fun θ ↦ ∑' i, a.rate (g θ i) cap' * wt (σ θ i)) ≤ a.rate h cap * wt ρ)
    (hw : avg (fun θ ↦ ∑' i, wt (σ θ i)) ≤ wt ρ) :
    avg (fun θ ↦ ∑' i, f θ i) ^ (2⁻¹ : ℝ) ≤ a.bound c h k cap ρ :=
  (reserve_avg fun θ ↦ reserve_tsum (hf θ)).trans (reserve_mono hb hr hw le_rfl le_rfl)

end ReserveBook

end leanSphincs.QuantumGame.Multi
