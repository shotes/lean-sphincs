module

public import Proof.Qrpm.Parallel.ShortExempt
public import Proof.Qrpm.Parallel.ShortFresh
public import Proof.Qrpm.Assembly.ScanTargetCross
public import Proof.Qrpm.Assembly.BookCharge
public import Proof.Qrpm.Assembly.DeployBook

@[expose] public section

/-!
# The crossings of the book's scans into the short event

The parallel analog of `Assembly/BookCross.crossings`, for the short event `bad7` at the union
ceiling `2^156`. Every candidate of a scanned trajectory has three reads:

* `k` and `k'`: a fresh capacity read enters `bad7` from outside it with at most
  `crossBound (2^79 + Tg) / 2^512` of the weight (the port fraction of §5.4 on the union with the
  frozen registry, `card_filter_updK_bad7_le`, `card_filter_updK'_bad7_le`), at most
  `crossingFee = 2^-176` at grade `Tg ≤ 2^156` (`crossK_bad7`, `crossK'_bad7`);
* `h`: zero, the digest at the call's capacity is exempt on the pushed page by uniqueness of short
  tails against the singleton tail (`Book.crossH7_page`).

Hence `crossings7`: `Trial.Crossings` at grade `Tg ≤ 2^156` with fees `2^-176, 2^-176, 0`,
replacing the scalar `2^-240` at `2^72`. `crossing_small`, `witness_small`: the amplitude of the
crossings and the two cell witnesses of a call is at most `5 · 2^-88`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Live Trial
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
open GraphRuntime.Staged.Pruning (Prepared)
open scoped Classical ENNReal

/-- **The crossing allowance** of a fresh capacity read at the enlarged room. -/
noncomputable def crossingFee : ℝ≥0∞ := ((2 : ℝ≥0∞)^176)⁻¹

/-- A count over `2^512` capacities as a dyadic fraction. -/
theorem frac_le_inv_pow {n e : ℕ} (hn : n * 2 ^ e ≤ 2 ^ 512) :
    (n : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ e : ℝ≥0∞)⁻¹ := by
  have h := natCast_div_le_natCast_div (n := n) (m := 2 ^ 512) (p := 1) (q := 2 ^ e)
    (by positivity) (by rw [mul_one]; exact hn)
  have e' : ((2 ^ e : ℕ) : ℝ≥0∞) = 2 ^ e := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e', Nat.cast_one, one_div] at h
  rw [card_keccakCapacity]
  exact h

/-- **The port fraction at the union ceiling**: with at most `2^79` frozen and `2^156` live rows
per table, the union has fewer than `2^157` rows, so `crossBound / 2^512 ≤ 2^-176`. -/
theorem crossBound_frac {ND : ℕ} (hND : ND ≤ 2 ^ 156) :
    (crossBound (2 ^ 79 + ND) : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ crossingFee :=
  frac_le_inv_pow (crossBound_mul_le_of (k := 157) (by omega) (by norm_num))

/-- **The sharp port fraction** `c(T) ≤ 2^-184` at union tables of at most `2^156 - 1` rows,
e.g. live grade `≤ 2^155`. -/
theorem crossBound_frac184 {ND : ℕ} (hND : ND ≤ 2 ^ 155) :
    (crossBound (2 ^ 79 + ND) : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 184 : ℝ≥0∞)⁻¹ :=
  frac_le_inv_pow (crossBound_mul_le_of (k := 156) (by omega) (by norm_num))

theorem crossingFee_root : crossingFee ^ (2⁻¹ : ℝ) = ((2 : ℝ≥0∞)^88)⁻¹ :=
  Curves.root_inv_pow' 88 176 rfl

/-- The two cell witnesses of a call fit the crossing allowance. -/
theorem witness_small : 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ crossingFee := by
  rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have h : ((2:ℝ≥0∞)^512)⁻¹ ≤ (2^177)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by decide))
  exact (mul_le_mul' le_rfl h).trans (by unfold crossingFee; ennreal_num)

/-- **The amplitude of a call's crossings** (two capacity reads, the exempt `h` read and two cell
witnesses of mass `e ≤ crossingFee`) is at most `5 · 2^-88`. -/
theorem crossing_small {e : ℝ≥0∞} (he : e ≤ crossingFee) :
    crossingFee ^ (2⁻¹ : ℝ) + crossingFee ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
        2 * e ^ (2⁻¹ : ℝ) ≤ 5 * ((2 : ℝ≥0∞)^88)⁻¹ := by
  have h : e ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞)^88)⁻¹ :=
    (Compare.root_mono he).trans_eq crossingFee_root
  rw [ENNReal.zero_rpow_of_pos (by norm_num), add_zero, crossingFee_root]
  calc _ ≤ ((2 : ℝ≥0∞)^88)⁻¹ + ((2 : ℝ≥0∞)^88)⁻¹ + 2 * ((2 : ℝ≥0∞)^88)⁻¹ :=
        add_le_add le_rfl (mul_le_mul' le_rfl h)
    _ = 4 * ((2 : ℝ≥0∞)^88)⁻¹ := by ring
    _ ≤ 5 * ((2 : ℝ≥0∞)^88)⁻¹ := mul_le_mul' (by norm_num) le_rfl

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The `k` read of every digest call crosses into the short event with mass at most `2^-176`**
of the weight, at actual grade `Tg ≤ 2^156`. -/
theorem crossK_bad7 (hπ : PermGood π 18) (hS : SparseLines π)
    (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg} (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : X × Z) {Tg : ℕ} (hTg : Tg ≤ 2 ^ 156) :
    letI := p.params
    CrossK (A := A) m₀ π p (material p P T) y f s Tg crossingFee
      (bad7 (M := M) π p P T y f t j d) := by
  let _ := p.params
  intro σ hf hE hg
  refine (ScanTarget.tsum_diag_qK_le m₀ _ s.1
    {u | Fresh false s.1 u ∧ u ∉ bad7 (M := M) π p P T y f t j d ∧
      GraphRuntime.Staged.Pruning.grade π (material p P T) y f u ≤ Tg} (crossBound (2 ^ 79 + Tg))
    (fun u hu ↦ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right (crossBound_frac hTg) zero_le)
  · have hx : u.1.2.1 s.1 = none := by
      have h := hu.1
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK_bad7_le hπ hS hu.2.1 hx
      ((Room.live_le_grade p (material p P T) π y f u).trans hu.2.2)
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

/-- **The `k'` read of every digest call crosses into the short event with mass at most
`2^-176`** of the weight, on guards inside the fresh `k'` cell, at actual grade `Tg ≤ 2^156`. -/
theorem crossK'_bad7 (hπ : PermGood π 18) (hS : SparseLines π)
    (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg} (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params))
    (G₁ : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Set (Live.State X Z (@Joint.Coord p.params) M))
    (hG : ∀ s r₁, G₁ s r₁ ⊆ {u | Fresh true (wv π s r₁).1 u}) (s : X × Z) {Tg : ℕ}
    (hTg : Tg ≤ 2 ^ 156) :
    letI := p.params
    CrossK' (A := A) m₀ π p (material p P T) y f G₁ s Tg crossingFee
      (bad7 (M := M) π p P T y f t j d) := by
  let _ := p.params
  intro r₁ σ hf hE hg
  refine (ScanTarget.tsum_diag_qK'_le m₀ _ (wv π s r₁).1
    {u | u ∈ G₁ s r₁ ∧ u ∉ bad7 (M := M) π p P T y f t j d ∧
      GraphRuntime.Staged.Pruning.grade π (material p P T) y f u ≤ Tg} (crossBound (2 ^ 79 + Tg))
    (fun u hu ↦ hG s r₁ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right (crossBound_frac hTg) zero_le)
  · have hx : u.1.2.2 (wv π s r₁).1 = none := by
      have h := hG s r₁ hu.1
      simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK'_bad7_le hπ hS hu.2.1 hx
      ((Room.live_le_grade p (material p P T) π y f u).trans hu.2.2)
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

/-- **All three reads of every candidate on a specified trajectory, against the short event.**
The two capacity reads cross with at most `2^-176` at grade `Tg ≤ 2^156`; the digest at their
address is exempt on the pushed page. -/
theorem crossings7 (hp : Prepared π p P T y f t) (hS : SparseLines π)
    (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg} (u : GraphRuntime.Staged.Mark M) (m : Req) (w : Word)
    (j : @Journal p.params) (tr : List (Base × HashOutput))
    (d : Multiset (@Security.ForsPrice.View p.params))
    (hoff : letI := p.params; ∀ b ∈ tr.map Prod.fst, (frozen (material p P T) π y f).2.1
      (Trial.inState (Trial.dinp p P T y f m b)).1 = none) {Tg : ℕ} (hTg : Tg ≤ 2 ^ 156) :
    letI := p.params
    Trial.Crossings (A := A) m₀ π (Book.G₁ π p P T y f t) (Book.G₂ π p P T y f t)
      (Trial.dinp p P T y f m) u p (material p P T) y f Tg (tr.map Prod.fst)
      crossingFee crossingFee 0
      (bad7 (M := M) π p P T y f t (j.push (DeployTrial.page π p P T y f t m w tr)) d) := by
  let _ := p.params
  constructor
  · exact fun _ _ _ _ _ _ h ↦ h.1.1
  · exact fun _ _ _ _ _ h ↦ h.1
  · exact fun _ _ ↦ crossK_bad7 π p P T y f t hp.perm hS m₀ _ _ _ hTg
  · exact fun h _ _ ↦ crossK'_bad7 π p P T y f t hp.perm hS m₀ _ _ (Trial.WG₁ (Book.G₁ π p P T y f t h))
      (fun _ _ _ hσ ↦ hσ.1.1) _ hTg
  · exact fun h b hb ↦ Book.crossH7_page (π := π) (t := t) m₀ (j := j)
      (r := DeployTrial.page π p P T y f t m w tr) (b := b) hb rfl (hoff b hb) d h _ _

end leanSphincs.QuantumGame.Parallel.Qrpm

end
