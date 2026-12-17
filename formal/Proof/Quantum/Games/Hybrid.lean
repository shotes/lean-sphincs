module

public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Games.Total
public import Proof.Quantum.Games.Pointwise

@[expose] public section

namespace leanSphincs.QuantumGame.Compare

open _root_.Quantum
open scoped ENNReal

variable {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg}

theorem root_mono {x y : ℝ≥0∞} (h : x ≤ y) : x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_le_rpow h (by norm_num)

theorem root_add {x y z : ℝ≥0∞} (h : x ≤ y + z) :
    x ^ (2⁻¹ : ℝ) ≤ y ^ (2⁻¹ : ℝ) + z ^ (2⁻¹ : ℝ) :=
  (root_mono h).trans (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

theorem direct_cost (q δ : ℝ≥0∞) :
    (q * (4 * (q * δ))) ^ (2⁻¹ : ℝ) = 2 * q * δ ^ (2⁻¹ : ℝ) := by
  rw [show q * (4 * (q * δ)) = (2 * q) ^ 2 * δ by ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- Direct calls are charged to the *aggregate* budget. Classical changes cost the square
root of their total mass, not the sum of their individual amplitudes. The hidden seed `t`
is independent of the reference game, but the changes at different ports may be correlated. -/
theorem compare_fixed_pk (A : Action R) (B : Θ → Action R) (h : Honest) (g : Θ → Honest)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) {δ η ν : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (hp : ∀ t, h.pk = (g t).pk)
    (hs : ∀ m, avg (fun t ↦ flag (h.sign m ≠ (g t).sign m)) ≤ η)
    (hv : ∀ f, avg (fun t ↦ flag (h.verify f ≠ (g t).verify f)) ≤ ν) :
    avg (fun t ↦ win (B t) (g t) a) ^ (2⁻¹ : ℝ) ≤
      win A h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) := by
  refine (avg_three _ _ _ _ (fun t ↦ compare_pointwise A (B t) h (g t) ha (hp t))).trans ?_
  rw [avg_mul, avg_mul, ← direct_cost]
  refine add_le_add (add_le_add (root_add (avg_event A h g a hv)) (root_mono ?_))
    (root_mono (avg_differing A h g ha hs))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (avg_changed A B h ha hb) zero_le)
    zero_le

theorem win_le_of_agree (A : Action R) (h g : Honest) (a : Adversary R) {bad : Prop}
    (e : ¬bad → h = g) : win A h a ≤ win A g a + flag bad := by
  by_cases b : bad
  · rw [flag_true b]; exact (win_le_one A h a).trans le_add_self
  · rw [flag_false b, add_zero, e b]

/-- A public-key disagreement (or any exceptional setup) is paid once. Neither party must
be lossless and no conditioning of the hidden random variable occurs. -/
theorem compare_games (A : Action R) (B : Θ → Action R) (h : Honest) (g : Θ → Honest)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) {δ η ν κ : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ)
    (bad : Θ → Prop) (hk : avg (fun t ↦ flag (bad t)) ≤ κ)
    (hp : ∀ t, ¬bad t → h.pk = (g t).pk)
    (hs : ∀ m, avg (fun t ↦ flag (¬bad t ∧ h.sign m ≠ (g t).sign m)) ≤ η)
    (hv : ∀ f, avg (fun t ↦ flag (¬bad t ∧ h.verify f ≠ (g t).verify f)) ≤ ν) :
    avg (fun t ↦ win (B t) (g t) a) ^ (2⁻¹ : ℝ) ≤
      win A h a ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) +
        (s * η) ^ (2⁻¹ : ℝ) + κ ^ (2⁻¹ : ℝ) := by
  classical
  let G (t : Θ) := if bad t then h else g t
  have he : avg (fun t ↦ win (B t) (g t) a) ≤ avg (fun t ↦ win (B t) (G t) a) + κ := by
    refine le_trans ?_ (add_le_add le_rfl hk)
    rw [← avg_add]
    exact avg_mono fun t ↦ win_le_of_agree _ _ _ _ fun ht ↦ by simp [G, ht]
  refine (root_add he).trans (add_le_add (compare_fixed_pk A B h G ha hb ?_ ?_ ?_) le_rfl)
  · intro t
    by_cases e : bad t
    · simp [G, e]
    · simpa only [G, ite_eq_right e] using hp t e
  · intro m
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hs m)
    by_cases e : bad t <;> simp [G, e]
  · intro f
    refine le_trans (avg_mono fun t ↦ flag_mono ?_) (hv f)
    by_cases e : bad t <;> simp [G, e]

theorem compare_hidden (A : Action R) (B : Θ → Action R) (h : Honest)
    {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) {δ : ℝ≥0∞}
    (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ) :
    avg (fun t ↦ win (B t) h a) ^ (2⁻¹ : ℝ) ≤ win A h a ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) := by
  have hz : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  simpa only [mul_zero, hz, add_zero] using compare_fixed_pk A B h (fun _ ↦ h) ha hb
    (fun _ ↦ rfl) (η := 0) (ν := 0) (fun _ ↦ avg_le fun _ ↦ by simp)
    (fun _ ↦ avg_le fun _ ↦ by simp)

end leanSphincs.QuantumGame.Compare
