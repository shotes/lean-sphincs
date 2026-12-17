module

public import Proof.Quantum.Compat.Game

@[expose] public section

namespace leanSphincs.QuantumGame

open scoped ENNReal

variable {T S : Type} [Fintype T] [Fintype S]

theorem avg_comm (f : T → S → ℝ≥0∞) :
    avg (fun t ↦ avg (f t)) = avg (fun s ↦ avg fun t ↦ f t s) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

theorem avg_equiv (e : T ≃ S) (f : S → ℝ≥0∞) : avg (fun t ↦ f (e t)) = avg f := by
  rw [avg, avg, Fintype.card_congr e, Equiv.sum_comp e f]

theorem avg_prod (f : T × S → ℝ≥0∞) : avg f = avg fun t ↦ avg fun s ↦ f (t,s) := by
  simp only [avg, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc]

theorem avg_const [Nonempty T] (c : ℝ≥0∞) : avg (fun _ : T ↦ c) = c := by
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem avg_congr {f g : T → ℝ≥0∞} (h : ∀ t, f t = g t) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_mono {f g : T → ℝ≥0∞} (h : ∀ t, f t ≤ g t) : avg f ≤ avg g :=
  mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ h t) _

theorem avg_le [Nonempty T] {f : T → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ t, f t ≤ c) : avg f ≤ c :=
  (avg_mono h).trans_eq (avg_const _)

theorem avg_add (f g : T → ℝ≥0∞) : avg (fun t ↦ f t + g t) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem avg_mul (c : ℝ≥0∞) (f : T → ℝ≥0∞) : avg (fun t ↦ c * f t) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_left_comm]

end leanSphincs.QuantumGame
