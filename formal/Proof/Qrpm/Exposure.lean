module

public import Proof.Qrpm.Plan
public import Proof.Quantum.Games.Hybrid

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private QuantumBridge
open scoped ENNReal

abbrev Permutation := Equiv.Perm KeccakState
abbrev Ports := rpmReg (X × Z)

def publicH (π : Permutation) : Hash := (hashesOf π).keccak256

theorem publicH_length (π : Permutation) (x : Bytes) : (publicH π x).length = 32 :=
  (hashesOf_sized π).keccak256 x

/-- Reindex iid outputs so the disclosed data and hidden remainders are independent. -/
theorem avg_coordinates {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (e : KeccakState ≃ A × B) (f : (I → KeccakState) → ℝ≥0∞) :
    avg f = avg fun a : I → A ↦ avg fun b : I → B ↦ f (fun i ↦ e.symm (a i, b i)) := by
  let d : (I → KeccakState) ≃ (I → A) × (I → B) :=
    ((Equiv.refl I).arrowCongr e).trans (Equiv.arrowProdEquivProdArrow I (fun _ ↦ A) (fun _ ↦ B))
  rw [← avg_equiv d.symm f, avg_prod]
  rfl

theorem avg_expose {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (e : KeccakState ≃ A × B) (f : Seed → (I → KeccakState) → Permutation → ℝ≥0∞) :
    (avg fun s ↦ avg fun v ↦ avg (f s v)) =
    avg fun a : I → A ↦ avg fun π ↦ avg fun θ : Seed × (I → B) ↦
      f θ.1 (fun i ↦ e.symm (a i, θ.2 i)) π := by
  rw [avg_comm, avg_coordinates e]
  refine avg_congr fun a ↦ ?_
  conv_rhs => rw [avg_comm]
  simp only [avg_prod (T := Seed)]
  rw [avg_comm]

@[simp] theorem rate_fillRate (r : Edge → Rate) (z : Edge → Cap) (j : Edge) :
    Keccak.rateBytes (fillRate r z j) = r j := by
  rw [← rateEquiv_fst, fillRate, Equiv.apply_symm_apply]

@[simp] theorem visibleP_fillRate (r : Edge → Rate) (z : Edge → Cap) :
    visibleP (fillRate r z) = keyP (r none) := by rw [visibleP, rate_fillRate]

@[simp] theorem visibleK_fillRate (r : Edge → Rate) (z : Edge → Cap) :
    visibleK (fillRate r z) = keyK (r none) := by rw [visibleK, rate_fillRate]

@[simp] theorem visibleT_fillRate (r : Edge → Rate) (z : Edge → Cap) :
    visibleT (fillRate r z) = streams r := by
  exact congrArg streams (funext (rate_fillRate r z))

@[simp] theorem visibleR_fillHead (r : Bases) (z : Req → Tail) : visibleR (fillHead r z) = r := by
  funext m
  rw [visibleR, ← headEquiv_fst, fillHead, Equiv.apply_symm_apply]

/-- The action on the query and XOR registers can differ only when the corresponding
basis answer does. The answer register is unrestricted. -/
theorem support_action {Θ : Type} [Fintype Θ] (π : Permutation) (τ : Θ → Permutation)
    {δ : ℝ≥0∞} (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    ∀ i x, avg (fun θ ↦ flag (rpmAction π i x ≠ rpmAction (τ θ) i x)) ≤ δ := by
  rintro (_ | _) ⟨x, y⟩
  · refine le_trans (avg_mono fun θ ↦ flag_mono (mt ?_))
      (hc (.forward (keccakStateEquiv.symm x)))
    intro he
    exact congrArg (fun z ↦ (x, y + keccakStateEquiv z)) he
  · refine le_trans (avg_mono fun θ ↦ flag_mono (mt ?_))
      (hc (.inverse (keccakStateEquiv.symm x)))
    intro he
    exact congrArg (fun z ↦ (x, y + keccakStateEquiv z)) he

end leanSphincs.QuantumGame.Qrpm
