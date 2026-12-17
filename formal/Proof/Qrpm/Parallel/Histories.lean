module

public import Proof.Qrpm.Cost
public import Proof.Quantum.Parallel.Compare

@[expose] public section

/-!
# The history comparison for one batched layer

The reference histories of the scalar proof (`Qrpm.Histories`) are reused unchanged: they only
concern the honest algorithms, which never make a direct call. A direct layer of width `P` is a
single basis tuple of the register `reg P Ports`. The action of the batch differs only if one of
its lanes does (`avg_changed_act`), with no assumption on repeated inputs, related forward/inverse
inputs or opposite directions in the same layer. Hence the lane density `δ` becomes `P * δ` for
the layer, and `compare_games` is applied once per layer, while each step of the deterministic
honest histories is still charged at the lane density `δ`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumGame.Qrpm
open scoped ENNReal

/-- Cost in square-root probability for `q` layers of width `P` and `s` signing requests. Only
the layer term sees the width. -/
noncomputable def cost (P q s : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (920 * δ) ^ (2⁻¹ : ℝ) + 2 * q * (P * δ) ^ (2⁻¹ : ℝ) +
    (s * (2^35 * δ)) ^ (2⁻¹ : ℝ) + (2^30 * δ) ^ (2⁻¹ : ℝ)

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] {P : ℕ}

omit [Nonempty Θ] in
/-- A lane density `δ` of the basis answers bounds the density of every basis tuple of a layer
by `P * δ`. -/
theorem support_layer (π : Permutation) (τ : Θ → Permutation) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    ∀ i x, avg (fun θ ↦ flag (act P (rpmAction π) i x ≠ act P (rpmAction (τ θ)) i x)) ≤
      P * δ :=
  avg_changed_act (rpmAction π) (fun θ ↦ rpmAction (τ θ)) (support_action π τ hc)

theorem compare_histories (π : Permutation) (τ : Θ → Permutation)
    (g : Permutation → Honest) (c : Histories π g)
    {a : Adversary P Ports} {q s : ℕ} (ha : Bounded a q s) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    avg (fun θ ↦ win (act P (rpmAction (τ θ))) (g (τ θ)) a) ^ (2⁻¹ : ℝ) ≤
      win (act P (rpmAction π)) (g π) a ^ (2⁻¹ : ℝ) + cost P q s δ := by
  classical
  let bad (θ : Θ) := ¬ Preserves π (τ θ) c.key
  have hk : avg (fun θ ↦ flag (bad θ)) ≤ 2^30 * δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc c.key_length
      (P := bad) (fun _ h hn ↦ hn h)
  have hs (m : Req) : avg (fun θ ↦ flag (¬bad θ ∧ (g π).sign m ≠ (g (τ θ)).sign m)) ≤
      2^35 * δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc (c.sign_length m)
      (P := fun θ ↦ ¬bad θ ∧ (g π).sign m ≠ (g (τ θ)).sign m)
      (fun θ h hn ↦ hn.2 (c.signed m (τ θ) (not_not.mp hn.1) h))
  have hv (f : F) : avg (fun θ ↦ flag (¬bad θ ∧ (g π).verify f ≠ (g (τ θ)).verify f)) ≤
      920 * δ := by
    simpa only [Nat.cast_ofNat] using prob_history π τ hc (c.verify_length f)
      (P := fun θ ↦ ¬bad θ ∧ (g π).verify f ≠ (g (τ θ)).verify f)
      (fun θ h hn ↦ hn.2 (c.checked f (τ θ) (not_not.mp hn.1) h))
  simpa only [cost, add_assoc, Function.comp_apply] using compare_games (act P (rpmAction π))
    (fun θ ↦ act P (rpmAction (τ θ))) (g π) (g ∘ τ) ha (support_layer π τ hc) bad hk
    (fun θ h ↦ c.pk (τ θ) (not_not.mp h)) hs hv

end leanSphincs.QuantumGame.Parallel.Qrpm
