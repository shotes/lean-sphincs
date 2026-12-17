module

public import Proof.Qrpm.Multi.Compare
public import Proof.Qrpm.Multi.Instances
public import Proof.Qrpm.Histories
public import Proof.Qrpm.Parallel.Histories

@[expose] public section

/-!
# The history comparison for `n` users and batched layers

Each user has the scalar reference histories (`QuantumGame.Qrpm.Histories`) at one and the same
reference permutation `π`. The key histories are concatenated: a setup disagreement of *any* user
is paid once at `n · 2^30 · δ`. Each request `(u, m)` is charged along the history of user `u`
(`2^35 · δ`) against the total signing budget `B`, and the forgery `(u, f)` along the one physical
verifier history of the user it names (`920 · δ`). A direct layer of width `P` has density `P · δ`
(`Parallel.Qrpm.support_layer`), including duplicate lanes and opposite directions.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Qrpm (Permutation Preserves Histories prob_history)
open scoped ENNReal

/-- Cost in square-root probability of one comparison of the tagged game: verifier, `q` layers
of width `P`, a total of `B` requests and the key histories of `n` users. -/
noncomputable def cost (n P q B : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  (920 * δ) ^ (2⁻¹ : ℝ) + 2 * q * (P * δ) ^ (2⁻¹ : ℝ) +
    (B * (2^35 * δ)) ^ (2⁻¹ : ℝ) + (n * (2^30 * δ)) ^ (2⁻¹ : ℝ)

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] {n P : ℕ}

/-- **Histories of `n` users.** The tagged game at a hidden family `τ` against the tagged game at
the reference permutation, for any honest vectors with reference histories at `π`. -/
theorem compare_histories (π : Permutation) (τ : Θ → Permutation)
    (g : Permutation → Honest n) (c : ∀ i, Histories π fun σ ↦ g σ i)
    {a : Adversary n P Parallel.Rpm} {q B s : ℕ} (ha : Bounded a q B s) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ) :
    avg (fun θ ↦ winOf (Parallel.oracle P (rpmAction (τ θ))) (g (τ θ)) a) ^ (2⁻¹ : ℝ) ≤
      winOf (Parallel.oracle P (rpmAction π)) (g π) a ^ (2⁻¹ : ℝ) + cost n P q B δ := by
  classical
  let bad (θ : Θ) := ∃ i ∈ (Finset.univ : Finset (Fin n)).toList, ¬Preserves π (τ θ) (c i).key
  have hk : avg (fun θ ↦ flag (bad θ)) ≤ n * (2^30 * δ) := by
    have h := avg_flag_list (Finset.univ : Finset (Fin n)).toList
      (fun i θ ↦ ¬Preserves π (τ θ) (c i).key) fun i ↦ by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc (c i).key_length
          (P := fun θ ↦ ¬Preserves π (τ θ) (c i).key) (fun _ h hn ↦ hn h)
    rwa [Finset.length_toList, Finset.card_univ, Fintype.card_fin] at h
  have key (θ : Θ) (hθ : ¬bad θ) (i : Fin n) : Preserves π (τ θ) (c i).key :=
    not_not.mp fun hn ↦ hθ ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), hn⟩
  have hs (u : Fin n) (m : Req) :
      avg (fun θ ↦ flag (¬bad θ ∧ (g π u).sign m ≠ (g (τ θ) u).sign m)) ≤ 2^35 * δ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using prob_history π τ hc ((c u).sign_length m)
      (P := fun θ ↦ ¬bad θ ∧ (g π u).sign m ≠ (g (τ θ) u).sign m)
      (fun θ h hn ↦ hn.2 ((c u).signed m (τ θ) (key θ hn.1 u) h))
  have hv (f : Forgery n) :
      avg (fun θ ↦ flag (¬bad θ ∧ (g π f.1).verify f.2 ≠ (g (τ θ) f.1).verify f.2)) ≤
        920 * δ := by
    simpa only [Nat.cast_ofNat] using prob_history π τ hc ((c f.1).verify_length f.2)
      (P := fun θ ↦ ¬bad θ ∧ (g π f.1).verify f.2 ≠ (g (τ θ) f.1).verify f.2)
      (fun θ h hn ↦ hn.2 ((c f.1).checked f.2 (τ θ) (key θ hn.1 f.1) h))
  have main := compare_games (Parallel.act P (rpmAction π))
    (fun θ ↦ Parallel.act P (rpmAction (τ θ))) (g π) (fun θ ↦ g (τ θ))
    (fun pk ↦ (ha pk).1) (fun pk ↦ (ha pk).2.1) (Parallel.Qrpm.support_layer π τ hc) bad hk
    (fun θ hθ i ↦ (c i).pk (τ θ) (key θ hθ i)) hs hv
  simp only [cost, add_assoc] at main ⊢
  exact main

end leanSphincs.QuantumGame.Multi.Qrpm
