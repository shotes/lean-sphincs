module

public import Proof.Qrpm.Switch
public import Proof.Qrpm.Cost

@[expose] public section

/-! Exact permutation coupling and the reference-world estimate, before any sponge
simulation. The index `J` can include deliberate chains: fitting determines the path, but
an output need not be disjoint from the domain. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private Compare
open scoped ENNReal

variable {J A B : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

def project (e : KeccakState ≃ A × B) (v : J → KeccakState) : J → A := fun j ↦ (e (v j)).1

def reassemble (e : KeccakState ≃ A × B) (r : J → A) (z : J → B) : J → KeccakState :=
  fun j ↦ e.symm (r j,z j)

noncomputable def swapAt (e : KeccakState ≃ A × B)
    (u : Seed → (J → KeccakState) → J → KeccakState) (r : J → A)
    (π : Permutation) (θ : Seed × (J → B)) : Permutation :=
  let v := reassemble e r θ.2
  force (u θ.1 v) v π

theorem reprogram (e : KeccakState ≃ A × B)
    (u : Seed → (J → KeccakState) → J → KeccakState)
    (f : Seed → Permutation → Honest) (g : (J → A) → Permutation → Honest)
    {a : Adversary Ports} {q s : ℕ} (ha : Bounded a q s) {β δ : ℝ≥0∞}
    (unique : ∀ k, UniqueFit (u k))
    (agree : ∀ k v π, Fits (u k v) v π → f k π = g (project e v) π)
    (collision : ∀ k, avg (fun v ↦ flag (¬Good (u k v) v)) ≤ β)
    (support : ∀ r π t,
      avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (swapAt e u r π θ) t)) ≤ δ)
    (hist : ∀ r π, Histories π (g r)) :
    (avg fun k ↦ avg fun π ↦ win (rpmAction π) (f k π) a) ^ (2⁻¹ : ℝ) ≤
    (avg fun r ↦ avg fun π ↦ win (rpmAction π) (g r π) a) ^ (2⁻¹ : ℝ) + cost q s δ +
      β ^ (2⁻¹ : ℝ) := by
  let W (r : J → A) (π : Permutation) := win (rpmAction π) (g r π) a
  have hsw (k : Seed) : (avg fun π ↦ win (rpmAction π) (f k π) a) ≤
      (avg fun v ↦ avg fun π ↦ W (project e v) (force (u k v) v π)) + β := by
    refine le_trans (avg_switch (u k) (unique k) _ (fun v ↦ W (project e v))
      (fun π ↦ win_le_one ..) (fun v π ↦ win_le_one ..) ?_) (add_le_add le_rfl (collision k))
    intro v π _ hv
    rw [agree k v π hv]
  have h := avg_mono hsw
  rw [avg_add, avg_const (T := Seed) β, avg_expose e] at h
  refine (root_add h).trans (add_le_add ?_ le_rfl)
  refine avg_shift _ _ _ fun r ↦ avg_shift _ _ _ fun π ↦ ?_
  have he (θ : Seed × (J → B)) : project e (reassemble e r θ.2) = r := by
    funext j; simp [project, reassemble]
  let τ := swapAt e u r π
  change avg (fun θ : Seed × (J → B) ↦ W (project e (reassemble e r θ.2)) (τ θ)) ^ (2⁻¹ : ℝ) ≤ _
  simp only [he]
  exact compare_histories π τ (g r) (hist r π) ha (support r π)

end leanSphincs.QuantumGame.Qrpm
