module

public import Proof.Qrpm.Multi.Histories
public import Proof.Qrpm.Decouple

@[expose] public section

/-!
# One joint permutation switch for `n` users

The scalar coupling (`Parallel.Qrpm.reprogram`) with a finite key type `K` in place of one seed:
for a key vector `k`, one `force` imposes *all* prescribed pairs `u k v ↦ v` at once on the one
shared permutation. Bad assignments are paid by their probability *averaged over the keys*, so a
key vector without injective sources (for instance two equal seeds) is charged, not excluded. The
visible part of the assignment is exposed (`avg_expose_keys`), the hidden part and the keys are the
hidden variable of the tagged comparison `compare_histories`.

`avg_not_injective_pairs` is the union over unordered pairs: a uniform vector of `n` values in `S`
has a collision with probability at most `C(n, 2) / |S|`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Model Spec Private
open QuantumGame.Qrpm (Permutation Histories UniqueFit Fits Good force avg_switch project
  reassemble avg_finset_sum flag_le_one avg_pair)
open QuantumGame.Compare (root_add avg_shift)
open scoped ENNReal

/-! ## Collisions of a uniform vector -/

/-- A uniform vector of `n` values collides with probability at most `C(n, 2) / |S|`. -/
theorem avg_not_injective_pairs {S : Type} [Fintype S] [Nonempty S] (n : ℕ) :
    avg (fun z : Fin n → S ↦ flag (¬Function.Injective z)) ≤
      (n.choose 2 : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  classical
  have point (z : Fin n → S) : flag (¬Function.Injective z) ≤
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j) := by
    by_cases hz : Function.Injective z
    · rw [flag_false (not_not.2 hz)]; exact zero_le
    rw [flag_true hz]
    obtain ⟨a, b, e, hab⟩ := Function.not_injective_iff.mp hz
    have one (i j : Fin n) (hij : i < j) (h : z i = z j) :
        1 ≤ ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j) := by
      calc (1 : ℝ≥0∞) = flag (z i = z j) := (flag_true h).symm
        _ ≤ ∑ i ∈ Finset.Iio j, flag (z i = z j) :=
            Finset.single_le_sum (f := fun i ↦ flag (z i = z j)) (fun _ _ ↦ zero_le)
              (Finset.mem_Iio.2 hij)
        _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ∑ i ∈ Finset.Iio j, flag (z i = z j))
              (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    rcases lt_or_gt_of_ne hab with h | h
    · exact one a b h e
    · exact one b a h e.symm
  calc avg (fun z : Fin n → S ↦ flag (¬Function.Injective z))
      ≤ avg (fun z : Fin n → S ↦ ∑ j : Fin n, ∑ i ∈ Finset.Iio j, flag (z i = z j)) :=
        avg_mono point
    _ = ∑ j : Fin n, ∑ i ∈ Finset.Iio j, avg (fun z : Fin n → S ↦ flag (z i = z j)) := by
        rw [avg_finset_sum]
        exact Finset.sum_congr rfl fun j _ ↦ avg_finset_sum _ _
    _ = ∑ j : Fin n, ∑ _i ∈ Finset.Iio j, (Fintype.card S : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦
          avg_pair (Finset.mem_Iio.1 hi).ne
    _ = (n.choose 2 : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, ← Finset.sum_mul]
        congr 1
        rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j ↦ j) n, Finset.sum_range_id,
          Nat.choose_two_right]

/-! ## Exposure over a finite key type -/

/-- Reindex iid outputs so that the disclosed data, the keys and the hidden remainders are
independent; the keys range over any finite type. -/
theorem avg_expose_keys {K I A B : Type} [Fintype K] [Fintype I] [DecidableEq I] [Fintype A]
    [Fintype B] (e : KeccakState ≃ A × B) (f : K → (I → KeccakState) → Permutation → ℝ≥0∞) :
    (avg fun s ↦ avg fun v ↦ avg (f s v)) =
    avg fun a : I → A ↦ avg fun π ↦ avg fun θ : K × (I → B) ↦
      f θ.1 (fun i ↦ e.symm (a i, θ.2 i)) π := by
  rw [avg_comm, QuantumGame.Qrpm.avg_coordinates e]
  refine avg_congr fun a ↦ ?_
  conv_rhs => rw [avg_comm]
  simp only [avg_prod (T := K)]
  rw [avg_comm]

/-! ## The joint coupling -/

variable {K J A B : Type} [Fintype K] [Nonempty K] [Fintype J] [DecidableEq J] [Fintype A]
  [Fintype B] [Nonempty A] [Nonempty B] {n P : ℕ}

/-- The forced permutation for the keys `θ.1` and the hidden remainders `θ.2`. -/
noncomputable def swapAt (e : KeccakState ≃ A × B) (u : K → (J → KeccakState) → J → KeccakState)
    (r : J → A) (π : Permutation) (θ : K × (J → B)) : Permutation :=
  force (u θ.1 (reassemble e r θ.2)) (reassemble e r θ.2) π

/-- **Joint switch.** The tagged game at the original permutation with key vector `k` against
the tagged game at an independent permutation with the exposed material `r`. -/
theorem reprogram (e : KeccakState ≃ A × B) (u : K → (J → KeccakState) → J → KeccakState)
    (f : K → Permutation → Honest n) (g : (J → A) → Permutation → Honest n)
    {a : Adversary n P Parallel.Rpm} {q t s : ℕ} (ha : Bounded a q t s) {β δ : ℝ≥0∞}
    (unique : ∀ k, UniqueFit (u k))
    (agree : ∀ k v π, QuantumGame.Qrpm.Fits (u k v) v π → f k π = g (project e v) π)
    (collision : avg (fun k ↦ avg fun v ↦ flag (¬Good (u k v) v)) ≤ β)
    (support : ∀ r π t,
      avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (swapAt e u r π θ) t)) ≤ δ)
    (hist : ∀ r π i, Histories π fun σ ↦ g r σ i) :
    (avg fun k ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (f k π) a) ^ (2⁻¹ : ℝ) ≤
    (avg fun r ↦ avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (g r π) a) ^ (2⁻¹ : ℝ) +
      cost n P q t δ + β ^ (2⁻¹ : ℝ) := by
  let W (r : J → A) (π : Permutation) := winOf (Parallel.oracle P (rpmAction π)) (g r π) a
  have hsw (k : K) : (avg fun π ↦ winOf (Parallel.oracle P (rpmAction π)) (f k π) a) ≤
      (avg fun v ↦ avg fun π ↦ W (project e v) (force (u k v) v π)) +
        avg fun v ↦ flag (¬Good (u k v) v) := by
    refine avg_switch (u k) (unique k) _ (fun v ↦ W (project e v))
      (fun π ↦ winOf_le_one ..) (fun v π ↦ winOf_le_one ..) ?_
    intro v π _ hv
    rw [agree k v π hv]
  have h := (avg_mono hsw).trans_eq (avg_add _ _) |>.trans (add_le_add le_rfl collision)
  rw [avg_expose_keys e] at h
  refine (root_add h).trans (add_le_add ?_ le_rfl)
  refine avg_shift _ _ _ fun r ↦ avg_shift _ _ _ fun π ↦ ?_
  have he (θ : K × (J → B)) : project e (reassemble e r θ.2) = r := by
    funext j; simp [project, reassemble]
  let τ := swapAt e u r π
  change avg (fun θ : K × (J → B) ↦ W (project e (reassemble e r θ.2)) (τ θ)) ^ (2⁻¹ : ℝ) ≤ _
  simp only [he]
  exact compare_histories π τ (g r) (hist r π) ha (support r π)

end leanSphincs.QuantumGame.Multi.Qrpm
