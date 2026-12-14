module

public import Proof.Spec.CountMerkle

@[expose] public section

/-! FORS signing of `Scheme/Spec.lean` with fixed hash functions: its permutation calls and the
length of its key. -/

namespace leanSphincs.Spec

/-- One FORS tree: the calls of its secrets, leaves and nodes, and a root of `N` bytes. -/
theorem fors_step (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (tree leaf : ℕ) (hP : P.length = N)
    (hS : S.length = 32) (roots sig : Bytes) (s c : ℕ) (r : Counted (Bytes × Bytes))
    (hr : r = do
      let node := Gen.forsNode (counted H) P tree leaf c
      let sk ← Gen.secrets (counted H) P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
      let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
      let levels ← Gen.merkle node A leaves
      let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
      pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten)) :
    r.1.1.length = roots.length + N ∧ r.2 = 151 + 2 ^ A + (2 ^ A - 1) := by
  subst hr
  have hnode := fun z i x (hx : x.length = 2 * N) ↦
    forsNode_calls H hH P tree leaf c hP z i x (Nat.le_of_eq hx)
  simp only [Counted.bind_fst, Counted.bind_snd, Counted.pure_fst, Counted.pure_snd, Nat.add_zero]
  have hsl := secrets_length H hH P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
  have hsm := secrets_mem_length H hH P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
  have hsc := secrets_calls H P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A)) hP hS
    (adrs_length ..)
  generalize Gen.secrets (counted H) P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A)) = sk
    at hsl hsm hsc ⊢
  have hone : ∀ p ∈ sk.1.zipIdx,
      ((fun (x, j) ↦ Gen.forsNode (counted H) P tree leaf c 0 j x : Bytes × ℕ → Counted Bytes)
        p).1.length = N ∧
      ((fun (x, j) ↦ Gen.forsNode (counted H) P tree leaf c 0 j x : Bytes × ℕ → Counted Bytes)
        p).2 = 1 := by
    rintro ⟨x, j⟩ hp
    exact forsNode_calls H hH P tree leaf c hP 0 j x (by
      rw [hsm x (List.fst_mem_of_mem_zipIdx hp)]
      decide)
  have hlc := Counted.mapM_snd_const _ 1 sk.1.zipIdx fun p hp ↦ (hone p hp).2
  rw [List.length_zipIdx, hsl, Nat.mul_one] at hlc
  have hll : (sk.1.zipIdx.mapM
      fun (x, j) ↦ Gen.forsNode (counted H) P tree leaf c 0 j x).1.length = 2 ^ A := by
    rw [Counted.mapM_fst, List.length_map, List.length_zipIdx, hsl]
  have hlm : ∀ x ∈ (sk.1.zipIdx.mapM
      fun (x, j) ↦ Gen.forsNode (counted H) P tree leaf c 0 j x).1, x.length = N := by
    intro x hx
    rw [Counted.mapM_fst, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hone p hp).1
  generalize (sk.1.zipIdx.mapM fun (x, j) ↦ Gen.forsNode (counted H) P tree leaf c 0 j x) = leaves
    at hlc hll hlm ⊢
  obtain ⟨-, hshape⟩ := merkle_shape _ hnode A leaves.1 hll hlm
  have hmc := merkle_calls _ hnode A leaves.1 hll hlm
  obtain ⟨h1, h2⟩ := hshape A (Nat.le_refl A)
  generalize Gen.merkle (Gen.forsNode (counted H) P tree leaf c) A leaves.1 = levels
    at hmc h1 h2 ⊢
  rw [Nat.sub_self, Nat.pow_zero] at h1
  rw [hsc, hlc, hmc]
  refine ⟨?_, by decide⟩
  rw [List.length_append, List.getD_eq_getElem _ _ (by omega), h2 _ (List.getElem_mem _)]

/-- A fold of steps of one count that each add `N` bytes, then a last step. -/
theorem fors_fold {α β γ : Type} (l : List α) (c d : ℕ) (b : Bytes × β)
    (f : Bytes × β → α → Counted (Bytes × β))
    (hf : ∀ b a, (f b a).1.1.length = b.1.length + N ∧ (f b a).2 = c)
    (g : Bytes × β → Counted γ)
    (hg : ∀ b' : Bytes × β, b'.1.length = b.1.length + l.length * N → (g b').2 = d) :
    (l.foldlM f b >>= g).2 = l.length * c + d := by
  obtain ⟨h1, h2⟩ := Counted.foldlM_snd f c (fun i b' ↦ b'.1.length = b.1.length + i * N) l 0 b
    (fun i hi b' hb' ↦ by
      refine ⟨?_, (hf _ _).2⟩
      rw [(hf _ _).1, hb', Nat.succ_mul, Nat.add_assoc])
    (by simp)
  rw [Counted.bind_snd, h2, hg _ (by simpa using h1)]

/-- FORS signing makes, per tree, the calls of its secrets, leaves and nodes, then 3 for the key. -/
theorem forsSign_calls (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (tree leaf : ℕ)
    (indices : List ℕ) (hP : P.length = N) (hS : S.length = 32) (hK : indices.length = K) :
    (Gen.forsSign (counted H) P S tree leaf indices).2 = K * (151 + 2 ^ A + (2 ^ A - 1)) + 3 := by
  unfold Gen.forsSign
  have hl : indices.zipIdx.length = K := by rw [List.length_zipIdx, hK]
  rw [← hl]
  refine fors_fold _ _ _ _ _ ?_ _ ?_
  · rintro ⟨roots, sig⟩ ⟨s, c⟩
    exact fors_step H hH P S tree leaf hP hS roots sig s c _ rfl
  · rintro ⟨roots, sig⟩ hr
    simp only [List.length_nil, Nat.zero_add] at hr
    simp only [Counted.bind_snd, Counted.pure_snd, th_snd, List.length_append, hP, adrs_length, hr,
      hl]
    decide

/-- The FORS key is `N` bytes. -/
theorem forsSign_length (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (tree leaf : ℕ)
    (indices : List ℕ) : (Gen.forsSign (counted H) P S tree leaf indices).1.1.length = N := by
  unfold Gen.forsSign
  rw [Counted.bind_fst]
  generalize (List.foldlM _ _ _ : Counted (Bytes × Bytes)).1 = r
  rcases r with ⟨roots, sig⟩
  exact th_length H hH _ _ _

end leanSphincs.Spec
