module

public import Proof.Spec.CountSearch
public import Proof.Spec.CountMerkle

@[expose] public section

/-! One layer of the signer of `Scheme/Spec.lean` with fixed hash functions: its permutation calls and
the length of the root it returns. -/

namespace leanSphincs.Spec

/-- The rebuilt tree of a lower layer: the calls of its 32 leaves, of its 31 nodes, and its root. -/
theorem layer_tree (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (hP : P.length = N)
    (hS : S.length = 32) (layer tree : ℕ) :
    ((List.range (2 ^ 5)).mapM fun j ↦ Gen.wotsPk (counted H) P S layer tree j).2 =
        32 * (6 + V * (W - 1) + 7) ∧
      (Gen.merkle (Gen.treeNode (counted H) P layer tree) 5
        ((List.range (2 ^ 5)).mapM fun j ↦ Gen.wotsPk (counted H) P S layer tree j).1).2 = 31 ∧
      (((Gen.merkle (Gen.treeNode (counted H) P layer tree) 5
        ((List.range (2 ^ 5)).mapM fun j ↦ Gen.wotsPk (counted H) P S layer tree j).1).1.getD 5
          []).getD 0 []).length = N := by
  have hnode := treeNode_calls H hH P layer tree hP
  have hlen : ((List.range (2 ^ 5)).mapM fun j ↦
      Gen.wotsPk (counted H) P S layer tree j).1.length = 2 ^ 5 := by
    rw [Counted.mapM_fst, List.length_map, List.length_range]
  have hleaf : ∀ x ∈ ((List.range (2 ^ 5)).mapM fun j ↦
      Gen.wotsPk (counted H) P S layer tree j).1, x.length = N := by
    intro x hx
    rw [Counted.mapM_fst, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact (wotsPk_calls H hH P S layer tree j hP hS).1
  refine ⟨?_, ?_, ?_⟩
  · rw [Counted.mapM_snd_const _ (6 + V * (W - 1) + 7) _ fun j _ ↦
      (wotsPk_calls H hH P S layer tree j hP hS).2, List.length_range]
    norm_num
  · rw [merkle_calls _ hnode 5 _ hlen hleaf]
    norm_num
  · obtain ⟨h1, h2⟩ := (merkle_shape _ hnode 5 _ hlen hleaf).2 5 (Nat.le_refl 5)
    rw [Nat.sub_self, Nat.pow_zero] at h1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h2 _ (List.getElem_mem _)

/-- The tree height of a lower layer. -/
theorem layer_height (layer : ℕ) (h : layer < 2) : LAYERS.getD layer 0 = 5 := by
  interval_cases layer <;> rfl

/-- A layer makes the calls of its WOTS+C signature and, below the top, of its tree of 32 leaves. -/
theorem signLayer_calls_le (H : Hashes Id) (hH : H.Sized) (sk : SecretKey) (hsk : sk.WellFormed)
    (index layer : ℕ) (M : Bytes) (hM : M.length = N) :
    (Gen.signLayer (counted H) sk index layer M).2 ≤
      layerTries H sk index layer M + (6 + T) +
        (if layer < 2 then 32 * (6 + V * (W - 1) + 7) + 31 else 0) := by
  unfold Gen.signLayer layerTries
  have hw := wotsSign_calls_le H hH sk.P sk.S layer (position index layer).1
    (position index layer).2 M hsk.P hsk.S hM
  generalize counterTries H sk.P layer (position index layer).1 (position index layer).2 M
    ATTEMPTS 0 = tries at hw ⊢
  generalize position index layer = p at hw ⊢
  rcases p with ⟨tree, leaf⟩
  rw [show ((tree, leaf) : ℕ × ℕ).1 = tree from rfl,
    show ((tree, leaf) : ℕ × ℕ).2 = leaf from rfl] at hw
  simp only []
  generalize Gen.wotsSign (counted H) sk.P sk.S layer tree leaf M = w at hw ⊢
  rw [Counted.bind_snd]
  generalize w.1 = o
  generalize w.2 = n at hw ⊢
  rcases o with _ | wots
  · simp only [Counted.pure_snd]
    omega
  · by_cases hl : layer < 2
    · obtain ⟨h1, h2, -⟩ := layer_tree H hH sk.P sk.S hsk.P hsk.S layer tree
      simp only [Counted.bind_snd, Counted.pure_snd, hl, ↓reduceIte, layer_height layer hl, h1, h2]
      omega
    · simp only [Counted.pure_snd, hl, ↓reduceIte]
      omega

/-- The root a layer returns is `N` bytes. -/
theorem signLayer_some_length (H : Hashes Id) (hH : H.Sized) (sk : SecretKey) (hsk : sk.WellFormed)
    (index layer : ℕ) (M sig M' : Bytes)
    (h : (Gen.signLayer (counted H) sk index layer M).1 = some (sig, M')) : M'.length = N := by
  unfold Gen.signLayer at h
  generalize position index layer = p at h
  rcases p with ⟨tree, leaf⟩
  simp only [] at h
  generalize Gen.wotsSign (counted H) sk.P sk.S layer tree leaf M = w at h
  rw [Counted.bind_fst] at h
  generalize w.1 = o at h
  rcases o with _ | wots
  · simp only [Counted.pure_fst] at h
    exact absurd h (by simp)
  · by_cases hl : layer < 2
    · obtain ⟨-, -, h3⟩ := layer_tree H hH sk.P sk.S hsk.P hsk.S layer tree
      simp only [Counted.bind_fst, Counted.pure_fst, hl, ↓reduceIte, layer_height layer hl,
        Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact h3
    · simp only [Counted.pure_fst, hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hsk.root

end leanSphincs.Spec
