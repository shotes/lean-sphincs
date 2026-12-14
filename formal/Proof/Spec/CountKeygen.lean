module

public import Proof.Spec.CountMerkle

@[expose] public section

/-! Key generation of `Scheme/Spec.lean` with fixed hash functions: its secret key is well formed and
it makes `keygenCalls b` permutation calls. -/

namespace leanSphincs.Spec

/-- The value of a counted SHAKE256. -/
theorem keygen_shake_fst (H : Hashes Id) (x : Bytes) (L : ℕ) :
    ((counted H).shake256 x L).1 = H.shake256 x L := rfl

/-- The calls of a counted SHAKE256. -/
theorem keygen_shake_snd (H : Hashes Id) (x : Bytes) (L : ℕ) :
    ((counted H).shake256 x L).2 = x.length / 136 + 1 + (L - 1) / 136 := rfl

/-- The spine over surrogates of `N` bytes: a root of `N` bytes, one call per surrogate. -/
theorem keygen_spine (H : Hashes Id) (hH : H.Sized) (P : Bytes) (hP : P.length = N) (b : ℕ)
    (sur : List Bytes) (hsur : ∀ x ∈ sur, x.length = N) (r : Bytes) (hr : r.length = N) :
    (sur.zipIdx.foldlM (fun root (x : Bytes × ℕ) ↦
      Gen.treeNode (counted H) P 2 0 (b + x.2 + 1) 0 (root ++ x.1)) r).1.length = N ∧
    (sur.zipIdx.foldlM (fun root (x : Bytes × ℕ) ↦
      Gen.treeNode (counted H) P 2 0 (b + x.2 + 1) 0 (root ++ x.1)) r).2 = sur.length := by
  have := Counted.foldlM_snd' (fun root (x : Bytes × ℕ) ↦
      Gen.treeNode (counted H) P 2 0 (b + x.2 + 1) 0 (root ++ x.1)) 1 (fun r ↦ r.length = N)
    sur.zipIdx r (fun p hp r hr ↦ treeNode_calls H hH P 2 0 hP _ _ _ (by
      rw [List.length_append, hr, hsur _ (List.fst_mem_of_mem_zipIdx hp)]; omega)) hr
  rwa [List.length_zipIdx, Nat.mul_one] at this

/-- The kept tree of key generation: a top node of `N` bytes, and the calls of the leaves and of
the tree. -/
theorem keygen_tree (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (hP : P.length = N)
    (hS : S.length = 32) (b : ℕ) :
    (((Gen.merkle (Gen.treeNode (counted H) P 2 0) b
        ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).1).1.getD b []).getD
          0 []).length = N ∧
      ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).2 =
        2 ^ b * (6 + V * (W - 1) + 7) ∧
      (Gen.merkle (Gen.treeNode (counted H) P 2 0) b
        ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).1).2 = 2 ^ b - 1 := by
  have hl1 : ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).1.length =
      2 ^ b := by
    rw [Counted.mapM_fst, List.length_map, List.length_range]
  have hl2 : ∀ x ∈ ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).1,
      x.length = N := by
    intro x hx
    rw [Counted.mapM_fst, List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact (wotsPk_calls H hH P S 2 0 j hP hS).1
  have hl3 : ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j).2 =
      2 ^ b * (6 + V * (W - 1) + 7) := by
    rw [Counted.mapM_snd_const _ _ _ (fun j _ ↦ (wotsPk_calls H hH P S 2 0 j hP hS).2),
      List.length_range]
  generalize ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk (counted H) P S 2 0 j) = L at *
  have hnode := treeNode_calls H hH P 2 0 hP
  obtain ⟨hlen, hmem⟩ := (merkle_shape _ hnode b L.1 hl1 hl2).2 b (Nat.le_refl b)
  rw [Nat.sub_self, Nat.pow_zero] at hlen
  refine ⟨?_, hl3, merkle_calls _ hnode b L.1 hl1 hl2⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hmem _ (List.getElem_mem _)

/-- The secret key is well formed, and the calls are counted. -/
theorem keygen_main (H : Hashes Id) (hH : H.Sized) (S : Bytes) (hS : S.length = 32) (b : ℕ) :
    (Gen.keygen (counted H) S b).1.2.WellFormed ∧
      (b ≤ 20 → (Gen.keygen (counted H) S b).2 = keygenCalls b) := by
  unfold Gen.keygen
  have hshake : (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S).length / 136 + 1 +
      (N + 32 - 1) / 136 = 1 := by
    simp only [List.length_append, TAG_length, List.length_replicate, be_length, adrs_length, hS, N]
  have hol := hH.shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  by_cases h : b < 20
  · simp only [h, ↓reduceIte, Counted.bind_fst, Counted.bind_snd, Counted.pure_fst, Counted.pure_snd,
      keygen_shake_fst, keygen_shake_snd, hshake]
    generalize H.shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32) = o
      at hol ⊢
    have hP : (o.take N).length = N := by rw [List.length_take, hol]; omega
    obtain ⟨hr, hl, hm⟩ := keygen_tree H hH (o.take N) S hP hS b
    obtain ⟨hs1, hs2⟩ := keygen_spine H hH (o.take N) hP b _
      (secrets_mem_length H hH (o.take N) S (20 - b) (adrs 2 0 SURROGATE)) _ hr
    refine ⟨⟨hS, hP, by simp only [List.length_drop, hol]; omega, hs1⟩, fun _ ↦ ?_⟩
    rw [hl, hm, hs2, secrets_length H hH, secrets_calls H _ _ _ _ hP hS (adrs_length ..)]
    simp only [keygenCalls, h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte, Counted.bind_fst, Counted.bind_snd, Counted.pure_fst, Counted.pure_snd,
      keygen_shake_fst, keygen_shake_snd, hshake]
    generalize H.shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32) = o
      at hol ⊢
    have hP : (o.take N).length = N := by rw [List.length_take, hol]; omega
    obtain ⟨hr, hl, hm⟩ := keygen_tree H hH (o.take N) S hP hS b
    obtain ⟨hs1, hs2⟩ := keygen_spine H hH (o.take N) hP b [] (by simp) _ hr
    refine ⟨⟨hS, hP, by simp only [List.length_drop, hol]; omega, hs1⟩, fun _ ↦ ?_⟩
    rw [hl, hm, hs2]
    simp only [keygenCalls, h, ↓reduceIte, List.length_nil]
    omega

/-- The secret key of a 32-byte seed is well formed. -/
theorem keygen_wellFormed (H : Hashes Id) (hH : H.Sized) (S : Bytes) (hS : S.length = 32) (b : ℕ) :
    (Id.run (Gen.keygen H S b)).2.WellFormed := by
  rw [← keygen_counted_fst]
  exact (keygen_main H hH S hS b).1

/-- Key generation from a 32-byte seed makes `keygenCalls b` permutation calls. -/
theorem keygen_calls (H : Hashes Id) (hH : H.Sized) (S : Bytes) (hS : S.length = 32) (b : ℕ)
    (hb : b ≤ 20) : (Gen.keygen (counted H) S b).run.2 = keygenCalls b :=
  (keygen_main H hH S hS b).2 hb

end leanSphincs.Spec
