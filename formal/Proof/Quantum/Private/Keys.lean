module

public import Proof.Quantum.Private.SignBlocks

@[expose] public section

/-! Key generation at the honest hashes of `Matches` and at the middle hashes. -/

namespace leanSphincs.QuantumGame.Private

open Spec

/-- The levels of a tree: `height + 1` levels, level `z` of `⌊|leaves| / 2^z⌋` nodes, whatever the
node function. -/
theorem merkle_levels (node : ℕ → ℕ → Bytes → Id Bytes) : ∀ (height : ℕ) (leaves : List Bytes),
    (Gen.merkle node height leaves).run.length = height + 1 ∧
      ∀ z ≤ height, ((Gen.merkle node height leaves).run.getD z []).length = leaves.length / 2 ^ z
  | 0, leaves => ⟨rfl, fun z hz ↦ by
      obtain rfl : z = 0 := by omega
      show leaves.length = leaves.length / 1
      rw [Nat.div_one]⟩
  | height + 1, leaves => by
    obtain ⟨h1, h2⟩ := merkle_levels node height leaves
    rw [Gen.merkle]
    generalize Gen.merkle node height leaves = levels at h1 h2
    simp only [Id.run_bind, Id.run_pure, List.idRun_mapM]
    refine ⟨by rw [List.length_append, h1]; rfl, fun z hz ↦ ?_⟩
    rcases Nat.lt_or_ge z (height + 1) with hz' | hz'
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact h2 z (by omega)
    · obtain rfl : z = height + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self, List.getD_cons_zero,
        List.length_map, List.length_range, ← getD_eq_getLastD _ _ _ h1, h2 height le_rfl,
        Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- The top of the kept tree climbed through the surrogate siblings, as in `Gen.keygen`. -/
def surrogateRoot (node : ℕ → ℕ → Bytes → Id Bytes) (b : ℕ) (sur : List Bytes) (r : Bytes) :
    Id Bytes :=
  sur.zipIdx.foldlM (fun root (surrogate, j) ↦ node (b + j + 1) 0 (root ++ surrogate)) r

/-- The surrogate climb under two node functions that agree on two hash values. -/
theorem surrogateRoot_eq {node node' : ℕ → ℕ → Bytes → Id Bytes}
    (hn : ∀ z i x, x.length ≤ 2 * N → Same (fun r ↦ r.length = N) (node z i x) (node' z i x))
    (b : ℕ) {sur : List Bytes} (hs : ∀ x ∈ sur, x.length = N) {r : Bytes} (hr : r.length = N) :
    Same (fun r ↦ r.length = N) (surrogateRoot node b sur r) (surrogateRoot node' b sur r) :=
  Same.foldlM (fun r : Bytes ↦ r.length = N) _ _ (fun ⟨x, _⟩ hx r' hr' ↦ hn _ _ _ (by
    rw [List.length_append, hr', hs x (List.fst_mem_of_mem_zipIdx hx)]
    omega)) hr

/-- Key generation at fixed hashes, unfolded after its first SHAKE256 call. -/
theorem keygen_run (K : Hashes Id) (S : Bytes) (b : ℕ) {o : Bytes}
    (ho : Id.run (K.shake256 (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32))
      = o) :
    Id.run (Gen.keygen K S b) =
      let P := o.take N
      let node := Gen.treeNode K P 2 0
      let kept := Id.run (Gen.merkle node b
        (Id.run ((List.range (2 ^ b)).mapM fun j ↦ Gen.wotsPk K P S 2 0 j)))
      let sur := Id.run (if b < 20 then Gen.secrets K P S (20 - b) (adrs 2 0 SURROGATE)
        else pure [])
      let root := Id.run (surrogateRoot node b sur ((kept.getD b []).getD 0 []))
      (P ++ root, ⟨S, P, o.drop N, root, b, kept, sur⟩) := by
  subst ho
  unfold Gen.keygen
  by_cases hb : b < 20 <;> simp only [hb, ↓reduceIte] <;> rfl

/-- Key generation at the honest hashes with seed `s` and at the middle hashes with seed `zeros`:
the same public key and the same secret key, but for the seed and the PRF key. Only the
key-generation call and the conditions of `Matched` are used. -/
theorem Matched.keygen {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash} {P : Word}
    {k k' : Seed} {T : Table} (mm : Matched s H G P k' T)
    (keys : (H.shake256 (keyInput p s) (N + 32)).run = P.toList ++ k.toList) :
    ∃ root kept surrogates,
      (Gen.keygen H s.toList p.b).run =
        (P.toList ++ root, ⟨s.toList, P.toList, k.toList, root, p.b, kept, surrogates⟩) ∧
      (Gen.keygen (hashes G P k' T) zeros.toList p.b).run =
        (P.toList ++ root, ⟨zeros.toList, P.toList, k'.toList, root, p.b, kept, surrogates⟩) ∧
      root.length = N := by
  have hP : P.toList.length = N := Vector.length_toList
  rw [keygen_run H s.toList p.b keys,
    keygen_run (hashes G P k' T) zeros.toList p.b (expansion_keys P k' T p zeros)]
  have hw : ∀ l t leaf, Gen.wotsPk H P.toList s.toList l t leaf =
      Gen.wotsPk (hashes G P k' T) P.toList zeros.toList l t leaf :=
    fun l t leaf ↦ (mm.wotsPk_eq l t leaf).1
  simp only [List.take_left' hP, List.drop_left' hP, hw]
  generalize hL : Id.run ((List.range (2 ^ p.b)).mapM
    (Gen.wotsPk (hashes G P k' T) P.toList zeros.toList 2 0)) = leaves
  have hlen : ∀ x ∈ leaves, x.length = N := by
    rw [← hL, List.idRun_mapM]
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact (mm.wotsPk_eq 2 0 j).2
  have hcount : leaves.length = 2 ^ p.b := by
    rw [← hL, List.idRun_mapM, List.length_map, List.length_range]
  obtain ⟨hk1, hk2⟩ := merkle_eq (mm.treeNode_eq 2 0) p.b leaves hlen
  obtain ⟨l1, l2⟩ := merkle_levels (Gen.treeNode (hashes G P k' T) P.toList 2 0) p.b leaves
  rw [hk1]
  generalize Id.run (Gen.merkle (Gen.treeNode (hashes G P k' T) P.toList 2 0) p.b leaves) = kept
    at hk2 l1 l2
  have hr0 : ((kept.getD p.b []).getD 0 []).length = N := by
    have hz := l2 p.b le_rfl
    rw [hcount, Nat.div_self (Nat.two_pow_pos _)] at hz
    have hm : kept.getD p.b [] ∈ kept := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    generalize kept.getD p.b [] = lv at hz hm
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hk2 lv hm _ (List.getElem_mem _)
  obtain ⟨sur, e1, e2, hsl⟩ : ∃ sur : List Bytes,
      Id.run (if p.b < 20 then Gen.secrets H P.toList s.toList (20 - p.b) (adrs 2 0 SURROGATE)
        else pure []) = sur ∧
      Id.run (if p.b < 20 then Gen.secrets (hashes G P k' T) P.toList zeros.toList (20 - p.b)
        (adrs 2 0 SURROGATE) else pure []) = sur ∧ ∀ x ∈ sur, x.length = N := by
    by_cases hb : p.b < 20
    · simp only [hb, ↓reduceIte]
      have e := mm.secrets_eq (a := adrs 2 0 SURROGATE) (adrs_length ..) (adrs_ne_keys (by decide))
        (count := 20 - p.b) (by simp only [N]; omega)
      rw [e.1]
      exact ⟨_, rfl, rfl, e.2⟩
    · simp only [hb, ↓reduceIte]
      exact ⟨[], rfl, rfl, by simp⟩
  rw [e1, e2]
  obtain ⟨hf1, hf2⟩ := surrogateRoot_eq (mm.treeNode_eq 2 0) p.b hsl hr0
  rw [hf1]
  exact ⟨_, _, _, rfl, rfl, hf2⟩

/-- Key generation at the honest hashes with seed `s` and at the middle hashes with seed `zeros`:
the same public key and the same secret key, but for the seed and the PRF key. -/
theorem Matches.keygen {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash} {P : Word}
    {k k' : Seed} {T : Table} (mh : Matches p s H G P k k' T) :
    ∃ root kept surrogates,
      (Gen.keygen H s.toList p.b).run =
        (P.toList ++ root, ⟨s.toList, P.toList, k.toList, root, p.b, kept, surrogates⟩) ∧
      (Gen.keygen (hashes G P k' T) zeros.toList p.b).run =
        (P.toList ++ root, ⟨zeros.toList, P.toList, k'.toList, root, p.b, kept, surrogates⟩) ∧
      root.length = N :=
  mh.matched.keygen mh.keys

end leanSphincs.QuantumGame.Private
