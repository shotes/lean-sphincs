module

public import Proof.Spec.CountBlocks

@[expose] public section

/-! The verifier of `Scheme/Spec.lean` with fixed hash functions makes at most `verifyCalls`
permutation calls. -/

namespace leanSphincs.Spec

/-- The count of a bind, bounded through a property of the first value. -/
theorem verify_bind_le {α β : Type} (x : Counted α) (f : α → Counted β) (Q : α → Prop) (a b : ℕ)
    (hx : x.2 ≤ a) (hQ : Q x.1) (hf : ∀ v, Q v → (f v).2 ≤ b) : (x >>= f).2 ≤ a + b := by
  rw [Counted.bind_snd]
  exact Nat.add_le_add hx (hf _ hQ)

/-- The length of the concatenated values of a `mapM` of values of `N` bytes. -/
theorem verify_mapM_flatten {α : Type} (f : α → Counted Bytes) (l : List α)
    (h : ∀ a ∈ l, (f a).1.length = N) : (l.mapM f).1.flatten.length = l.length * N := by
  rw [flatten_length_const N _ (fun x hx ↦ by
    rw [Counted.mapM_fst, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact h p hp), Counted.mapM_fst, List.length_map]

/-- The steps left to the chain ends, for digits below 16. -/
theorem verify_sum_sub (x : List ℕ) (h : ∀ a ∈ x, a ≤ 15) :
    ((List.range x.length).map fun i ↦ 15 - x.getD i 0).sum + x.sum = x.length * 15 := by
  have key : ∀ x : List ℕ, (∀ a ∈ x, a ≤ 15) → (x.map (15 - ·)).sum + x.sum = x.length * 15 := by
    intro x
    induction x with
    | nil => simp
    | cons a x ih =>
      intro h
      have ha := h a List.mem_cons_self
      have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have e : ((List.range x.length).map fun i ↦ 15 - x.getD i 0) = x.map (15 - ·) := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    have h3 : i < x.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, h3]
  rw [e]
  exact key x h

variable (H : Hashes Id)

/-- The FORS key from a signature: a leaf and a path per tree, and the compression of the roots. -/
theorem verify_forsPkFromSig (hH : H.Sized) (P : Bytes) (tree leaf : ℕ) (indices : List ℕ)
    (sig : Bytes) (hP : P.length = N) (hi : indices.length = K)
    (hs : sig.length = K * (A + 1) * N) :
    (Gen.forsPkFromSig (counted H) P tree leaf indices sig).1.length = N ∧
      (Gen.forsPkFromSig (counted H) P tree leaf indices sig).2 = K * (A + 1) + 3 := by
  unfold Gen.forsPkFromSig
  simp only [Counted.bind_fst, Counted.bind_snd]
  refine ⟨th_length H hH _ _ _, ?_⟩
  have hs' : sig.length = K * ((A + 1) * N) := by rw [hs, Nat.mul_assoc]
  have hl : (indices.zip (chunks sig ((A + 1) * N))).zipIdx.length = K := by
    rw [List.length_zipIdx, List.length_zip, hi, chunks_length K _ (by decide) sig hs', Nat.min_self]
  have key : ∀ f : (ℕ × Bytes) × ℕ → Counted Bytes,
      (∀ p ∈ (indices.zip (chunks sig ((A + 1) * N))).zipIdx,
        (f p).1.length = N ∧ (f p).2 = A + 1) →
      ((indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM f).2 +
        (Gen.th (counted H) P (adrs 0 tree FORS_ROOTS leaf)
          ((indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM f).1.flatten).2 =
        K * (A + 1) + 3 := fun f hf ↦ by
    rw [Counted.mapM_snd_const f (A + 1) _ (fun p hp ↦ (hf p hp).2), th_snd, List.length_append,
      List.length_append, hP, adrs_length, verify_mapM_flatten f _ (fun p hp ↦ (hf p hp).1), hl]
    decide
  refine key _ ?_
  rintro ⟨⟨s, opening⟩, c⟩ hp
  have ho : opening.length = (A + 1) * N :=
    chunks_mem_length K _ (by decide) sig hs' _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)).2
  have hdrop : (opening.drop N).length = A * N := by
    rw [List.length_drop, ho, Nat.add_one_mul, Nat.add_sub_cancel]
  have hleaf := forsNode_calls H hH P tree leaf c hP 0 s (opening.take N)
    ((List.length_take_le N opening).trans (by decide))
  have hclimb := climb_calls (Gen.forsNode (counted H) P tree leaf c)
    (fun z i x hx ↦ forsNode_calls H hH P tree leaf c hP z i x (le_of_eq hx)) _ s
    (chunks (opening.drop N) N) hleaf.1 (chunks_mem_length A N (by decide) _ hdrop)
  rw [chunks_length A N (by decide) _ hdrop] at hclimb
  simp only [Counted.bind_fst, Counted.bind_snd]
  exact ⟨hclimb.1, by rw [hleaf.2, hclimb.2, Nat.add_comm]⟩

/-- A WOTS+C key from a signature: the digits, the chains to their ends and the compression. -/
theorem verify_wotsPkFromSig (hH : H.Sized) (P : Bytes) (l t leaf : ℕ) (M sig : Bytes)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N) :
    (∀ pk, (Gen.wotsPkFromSig (counted H) P l t leaf M sig).1 = some pk → pk.length = N) ∧
      (Gen.wotsPkFromSig (counted H) P l t leaf M sig).2 ≤ 1 + (V * (W - 1) - T) + 7 := by
  unfold Gen.wotsPkFromSig
  simp only [Counted.bind_fst, Counted.bind_snd]
  rw [digits_calls H P l t leaf M (sig.take 4) hP hM (by rw [List.length_take, hs]; decide)]
  have hx : ∀ a ∈ (Gen.digits (counted H) P l t leaf M (sig.take 4)).1, a ≤ 15 := by
    intro a ha
    unfold Gen.digits at ha
    simp only [Counted.bind_fst, Counted.pure_fst, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hxl : (Gen.digits (counted H) P l t leaf M (sig.take 4)).1.length = V := by
    have := sameValue_digits H P l t leaf M (sig.take 4)
    unfold SameValue at this
    rw [this]
    exact digits_length H _ _ _ _ _ _
  generalize (Gen.digits (counted H) P l t leaf M (sig.take 4)).1 = x at hx hxl ⊢
  by_cases hsum : x.sum ≠ T
  · rw [ite_eq_left hsum]
    exact ⟨fun pk h ↦ (by cases h), by rw [Counted.pure_snd]; omega⟩
  rw [ite_eq_right hsum]
  have hsum' : x.sum = T := not_not.mp hsum
  simp only [Counted.bind_fst, Counted.bind_snd, Counted.map_fst, Counted.map_snd]
  have hsd : (sig.drop 4).length = V * N := by rw [List.length_drop, hs, Nat.add_sub_cancel_left]
  have hcl := chunks_length V N (by decide) _ hsd
  have key : ∀ f : Bytes × ℕ → Counted Bytes,
      (∀ v ∈ chunks (sig.drop 4) N, ∀ i,
        (f (v, i)).1.length = N ∧ (f (v, i)).2 = 15 - x.getD i 0) →
      (∀ pk, some (Gen.th (counted H) P (adrs l t WOTS_PK leaf)
          ((chunks (sig.drop 4) N).zipIdx.mapM f).1.flatten).1 = some pk → pk.length = N) ∧
        1 + (((chunks (sig.drop 4) N).zipIdx.mapM f).2 +
          (Gen.th (counted H) P (adrs l t WOTS_PK leaf)
            ((chunks (sig.drop 4) N).zipIdx.mapM f).1.flatten).2) ≤
          1 + (V * (W - 1) - T) + 7 := fun f hf ↦ by
    refine ⟨fun pk h ↦ (by cases h; exact th_length H hH _ _ _), ?_⟩
    have hsub := verify_sum_sub x hx
    rw [Counted.mapM_zipIdx_snd f (fun i ↦ 15 - x.getD i 0) _ (fun a ha i ↦ (hf a ha i).2), th_snd,
      List.length_append, List.length_append, hP, adrs_length,
      verify_mapM_flatten f _ (fun p hp ↦ (hf p.1 (List.fst_mem_of_mem_zipIdx hp) p.2).1),
      List.length_zipIdx, hcl, ← hxl]
    rw [hxl, hsum'] at hsub
    have e1 : V * (W - 1) - T = 225 := by decide
    have e2 : (N + 22 + V * N) / 136 + 1 = 7 := by decide
    have e3 : V * 15 = 600 := by decide
    have e4 : T = 375 := by decide
    rw [hxl, e1, e2]
    omega
  refine key _ ?_
  intro v hv i
  have := chain_calls H hH P l t leaf i v (x.getD i 0) (W - 1) hP
    (chunks_mem_length V N (by decide) _ hsd v hv)
  exact this

/-- A layer of the verifier: the WOTS+C key and one call per node of the path. -/
theorem verify_verifyLayer (hH : H.Sized) (P : Bytes) (index layer : ℕ) (M sig : Bytes) (n : ℕ)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N + n * N) :
    (∀ r, (Gen.verifyLayer (counted H) P index layer M sig).1 = some r → r.length = N) ∧
      (Gen.verifyLayer (counted H) P index layer M sig).2 ≤ 1 + (V * (W - 1) - T) + 7 + n := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  simp only [Counted.bind_fst, Counted.bind_snd]
  obtain ⟨hw1, hw2⟩ := verify_wotsPkFromSig H hH P layer tree leaf M (sig.take (4 + V * N)) hP hM
    (by rw [List.length_take, hs]; omega)
  have hdrop : (sig.drop (4 + V * N)).length = n * N := by
    rw [List.length_drop, hs, Nat.add_sub_cancel_left]
  generalize Gen.wotsPkFromSig (counted H) P layer tree leaf M (sig.take (4 + V * N)) = w
    at hw1 hw2 ⊢
  obtain ⟨_ | pk, c⟩ := w
  · exact ⟨fun r h ↦ (by cases h), by simp only [Counted.pure_snd]; omega⟩
  · have hc := climb_calls (Gen.treeNode (counted H) P layer tree)
      (fun z i x hx ↦ treeNode_calls H hH P layer tree hP z i x hx) pk leaf
      (chunks (sig.drop (4 + V * N)) N) (hw1 pk rfl) (chunks_mem_length n N (by decide) _ hdrop)
    rw [chunks_length n N (by decide) _ hdrop] at hc
    simp only [Counted.map_fst, Counted.map_snd]
    exact ⟨fun r h ↦ (by cases h; exact hc.1), by rw [hc.2]; omega⟩

/-- A verification makes at most `verifyCalls` permutation calls. -/
theorem verify_calls_le (H : Hashes Id) (hH : H.Sized) (pk m sig : Bytes) :
    (Gen.verify (counted H) pk m sig).run.2 ≤ verifyCalls := by
  unfold Gen.verify Counted.run
  by_cases hlen : pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG
  · rw [ite_eq_left hlen]
    exact Nat.zero_le _
  rw [ite_eq_right hlen]
  simp only [not_or, not_not] at hlen
  obtain ⟨hpk, hm, hsig⟩ := hlen
  have hP : (pk.take N).length = N := by rw [List.length_take, hpk]; omega
  have hroot : (pk.drop N).length = N := by rw [List.length_drop, hpk]; omega
  have hR : (sig.take N).length = N := by rw [List.length_take, hsig]; decide
  have hn : verifyCalls = 1 + ((K * (A + 1) + 3) + ((1 + (V * (W - 1) - T) + 7 + 5) +
      ((1 + (V * (W - 1) - T) + 7 + 5) + ((1 + (V * (W - 1) - T) + 7 + 20) + 0)))) := by decide
  rw [hn]
  refine verify_bind_le _ _ (fun d ↦ d.2.length = K) _ _
    (le_of_eq (digest_calls H _ _ _ _ hR hP hroot hm)) ?_ ?_
  · have := sameValue_digest H (sig.take N) (pk.take N) (pk.drop N) m
    unfold SameValue at this
    rw [this]
    exact digest_indices_length H _ _ _ _
  rintro ⟨index, indices⟩ hi
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  obtain ⟨hf1, hf2⟩ := verify_forsPkFromSig H hH (pk.take N) tree leaf indices
    ((sig.drop N).take (K * (A + 1) * N)) hP hi
    (by rw [List.length_take, List.length_drop, hsig]; decide)
  refine verify_bind_le _ _ (fun M ↦ M.length = N) _ _ (le_of_eq hf2) hf1 ?_
  intro M0 hM0
  obtain ⟨ha1, ha2⟩ := verify_verifyLayer H hH (pk.take N) index 0 M0
    ((sig.drop (N + K * (A + 1) * N)).take (4 + V * N + 5 * N)) 5 hP hM0
    (by rw [List.length_take, List.length_drop, hsig]; decide)
  refine verify_bind_le _ _ (fun r ↦ ∀ M, r = some M → M.length = N) _ _ ha2 ha1 ?_
  rintro (_ | M1) hM1
  · exact Nat.zero_le _
  obtain ⟨hb1, hb2⟩ := verify_verifyLayer H hH (pk.take N) index 1 M1
    (((sig.drop (N + K * (A + 1) * N)).drop (4 + V * N + 5 * N)).take (4 + V * N + 5 * N)) 5 hP
    (hM1 M1 rfl) (by rw [List.length_take, List.length_drop, List.length_drop, hsig]; decide)
  refine verify_bind_le _ _ (fun r ↦ ∀ M, r = some M → M.length = N) _ _ hb2 hb1 ?_
  rintro (_ | M2) hM2
  · exact Nat.zero_le _
  obtain ⟨hc1, hc2⟩ := verify_verifyLayer H hH (pk.take N) index 2 M2
    (((sig.drop (N + K * (A + 1) * N)).drop (4 + V * N + 5 * N)).drop (4 + V * N + 5 * N)) 20 hP
    (hM2 M2 rfl) (by rw [List.length_drop, List.length_drop, List.length_drop, hsig]; decide)
  refine verify_bind_le _ _ (fun _ ↦ True) _ _ hc2 trivial ?_
  rintro (_ | M3) -
  · exact Nat.zero_le _
  · exact Nat.zero_le _

end leanSphincs.Spec
