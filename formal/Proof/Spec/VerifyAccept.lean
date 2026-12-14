module

public import Proof.Spec.Costs

@[expose] public section

/-! An accepting verification of the scheme of `Scheme/Spec.lean` makes exactly `verifyCalls` = 920
permutation calls, under every fixed permutation: a layer is accepted only if its digits have the
sum `T`, and its chains then make `V · (W − 1) − T` steps. A rejecting verification can stop
earlier (`verify_calls_le` is the bound on every run). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Spec

open Model

/-- The count of an accepting bind, through a property of the first value. -/
theorem accept_bind {α : Type} (x : Counted α) (f : α → Counted Bool) (Q : α → Prop) (a b : ℕ)
    (hx : x.2 = a) (hQ : Q x.1) (hf : ∀ v, Q v → (f v).1 = true → (f v).2 = b) :
    (x >>= f).1 = true → (x >>= f).2 = a + b := by
  intro hacc
  rw [Counted.bind_snd, hx, hf _ hQ hacc]

/-- The count of an accepting bind whose first part may fail: a failure rejects, and a success has
the count `a`. -/
theorem accept_bind_some {α : Type} (x : Counted (Option α)) (f : Option α → Counted Bool)
    (Q : α → Prop) (a b : ℕ) (hx : ∀ v, x.1 = some v → Q v ∧ x.2 = a)
    (hnone : (f none).1 = false) (hf : ∀ v, Q v → (f (some v)).1 = true → (f (some v)).2 = b) :
    (x >>= f).1 = true → (x >>= f).2 = a + b := by
  intro hacc
  rw [Counted.bind_fst] at hacc
  rw [Counted.bind_snd]
  cases h : x.1 with
  | none =>
    rw [h, hnone] at hacc
    cases hacc
  | some v =>
    obtain ⟨hq, ha⟩ := hx v h
    rw [h] at hacc
    rw [ha, hf v hq hacc]

variable (H : Hashes Id)

/-- A WOTS+C key recovered from a signature: the digits have the sum `T`, so the chains make
`V · (W − 1) − T` steps. -/
theorem accept_wotsPkFromSig (hH : H.Sized) (P : Bytes) (l t leaf : ℕ) (M sig : Bytes)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N) :
    ∀ pk, (Gen.wotsPkFromSig (counted H) P l t leaf M sig).1 = some pk →
      (Gen.wotsPkFromSig (counted H) P l t leaf M sig).2 = 1 + (V * (W - 1) - T) + 7 := by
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
    exact fun pk h ↦ by cases h
  rw [ite_eq_right hsum]
  have hsum' : x.sum = T := not_not.mp hsum
  intro pk _
  simp only [Counted.bind_snd, Counted.map_snd]
  have hsd : (sig.drop 4).length = V * N := by rw [List.length_drop, hs, Nat.add_sub_cancel_left]
  have hcl := chunks_length V N (by decide) _ hsd
  have key : ∀ f : Bytes × ℕ → Counted Bytes,
      (∀ v ∈ chunks (sig.drop 4) N, ∀ i,
        (f (v, i)).1.length = N ∧ (f (v, i)).2 = 15 - x.getD i 0) →
        1 + (((chunks (sig.drop 4) N).zipIdx.mapM f).2 +
          (Gen.th (counted H) P (adrs l t WOTS_PK leaf)
            ((chunks (sig.drop 4) N).zipIdx.mapM f).1.flatten).2) =
          1 + (V * (W - 1) - T) + 7 := fun f hf ↦ by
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

/-- An accepted layer of the verifier: the WOTS+C key and one call per node of the path. -/
theorem accept_verifyLayer (hH : H.Sized) (P : Bytes) (index layer : ℕ) (M sig : Bytes) (n : ℕ)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N + n * N) :
    ∀ r, (Gen.verifyLayer (counted H) P index layer M sig).1 = some r → r.length = N ∧
      (Gen.verifyLayer (counted H) P index layer M sig).2 = 1 + (V * (W - 1) - T) + 7 + n := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  simp only [Counted.bind_fst, Counted.bind_snd]
  have hw1 := (verify_wotsPkFromSig H hH P layer tree leaf M (sig.take (4 + V * N)) hP hM
    (by rw [List.length_take, hs]; omega)).1
  have hw2 := accept_wotsPkFromSig H hH P layer tree leaf M (sig.take (4 + V * N)) hP hM
    (by rw [List.length_take, hs]; omega)
  have hdrop : (sig.drop (4 + V * N)).length = n * N := by
    rw [List.length_drop, hs, Nat.add_sub_cancel_left]
  generalize Gen.wotsPkFromSig (counted H) P layer tree leaf M (sig.take (4 + V * N)) = w
    at hw1 hw2 ⊢
  obtain ⟨_ | pk, c⟩ := w
  · exact fun r h ↦ by cases h
  · have hc := climb_calls (Gen.treeNode (counted H) P layer tree)
      (fun z i x hx ↦ treeNode_calls H hH P layer tree hP z i x hx) pk leaf
      (chunks (sig.drop (4 + V * N)) N) (hw1 pk rfl) (chunks_mem_length n N (by decide) _ hdrop)
    rw [chunks_length n N (by decide) _ hdrop] at hc
    have hc2 : c = 1 + (V * (W - 1) - T) + 7 := hw2 pk rfl
    simp only [Counted.map_fst, Counted.map_snd]
    exact fun r h ↦ ⟨by cases h; exact hc.1, by rw [hc.2, hc2]⟩

/-- An accepting verification makes exactly `verifyCalls` permutation calls. -/
theorem verify_calls_eq (hH : H.Sized) (pk m sig : Bytes) :
    (Gen.verify (counted H) pk m sig).run.1 = true →
      (Gen.verify (counted H) pk m sig).run.2 = verifyCalls := by
  unfold Gen.verify Counted.run
  by_cases hlen : pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG
  · rw [ite_eq_left hlen]
    exact fun h ↦ by cases h
  rw [ite_eq_right hlen]
  simp only [not_or, not_not] at hlen
  obtain ⟨hpk, hm, hsig⟩ := hlen
  have hP : (pk.take N).length = N := by rw [List.length_take, hpk]; omega
  have hroot : (pk.drop N).length = N := by rw [List.length_drop, hpk]; omega
  have hR : (sig.take N).length = N := by rw [List.length_take, hsig]; decide
  have hn : verifyCalls = 1 + ((K * (A + 1) + 3) + ((1 + (V * (W - 1) - T) + 7 + 5) +
      ((1 + (V * (W - 1) - T) + 7 + 5) + ((1 + (V * (W - 1) - T) + 7 + 20) + 0)))) := by decide
  rw [hn]
  refine accept_bind _ _ (fun d ↦ d.2.length = K) _ _
    (digest_calls H _ _ _ _ hR hP hroot hm) ?_ ?_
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
  refine accept_bind _ _ (fun M ↦ M.length = N) _ _ hf2 hf1 ?_
  intro M0 hM0
  have ha := accept_verifyLayer H hH (pk.take N) index 0 M0
    ((sig.drop (N + K * (A + 1) * N)).take (4 + V * N + 5 * N)) 5 hP hM0
    (by rw [List.length_take, List.length_drop, hsig]; decide)
  refine accept_bind_some _ _ (fun M ↦ M.length = N) _ _ ha ?_ ?_
  · rfl
  intro M1 hM1
  have hb := accept_verifyLayer H hH (pk.take N) index 1 M1
    (((sig.drop (N + K * (A + 1) * N)).drop (4 + V * N + 5 * N)).take (4 + V * N + 5 * N)) 5 hP
    hM1 (by rw [List.length_take, List.length_drop, List.length_drop, hsig]; decide)
  refine accept_bind_some _ _ (fun M ↦ M.length = N) _ _ hb ?_ ?_
  · rfl
  intro M2 hM2
  have hc := accept_verifyLayer H hH (pk.take N) index 2 M2
    (((sig.drop (N + K * (A + 1) * N)).drop (4 + V * N + 5 * N)).drop (4 + V * N + 5 * N)) 20 hP
    hM2 (by rw [List.length_drop, List.length_drop, List.length_drop, hsig]; decide)
  refine accept_bind_some _ _ (fun _ ↦ True) _ _ (fun v h ↦ ⟨trivial, (hc v h).2⟩) ?_ ?_
  · rfl
  intro M3 _ _
  rfl

/-- `verifyCalls` is 920. -/
theorem verifyCalls_eq : verifyCalls = 920 := by decide

/-! ### In the model, under a fixed permutation -/

/-- The verifier of the spec on any three byte strings (a message of any length): under every fixed
permutation, an accepting run makes exactly 920 calls of `π`. -/
theorem verify_bytes_accept_calls_eq (σ : Equiv.Perm KeccakState) (pk m sig : Bytes) :
    ∀ out ∈ support (simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost (verify pk m sig))),
      out.1 = true → out.2 = 920 := by
  intro out hout hacc
  rw [simulateQ_verify_cost, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  exact (verify_calls_eq (hashesOf σ) (hashesOf_sized σ) pk m sig hacc).trans verifyCalls_eq

/-- Under every fixed permutation, an accepting verification of the scheme makes exactly 920 calls
of `π`. -/
theorem verify_accept_calls_eq (p : Profile) (σ : Equiv.Perm KeccakState) (pk : Bytes)
    (message : Vector UInt8 MSG_LEN) (signature : Bytes) :
    ∀ out ∈ support (simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost ((scheme p).verify pk message signature))),
      out.1 = true → out.2 = 920 :=
  verify_bytes_accept_calls_eq σ pk message.toList signature

/-- Under every fixed permutation, an accepting verification of the scheme makes at least 920 calls
of `π`. -/
theorem verify_accept_calls (p : Profile) (σ : Equiv.Perm KeccakState) (pk : Bytes)
    (message : Vector UInt8 MSG_LEN) (signature : Bytes) :
    ∀ out ∈ support (simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost ((scheme p).verify pk message signature))),
      out.1 = true → 920 ≤ out.2 :=
  fun out hout hacc ↦ (verify_accept_calls_eq p σ pk message signature out hout hacc).ge

end leanSphincs.Spec
