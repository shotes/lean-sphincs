module

public import Proof.Spec.CountBlocks

@[expose] public section

/-! The two searches of the signer of `Scheme/Spec.lean` with fixed hash functions: one permutation
call per attempt, and what a successful search returns. -/

namespace leanSphincs.Spec

/-- A counter search makes one call per attempt. -/
theorem wotsCounter_calls (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes)
    (hP : P.length = N) (hM : M.length = N) : ∀ attempts c : ℕ,
    (Gen.wotsCounter (counted H) P layer tree leaf M attempts c).2 =
      counterTries H P layer tree leaf M attempts c := by
  intro attempts
  induction attempts with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have hv : (Gen.digits (counted H) P layer tree leaf M (be 4 c)).1 =
        Id.run (Gen.digits H P layer tree leaf M (be 4 c)) := sameValue_digits H ..
    rw [Gen.wotsCounter, counterTries, Counted.bind_snd,
      digits_calls H P layer tree leaf M (be 4 c) hP hM (be_length 4 c), hv]
    by_cases h : (Id.run (Gen.digits H P layer tree leaf M (be 4 c))).sum = T
    · simp only [h, ↓reduceIte, Counted.pure_snd]
    · simp only [h, ↓reduceIte, ih]

/-- A counter search returns `V` digits of sum `T`. -/
theorem wotsCounter_some (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    ∀ (attempts c c' : ℕ) (x : List ℕ),
      (Gen.wotsCounter (counted H) P layer tree leaf M attempts c).1 = some (c', x) →
        x.sum = T ∧ x.length = V := by
  intro attempts
  induction attempts with
  | zero => intro c c' x h; cases h
  | succ n ih =>
    intro c c' x h
    have hv : (Gen.digits (counted H) P layer tree leaf M (be 4 c)).1 =
        Id.run (Gen.digits H P layer tree leaf M (be 4 c)) := sameValue_digits H ..
    have hl := digits_length H P layer tree leaf M (be 4 c)
    rw [← hv] at hl
    rw [Gen.wotsCounter, Counted.bind_fst] at h
    by_cases hs : (Gen.digits (counted H) P layer tree leaf M (be 4 c)).1.sum = T
    · simp only [hs, ↓reduceIte, Counted.pure_fst, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hs, hl⟩
    · simp only [hs, ↓reduceIte] at h
      exact ih _ _ _ h

/-- A WOTS+C signature makes the calls of its search, 6 for its secrets and at most `T` chain steps. -/
theorem wotsSign_calls_le (H : Hashes Id) (hH : H.Sized) (P S : Bytes) (layer tree leaf : ℕ)
    (M : Bytes) (hP : P.length = N) (hS : S.length = 32) (hM : M.length = N) :
    (Gen.wotsSign (counted H) P S layer tree leaf M).2 ≤
      counterTries H P layer tree leaf M ATTEMPTS 0 + (6 + T) := by
  unfold Gen.wotsSign
  have h1 := wotsCounter_calls H P layer tree leaf M hP hM ATTEMPTS 0
  have h2 := wotsCounter_some H P layer tree leaf M ATTEMPTS 0
  rw [Counted.bind_snd]
  generalize counterTries H P layer tree leaf M ATTEMPTS 0 = t at h1 ⊢
  generalize Gen.wotsCounter (counted H) P layer tree leaf M ATTEMPTS 0 = r at h1 h2 ⊢
  obtain ⟨v, n⟩ := r
  simp only at h1 h2 ⊢
  subst h1
  rcases v with _ | ⟨c, x⟩
  · simp only [Counted.pure_snd]
    omega
  · obtain ⟨hsum, hlen⟩ := h2 c x rfl
    simp only [Counted.bind_snd, Counted.pure_snd]
    have hmem : ∀ a ∈ (Gen.wotsSecrets (counted H) P S layer tree leaf).1, a.length = N :=
      secrets_mem_length H hH _ _ _ _
    have hlen' : (Gen.wotsSecrets (counted H) P S layer tree leaf).1.length = x.length := by
      rw [hlen]
      exact secrets_length H hH _ _ _ _
    rw [wotsSecrets_calls H P S layer tree leaf hP hS,
      Counted.mapM_zipIdx_snd _ (fun i ↦ x.getD i 0) _ (fun a ha i ↦ by
        simpa using (chain_calls H hH P layer tree leaf i a 0 (x.getD i 0) hP (hmem a ha)).2),
      hlen', sum_map_getD, hsum]
    omega

/-- The randomizer search makes one call per attempt. -/
theorem randomizer_calls (H : Hashes Id) (sk : SecretKey) (m : Bytes) (hP : sk.P.length = N)
    (hroot : sk.root.length = N) (hm : m.length = MSG_LEN) : ∀ attempts R : ℕ,
    (Gen.randomizer (counted H) sk m attempts R).2 = randomizerTries H sk m attempts R := by
  intro attempts
  induction attempts with
  | zero => intro R; rfl
  | succ n ih =>
    intro R
    have hv : (Gen.digest (counted H) (be N R) sk.P sk.root m).1 =
        Id.run (Gen.digest H (be N R) sk.P sk.root m) := sameValue_digest H ..
    have hc := digest_calls H (be N R) sk.P sk.root m (be_length N R) hP hroot hm
    rw [Gen.randomizer, randomizerTries, Counted.bind_snd, hc, ← hv]
    generalize Gen.digest (counted H) (be N R) sk.P sk.root m = d
    rcases d with ⟨⟨index, indices⟩, k⟩
    simp only
    by_cases h : (position index 2).2 < 2 ^ sk.b
    · simp only [h, ↓reduceIte, Counted.pure_snd]
    · simp only [h, ↓reduceIte, ih]

/-- The randomizer search returns `K` FORS indices. -/
theorem randomizer_some (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    ∀ (attempts R : ℕ) (Rb : Bytes) (index : ℕ) (indices : List ℕ),
      (Gen.randomizer (counted H) sk m attempts R).1 = some (Rb, index, indices) →
        indices.length = K := by
  intro attempts
  induction attempts with
  | zero => intro R Rb index indices h; cases h
  | succ n ih =>
    intro R Rb index indices h
    have hv : (Gen.digest (counted H) (be N R) sk.P sk.root m).1 =
        Id.run (Gen.digest H (be N R) sk.P sk.root m) := sameValue_digest H ..
    have hl := digest_indices_length H (be N R) sk.P sk.root m
    rw [← hv] at hl
    rw [Gen.randomizer, Counted.bind_fst] at h
    generalize Gen.digest (counted H) (be N R) sk.P sk.root m = d at h hl
    rcases d with ⟨⟨i, is⟩, k⟩
    simp only at h hl
    by_cases hs : (position i 2).2 < 2 ^ sk.b
    · simp only [hs, ↓reduceIte, Counted.pure_fst, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact hl
    · simp only [hs, ↓reduceIte] at h
      exact ih _ _ _ _ h

end leanSphincs.Spec
