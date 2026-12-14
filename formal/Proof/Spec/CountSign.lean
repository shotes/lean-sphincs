module

public import Proof.Spec.CountFors
public import Proof.Spec.CountLayer

@[expose] public section

/-! The signer of `Scheme/Spec.lean` with fixed hash functions makes at most `signFixed` permutation
calls plus one for each search attempt. -/

namespace leanSphincs.Spec

/-- The signer's fixed calls, as a number. -/
theorem sign_signFixed : signFixed = 77807 := by decide

/-- A bound on a counted bind, next to a bind of the same values that computes the attempts. -/
theorem sign_bind {α β : Type} {x : Counted α} {y : Id α} {F : α → Counted β} {G : α → Id ℕ}
    {e c : ℕ} (hxy : x.1 = y.run) (h : e + x.2 + (F x.1).2 ≤ c + (G x.1).run) :
    e + (x >>= F).2 ≤ c + (y >>= G).run := by
  rw [Counted.bind_snd, Id.run_bind, ← hxy, ← Nat.add_assoc]
  exact h

/-- A bound on a counted result, next to the attempts. -/
theorem sign_pure {α : Type} (a : α) (n : ℕ) {e c : ℕ} (h : e ≤ c + n) :
    e + (pure a : Counted α).2 ≤ c + (pure n : Id ℕ).run := h

/-- A bound on a last counted bind. -/
theorem sign_last {α β : Type} {x : Counted α} {F : α → Counted β} {e c : ℕ}
    (h : e + x.2 + (F x.1).2 ≤ c) : e + (x >>= F).2 ≤ c := by
  rw [Counted.bind_snd, ← Nat.add_assoc]
  exact h

/-- An option that is no pair is `none`. -/
theorem sign_none2 {α β : Type} {o : Option (α × β)} (h : ∀ a b, o = some (a, b) → False) :
    o = none := by
  rcases o with _ | ⟨a, b⟩
  · rfl
  · exact (h a b rfl).elim

/-- An option that is no triple is `none`. -/
theorem sign_none3 {α β γ : Type} {o : Option (α × β × γ)}
    (h : ∀ a b c, o = some (a, b, c) → False) : o = none := by
  rcases o with _ | ⟨a, b, c⟩
  · rfl
  · exact (h a b c rfl).elim

/-- A signature under a well-formed key makes at most `signFixed` permutation calls plus one for
each search attempt. -/
theorem sign_calls_le (H : Hashes Id) (hH : H.Sized) (sk : SecretKey) (hsk : sk.WellFormed)
    (m : Bytes) (hm : m.length = MSG_LEN) :
    (Gen.sign (counted H) sk m).run.2 ≤ signFixed + signTries H sk m := by
  have hfixed := sign_signFixed
  have hfors : K * (151 + 2 ^ A + (2 ^ A - 1)) + 3 = 37369 := by decide
  have htree : 32 * (6 + V * (W - 1) + 7) + 31 = 19647 := by decide
  have hT : T = 375 := rfl
  have hlen : (sk.prf ++ sk.P ++ FRAME ++ m).length / 136 + 1 = 1 := by
    simp only [List.length_append, hsk.prf, hsk.P, FRAME_length, hm, N, MSG_LEN]
  have hk := sameValue_keccak256 H (sk.prf ++ sk.P ++ FRAME ++ m)
  have hkc : ((counted H).keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)).2 =
      (sk.prf ++ sk.P ++ FRAME ++ m).length / 136 + 1 := rfl
  rw [hlen] at hkc
  have hr := sameValue_randomizer H sk m ATTEMPTS
  have hrc := randomizer_calls H sk m hsk.P hsk.root hm ATTEMPTS
  have hrs := randomizer_some H sk m ATTEMPTS
  have hf := sameValue_forsSign H sk.P sk.S
  have hfc := fun tree leaf indices ↦ forsSign_calls H hH sk.P sk.S tree leaf indices hsk.P hsk.S
  have hfl := forsSign_length H hH sk.P sk.S
  have hl := sameValue_signLayer H sk
  have hlc := signLayer_calls_le H hH sk hsk
  have hll := signLayer_some_length H hH sk hsk
  unfold Gen.sign signTries
  rw [ite_eq_right (not_not.mpr hm)]
  generalize Gen.randomizer (counted H) sk m ATTEMPTS = r at hr hrc hrs ⊢
  generalize Gen.randomizer H sk m ATTEMPTS = r' at hr ⊢
  generalize randomizerTries H sk m ATTEMPTS = rt at hrc ⊢
  generalize Gen.forsSign (counted H) sk.P sk.S = f at hf hfc hfl ⊢
  generalize Gen.forsSign H sk.P sk.S = f' at hf ⊢
  generalize Gen.signLayer (counted H) sk = l at hl hlc hll ⊢
  generalize Gen.signLayer H sk = l' at hl ⊢
  generalize layerTries H sk = lt at hlc ⊢
  generalize (counted H).keccak256 (sk.prf ++ sk.P ++ FRAME ++ m) = kc at hk hkc ⊢
  generalize H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m) = ko at hk ⊢
  generalize position = pos
  rw [Counted.run]
  refine Nat.le_trans (Nat.le_of_eq (Nat.zero_add _).symm) (sign_bind hk ?_)
  refine sign_bind (hr _) ?_
  rw [hkc, hrc]
  generalize toNat (List.take N kc.1) = R0
  split
  next R index indices hx =>
    rw [hx]
    have hK := hrs R0 R index indices hx
    split
    next tree leaf hp =>
      have hf' : (f tree leaf indices).1 = (f' (pos index 0).1 (pos index 0).2 indices).run := by
        rw [hp]
        exact hf _ _ _
      refine sign_bind hf' ?_
      rw [hfc _ _ _ hK, hfors]
      have hM := hfl tree leaf indices
      split
      next M fors hv =>
        rw [hv] at hM ⊢
        refine sign_bind (hl _ _ _) ?_
        have h0 : (l index 0 M).2 ≤ lt index 0 M + (6 + T) + (32 * (6 + V * (W - 1) + 7) + 31) :=
          hlc index 0 M hM
        rw [htree, hT] at h0
        split
        next sig0 M1 hx0 =>
          rw [hx0]
          have hM1 := hll index 0 M sig0 M1 hx0
          refine sign_bind (hl _ _ _) ?_
          have h1 : (l index 1 M1).2 ≤
              lt index 1 M1 + (6 + T) + (32 * (6 + V * (W - 1) + 7) + 31) := hlc index 1 M1 hM1
          rw [htree, hT] at h1
          split
          next sig1 M2 hx1 =>
            rw [hx1]
            have hM2 := hll index 1 M1 sig1 M2 hx1
            refine sign_last ?_
            have h2 : (l index 2 M2).2 ≤ lt index 2 M2 + (6 + T) := hlc index 2 M2 hM2
            rw [hT] at h2
            split
            · exact sign_pure _ _ (by omega)
            · exact sign_pure _ _ (by omega)
          next hno =>
            rw [sign_none2 hno]
            exact sign_pure _ _ (by omega)
        next hno =>
          rw [sign_none2 hno]
          exact sign_pure _ _ (by omega)
  next hno =>
    rw [sign_none3 hno]
    exact sign_pure _ _ (by omega)

end leanSphincs.Spec
