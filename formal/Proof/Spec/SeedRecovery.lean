module

public import Proof.Rpm.SeedRecovery
public import Proof.Spec.Main
public import Proof.Spec.Costs
public import Proof.Spec.CountKeygen

@[expose] public section

/-!
# Seed-recovery resistance of the scheme of `Scheme/Spec.lean`

Transports `plainSeedRecoveryGame` across a scheme `Encoding` with injective `publicKey`
(`Encoding.seedRecovery`), proves lower bounds on key generation (`keygen_min_cost`) and signing
(`sign_min_cost`) of `Spec.scheme`, and combines them with `Rpm.plainSeedRecoveryGame_rpm_le` to
obtain 236 bits of seed-recovery resistance in the counting mode `{.direct, .signer, .verifier}`
(`Spec.seedRecoveryResistant`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

open Transfer

variable {Seed PK SK M Sig Seed' PK' SK' M' Sig' : Type}
  {old : SignatureScheme Seed PK SK M Sig} {new : SignatureScheme Seed' PK' SK' M' Sig'}

/-- The seed-recovery adversary against `old` obtained by translating an adversary against `new`. -/
def Encoding.seedAdversary (e : Encoding old new)
    (adversary : PK' → OracleComp (RandomPermutationOracles + (M' →ₒ Option Sig')) Seed')
    (pk : PK) : OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) Seed :=
  e.seed <$> simulateQ (translate e.request e.response) (adversary (e.publicKey pk))

/-- Plain seed-recovery advantage carries over across a scheme encoding whenever `e.publicKey` is
injective. -/
theorem Encoding.seedRecovery [DecidableEq PK] [DecidableEq PK'] (e : Encoding old new)
    (hpk : Function.Injective e.publicKey)
    (adversary : PK' → OracleComp (RandomPermutationOracles + (M' →ₒ Option Sig')) Seed') :
    Pr{let b ← runWithRandomPermutation (plainSeedRecoveryGame new adversary)}[b = true] ≤
      Pr{let b ← runWithRandomPermutation (plainSeedRecoveryGame old (e.seedAdversary adversary))}[
        b = true] := by
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  let N : Seed' → ProbComp Bool := fun s ↦
    (fun z : Seed' × QueryLog (M' →ₒ Option Sig') ↦
      decide ((e.keysNew σ z.1).1 = (e.keysNew σ s).1)) <$>
      simulateQ (permutationImpl σ)
        (phase (new.sign (e.keysNew σ s).2) (adversary (e.keysNew σ s).1))
  let O : Seed → ProbComp Bool := fun s ↦
    (fun z : Seed × QueryLog (M →ₒ Option Sig) ↦
      decide ((e.keysOld σ z.1).1 = (e.keysOld σ s).1)) <$>
      simulateQ (permutationImpl σ)
        (phase (old.sign (e.keysOld σ s).2) (e.seedAdversary adversary (e.keysOld σ s).1))
  have hN : simulateQ (permutationImpl σ) (plainSeedRecoveryGame new adversary) =
      new.sampleSeed >>= N := by
    simp only [plainSeedRecoveryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysNew_eq, pure_bind, map_pure, bind_pure_comp, N]
  have hO : simulateQ (permutationImpl σ) (plainSeedRecoveryGame old (e.seedAdversary adversary)) =
      old.sampleSeed >>= O := by
    simp only [plainSeedRecoveryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysOld_eq, pure_bind, map_pure, bind_pure_comp, O]
  rw [hN, hO]
  have hstep : ∀ s, Pr{let b ← N s}[b = true] ≤ Pr{let b ← O (e.seed s)}[b = true] := by
    intro s
    simp only [N, O]
    rw [Encoding.seedAdversary, phase_map, simulateQ_map, prEvent_map, prEvent_map, prEvent_map,
      e.publicKey_eq]
    exact prEvent_phase_translate_le σ e.request e.response (old.sign (e.keysOld σ (e.seed s)).2)
      (new.sign (e.keysNew σ s).2) (e.signOld σ (e.keysOld σ (e.seed s)).2)
      (fun m ↦ e.signOld_eq σ _ m) (fun m ↦ by rw [e.signNew_eq, e.sign_eq]) _
      (fun a _ ↦ decide ((e.keysNew σ a).1 = e.publicKey (e.keysOld σ (e.seed s)).1) = true)
      (fun a _ ↦ decide ((e.keysOld σ (e.seed a)).1 = (e.keysOld σ (e.seed s)).1) = true)
      fun a _ hP ↦ by
        rw [decide_eq_true_eq] at hP ⊢
        rw [e.publicKey_eq] at hP
        exact hpk hP
  calc Pr{let b ← new.sampleSeed >>= N}[b = true]
      ≤ Pr{let b ← new.sampleSeed >>= fun s ↦ O (e.seed s)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← old.sampleSeed >>= O}[b = true] := by
        rw [← (e.seed_uniform.bind_left _).prEvent_eq, bind_map_left]

end leanSphincs.Model

namespace leanSphincs.Spec

open Model Transfer Rpm

/-! ## Injectivity of public-key encoding -/

/-- The byte encoding of public keys is injective. -/
theorem encPublicKey_injective [Params] : Function.Injective (@encPublicKey ‹_›) := by
  intro pk₁ pk₂ h
  simp only [encPublicKey] at h
  have hlen : (bytesLE hashBytes pk₁.parameter).length = (bytesLE hashBytes pk₂.parameter).length :=
    (bytesLE_length hashBytes pk₁.parameter).trans (bytesLE_length hashBytes pk₂.parameter).symm
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  cases pk₁
  cases pk₂
  congr
  · exact bytesLE_injective h2
  · exact bytesLE_injective h1

/-! ## Lower bounds on key generation and signing costs -/

/-- Key generation of `Spec.scheme p` makes at least `keygenCalls p.b` calls of `π`. -/
theorem keygen_min_cost (p : Profile) : KeygenMinCost (scheme p) (keygenCalls p.b) := by
  intro σ seed out hout
  simp only [scheme, simulateQ_keygen_cost, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  have h := keygen_calls (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b
    (by cases p <;> decide)
  exact h.ge

/-- A failed randomizer search exhausted all `attempts` attempts. -/
theorem randomizer_none_tries (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    ∀ attempts R : ℕ, (Gen.randomizer (counted H) sk m attempts R).1 = none →
      randomizerTries H sk m attempts R = attempts
  | 0, _, _ => rfl
  | attempts + 1, R, h => by
    have hv : (Gen.digest (counted H) (be N R) sk.P sk.root m).1 =
        Id.run (Gen.digest H (be N R) sk.P sk.root m) := sameValue_digest H ..
    rw [Gen.randomizer, Counted.bind_fst] at h
    rw [randomizerTries]
    generalize hd : Gen.digest (counted H) (be N R) sk.P sk.root m = d at h hv
    rcases d with ⟨⟨i, is⟩, k⟩
    simp only at h hv
    rw [← hv]
    by_cases hs : (position i 2).2 < 2 ^ sk.b
    · simp only [hs, ↓reduceIte, Counted.pure_fst] at h
      cases h
    · simp only [hs, ↓reduceIte] at h ⊢
      rw [randomizer_none_tries H sk m attempts _ h]
      omega

/-- A failed counter search exhausted all `attempts` attempts. -/
theorem wotsCounter_none_tries (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    ∀ attempts c : ℕ, (Gen.wotsCounter (counted H) P layer tree leaf M attempts c).1 = none →
      counterTries H P layer tree leaf M attempts c = attempts
  | 0, _, _ => rfl
  | attempts + 1, c, h => by
    have hv : (Gen.digits (counted H) P layer tree leaf M (be 4 c)).1 =
        Id.run (Gen.digits H P layer tree leaf M (be 4 c)) := sameValue_digits H ..
    rw [Gen.wotsCounter, Counted.bind_fst] at h
    rw [counterTries, ← hv]
    by_cases hs : (Gen.digits (counted H) P layer tree leaf M (be 4 c)).1.sum = T
    · simp only [hs, ↓reduceIte, Counted.pure_fst] at h
      cases h
    · simp only [hs, ↓reduceIte] at h ⊢
      rw [wotsCounter_none_tries H P layer tree leaf M attempts (c + 1) h]
      omega

/-- A failed `Gen.wotsSign` exhausted all `ATTEMPTS` counter attempts. -/
theorem wotsSign_none_calls_ge (H : Hashes Id) (P S : Bytes) (layer tree leaf : ℕ)
    (M : Bytes) (hP : P.length = N) (hM : M.length = N)
    (h : (Gen.wotsSign (counted H) P S layer tree leaf M).1 = none) :
    ATTEMPTS ≤ (Gen.wotsSign (counted H) P S layer tree leaf M).2 := by
  unfold Gen.wotsSign at h ⊢
  have hwc := wotsCounter_calls H P layer tree leaf M hP hM ATTEMPTS 0
  have hwn := wotsCounter_none_tries H P layer tree leaf M ATTEMPTS 0
  rw [Counted.bind_fst] at h
  rw [Counted.bind_snd]
  generalize Gen.wotsCounter (counted H) P layer tree leaf M ATTEMPTS 0 = r at h hwc hwn ⊢
  rcases r with ⟨o, n⟩
  simp only at h hwc hwn ⊢
  rcases o with _ | ⟨c, x⟩
  · have hn : n = ATTEMPTS := hwc.trans (hwn rfl)
    simp only [Counted.pure_snd]
    omega
  · simp only [Counted.bind_fst, Counted.pure_fst] at h
    cases h

/-- A lower layer of `Gen.signLayer` makes at least `19,647` calls on every path, and at least
`ATTEMPTS` calls whenever it returns `none`. -/
theorem signLayer_lower_calls_ge (H : Hashes Id) (hH : H.Sized) (sk : SecretKey)
    (hsk : sk.WellFormed) (index layer : ℕ) (hl : layer < 2) (M : Bytes) (hM : M.length = N) :
    19647 ≤ (Gen.signLayer (counted H) sk index layer M).2 ∧
      ((Gen.signLayer (counted H) sk index layer M).1 = none →
        ATTEMPTS ≤ (Gen.signLayer (counted H) sk index layer M).2) := by
  have htree : 32 * (6 + V * (W - 1) + 7) + 31 = 19647 := by decide
  have hatt : 19647 ≤ ATTEMPTS := by decide
  unfold Gen.signLayer
  have hw := wotsSign_none_calls_ge H sk.P sk.S layer (position index layer).1
    (position index layer).2 M hsk.P hM
  generalize position index layer = p at hw ⊢
  rcases p with ⟨tree, leaf⟩
  rw [show ((tree, leaf) : ℕ × ℕ).1 = tree from rfl,
    show ((tree, leaf) : ℕ × ℕ).2 = leaf from rfl] at hw
  simp only []
  generalize Gen.wotsSign (counted H) sk.P sk.S layer tree leaf M = w at hw ⊢
  rw [Counted.bind_snd, Counted.bind_fst]
  rcases w with ⟨o, n⟩
  simp only at hw ⊢
  rcases o with _ | wots
  · have hn : ATTEMPTS ≤ n := hw rfl
    simp only [Counted.pure_snd]
    exact ⟨by omega, fun _ ↦ by omega⟩
  · obtain ⟨h1, h2, -⟩ := layer_tree H hH sk.P sk.S hsk.P hsk.S layer tree
    simp only [Counted.bind_fst, Counted.bind_snd, Counted.pure_fst, Counted.pure_snd, hl,
      ↓reduceIte, layer_height layer hl, h1, h2, htree]
    exact ⟨by omega, fun h ↦ by cases h⟩

private theorem ge_bind {α β : Type} {x : Counted α} {F : α → Counted β} {e c : ℕ}
    (h : c ≤ e + x.2 + (F x.1).2) : c ≤ e + (x >>= F).2 := by
  rw [Counted.bind_snd, ← Nat.add_assoc]
  exact h

/-- Every execution of `Gen.sign` under a well-formed secret key and a 40-byte message makes at
least `76,663` permutation calls, whether it succeeds or returns `none`. -/
theorem sign_calls_ge (H : Hashes Id) (hH : H.Sized) (sk : SecretKey) (hsk : sk.WellFormed)
    (m : Bytes) (hm : m.length = MSG_LEN) :
    76663 ≤ (Gen.sign (counted H) sk m).run.2 := by
  have hfors : K * (151 + 2 ^ A + (2 ^ A - 1)) + 3 = 37369 := by decide
  have hatt : 76663 ≤ ATTEMPTS := by decide
  have hrc := randomizer_calls H sk m hsk.P hsk.root hm ATTEMPTS
  have hrn := randomizer_none_tries H sk m ATTEMPTS
  have hrs := randomizer_some H sk m ATTEMPTS
  have hfc := fun tree leaf indices ↦ forsSign_calls H hH sk.P sk.S tree leaf indices hsk.P hsk.S
  have hfl := forsSign_length H hH sk.P sk.S
  have hl0 := signLayer_lower_calls_ge H hH sk hsk
  have hll := signLayer_some_length H hH sk hsk
  unfold Gen.sign
  rw [ite_eq_right (not_not.mpr hm)]
  generalize Gen.randomizer (counted H) sk m ATTEMPTS = r at hrc hrn hrs ⊢
  generalize Gen.forsSign (counted H) sk.P sk.S = f at hfc hfl ⊢
  generalize Gen.signLayer (counted H) sk = l at hl0 hll ⊢
  generalize (counted H).keccak256 (sk.prf ++ sk.P ++ FRAME ++ m) = kc
  generalize position = pos
  rw [Counted.run]
  refine Nat.le_trans ?_ (Nat.le_of_eq (Nat.zero_add _))
  refine ge_bind ?_
  refine ge_bind ?_
  generalize toNat (List.take N kc.1) = R0
  split
  next R index indices hx =>
    have hK := hrs R0 R index indices hx
    split
    next tree leaf hp =>
      refine ge_bind ?_
      have hfc0 := hfc tree leaf indices hK
      rw [hfors] at hfc0
      have hM := hfl tree leaf indices
      split
      next M fors hv =>
        rw [hv] at hM
        refine ge_bind ?_
        obtain ⟨hl0_ge, hl0_none⟩ := hl0 index 0 (by decide) M hM
        split
        next sig0 M1 hx0 =>
          have hM1 := hll index 0 M sig0 M1 hx0
          refine ge_bind ?_
          obtain ⟨hl1_ge, -⟩ := hl0 index 1 (by decide) M1 hM1
          omega
        next hno =>
          have hnone : (l index 0 M).1 = none := sign_none2 hno
          have := hl0_none hnone
          omega
  next hno =>
    have hnone : (r R0).1 = none := sign_none3 hno
    have h1 := (hrc R0).trans (hrn R0 hnone)
    omega

/-- Signing under any generated key of `Spec.scheme p` makes at least `76,663` calls of `π`. -/
theorem sign_min_cost (p : Profile) : SignMinCost (scheme p) 76663 := by
  intro σ seed keys hkeys message out hout
  simp only [scheme, simulateQ_keygen, support_pure, Set.mem_singleton_iff] at hkeys
  subst hkeys
  simp only [scheme, simulateQ_sign_cost, support_pure, Set.mem_singleton_iff] at hout
  subst hout
  exact sign_calls_ge (hashesOf σ) (hashesOf_sized σ) _
    (keygen_wellFormed (hashesOf σ) (hashesOf_sized σ) seed.toList (by simp) p.b)
    message.toList (by simp)

/-! ## Arithmetic closing and the 236-bit theorem -/

private theorem seedRecovery_arith {Q q : ℕ} (hq : q < 2 ^ 236) (hQ : Q ≤ 224_100 * q) :
    ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 + (Q : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 236 := by
  have hnat : (2 * 2 ^ 64 + 37) * 2 ^ 189 * Q + Q ^ 2 ≤ 2 ^ 273 * q := by
    have hconst : (2 * 2 ^ 64 + 37) * 224_100 + 224_100 ^ 2 * 2 ^ 47 ≤ 2 ^ 84 := by decide
    have h1 : (2 * 2 ^ 64 + 37) * 2 ^ 189 * Q ≤ (2 * 2 ^ 64 + 37) * 224_100 * 2 ^ 189 * q := by
      have := Nat.mul_le_mul_left ((2 * 2 ^ 64 + 37) * 2 ^ 189) hQ
      calc (2 * 2 ^ 64 + 37) * 2 ^ 189 * Q
          ≤ (2 * 2 ^ 64 + 37) * 2 ^ 189 * (224_100 * q) := this
        _ = (2 * 2 ^ 64 + 37) * 224_100 * 2 ^ 189 * q := by ring
    have h2 : Q ^ 2 ≤ 224_100 ^ 2 * 2 ^ 47 * 2 ^ 189 * q := by
      have hsq : Q ^ 2 ≤ (224_100 * q) ^ 2 := Nat.pow_le_pow_left hQ 2
      have hql : q ≤ 2 ^ 236 := hq.le
      calc Q ^ 2 ≤ (224_100 * q) ^ 2 := hsq
        _ = 224_100 ^ 2 * q * q := by ring
        _ ≤ 224_100 ^ 2 * 2 ^ 236 * q := by
            have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (224_100 ^ 2) hql)
            simpa [Nat.mul_assoc] using this
        _ = 224_100 ^ 2 * 2 ^ 47 * 2 ^ 189 * q := by ring
    have h3 : ((2 * 2 ^ 64 + 37) * 224_100 + 224_100 ^ 2 * 2 ^ 47) * 2 ^ 189 * q ≤
        2 ^ 84 * 2 ^ 189 * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_right (2 ^ 189) hconst)
    calc (2 * 2 ^ 64 + 37) * 2 ^ 189 * Q + Q ^ 2
        ≤ (2 * 2 ^ 64 + 37) * 224_100 * 2 ^ 189 * q + 224_100 ^ 2 * 2 ^ 47 * 2 ^ 189 * q :=
          Nat.add_le_add h1 h2
      _ = ((2 * 2 ^ 64 + 37) * 224_100 + 224_100 ^ 2 * 2 ^ 47) * 2 ^ 189 * q := by ring
      _ ≤ 2 ^ 84 * 2 ^ 189 * q := h3
      _ = 2 ^ 273 * q := by rw [← pow_add]
  have hcan189 : (2 : ℝ≥0∞) ^ 189 * (2 : ℝ≥0∞)⁻¹ ^ 189 = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hcan273 : (2 : ℝ≥0∞) ^ 273 * (2 : ℝ≥0∞)⁻¹ ^ 273 = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hterm1 : ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 =
      (((2 * 2 ^ 64 + 37) * 2 ^ 189 * Q : ℕ) : ℝ≥0∞) / 2 ^ 509 := by
    simp only [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (509 : ℕ) = 189 + 320 from rfl, pow_add]
    calc ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320
        = ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 189 * (2 : ℝ≥0∞)⁻¹ ^ 189) *
            (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 := by rw [hcan189, mul_one]
      _ = ((2 * 2 ^ 64 + 37 : ℕ) : ℝ≥0∞) * 2 ^ 189 * (Q : ℝ≥0∞) *
            ((2 : ℝ≥0∞)⁻¹ ^ 189 * (2 : ℝ≥0∞)⁻¹ ^ 320) := by ring
  have hrhs : (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 236 = ((2 ^ 273 * q : ℕ) : ℝ≥0∞) / 2 ^ 509 := by
    simp only [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (509 : ℕ) = 273 + 236 from rfl, pow_add]
    calc (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 236
        = ((2 : ℝ≥0∞) ^ 273 * (2 : ℝ≥0∞)⁻¹ ^ 273) * (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 236 := by
          rw [hcan273, one_mul]
      _ = (2 : ℝ≥0∞) ^ 273 * (q : ℝ≥0∞) *
            ((2 : ℝ≥0∞)⁻¹ ^ 273 * (2 : ℝ≥0∞)⁻¹ ^ 236) := by ac_rfl
  rw [hterm1, hrhs, ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast hnat

/-- Both profiles of `Spec.scheme` have 236 bits of seed-recovery resistance under chosen-message
attacks in the counting mode `{.direct, .signer, .verifier}`, with no separate signing limit. -/
theorem seedRecoveryResistant (p : Profile) :
    SeedRecoveryResistant (scheme p) {.direct, .signer, .verifier} 236 := by
  intro q _ adversary
  by_cases hbig : 2 ^ 236 ≤ q
  · refine (prEvent_le_one _).trans (one_le_mul_inv_two_pow ?_)
    exact_mod_cast hbig
  have hbig : q < 2 ^ 236 := Nat.lt_of_not_ge hbig
  obtain ⟨hle, hzero⟩ := seedRecoveryAdvantage_le_plain (keygen_min_cost p) (sign_min_cost p)
    (by decide) adversary
  by_cases hKq : keygenCalls p.b ≤ q
  · let : Params := p.params
    have hD : digestBits = 160 := by cases p <;> rfl
    have hH : maxLayerHeight = 20 := by cases p <;> rfl
    have hW : chainLength = 16 := by cases p <;> rfl
    have hKcost : Rpm.Cost.keygenCost ≤ keygenCalls p.b := by cases p <;> decide +kernel
    have hScost : Rpm.Cost.signCost ≤ 17_180_024_328 := by cases p <;> decide +kernel
    set b₁ := q - keygenCalls p.b
    set b₂ := (q - keygenCalls p.b) / 76663
    set Q := Rpm.Cost.keygenCost + (b₁ + Rpm.Cost.signCost * b₂) + Rpm.Cost.keygenCost
    have hQ : Q ≤ 224_100 * q := by
      have hmul : 76663 * b₂ ≤ q - keygenCalls p.b := Nat.mul_div_le _ _
      have hs : Rpm.Cost.signCost * b₂ ≤ 224_098 * (q - keygenCalls p.b) := by
        calc Rpm.Cost.signCost * b₂
            ≤ 17_180_024_328 * b₂ := Nat.mul_le_mul_right b₂ hScost
          _ ≤ (224_098 * 76663) * b₂ := Nat.mul_le_mul_right b₂ (by decide)
          _ = 224_098 * (76663 * b₂) := by ring
          _ ≤ 224_098 * (q - keygenCalls p.b) := Nat.mul_le_mul_left 224_098 hmul
      have hs' : Rpm.Cost.signCost * b₂ ≤ 224_098 * q :=
        hs.trans (Nat.mul_le_mul_left 224_098 (Nat.sub_le _ _))
      omega
    have hstep1 := hle hKq
    have hstep2 := (encoding p).seedRecovery encPublicKey_injective
      (fun pk ↦ truncate (oneKeySeedAdversary adversary pk) b₁ b₂)
    have hstep3 := Rpm.plainSeedRecoveryGame_rpm_le hD hH hW
      ((encoding p).seedAdversary fun pk ↦ truncate (oneKeySeedAdversary adversary pk) b₁ b₂) b₁ b₂
      (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
        (translate_ownCalls _ _) (truncate_permutationCost _ _ _)))
      (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
        (translate_signingRequests _ _) (truncate_signingCost _ _ _)))
    exact (hstep1.trans hstep2).trans (hstep3.trans (seedRecovery_arith hbig hQ))
  · rw [hzero hKq]
    exact bot_le

end leanSphincs.Spec

end
