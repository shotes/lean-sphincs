module

public import Proof.Quantum.StaticWave.WotsCost
public import Proof.Quantum.StaticWave.WotsBound

@[expose] public section

/-!
# The WOTS+C cutoff in the QRPM, exposed along the honest structural computation

The coarse QRPM estimate (`prob_bad_qrpm`) charges every one of the `2^160` digests a key might
sign, because the permutation also computes what the key signs. Here the computation itself is
exposed instead: what a key signs is the result of the adaptive forward program `keyProg` (the
honest sponge calls of the derivations below the key), and

* along the program, by the exposure invariant (`prob_fail_le`), the key's `2^19` trials, fresh
  states outside everything the program queried, all land in the at most `2017/2018` rejected
  states with probability at most `(|bad| / (N − n))^(2^19) ≤ (2047/2048)^(2^19)`, `n ≤ 2^40` the
  queries of the program (`exposed_rate_pow_le`, since `2^18 · 2^40 ≤ N`);
* the trials can only meet a query if some answer of the program has zero capacity
  (`safe_keyProg`), which happens with probability at most `n 2^1088 / (N − n)` (`prob_hit_le`).

No independence of what a key signs from the permutation is assumed. A union over the active keys
(`prob_not_wotsGood_exposed`), with `n ≤ 2^40` for both keys (`keyMessageCost_automated`,
`keyMessageCost_standard`) and fewer than `2^31` keys, gives `W₀ + 2^-440` with `W₀ = 2^-337` for
the automated key and `W₀ = 2^-347` for the standard key (`prob_bad_qrpm_exposed`), at every
private material `P, T` of `Qrpm.privateWin`: the charged loss `qrpmWotsLoss`
(`qrpmWotsBad_le_exposed`).
-/

open OracleComp OracleSpec Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave.Wots

open leanSphincs.Quantum.Selection leanSphincs.Quantum.Sampling leanSphincs.Concrete
  leanSphincs.Security leanSphincs.Rpm.Cost leanSphincs.Model QuantumBridge

theorem card_keccakState : Fintype.card KeccakState = 2 ^ 1600 :=
  (Fintype.card_congr Lanes.stateEquiv).trans Transfer.card_kState

section Generic

variable [Params] [ShakeTable] [SampleableType (Equiv.Perm KeccakState)]

/-- The without-replacement rate after `d` exposed states. -/
noncomputable def rate (d : ℕ) : ℝ≥0∞ :=
  ((#(badStates readState) : ℝ≥0∞) / (Fintype.card KeccakState - d : ℕ)) ^ selectionCutoff

omit [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem rate_mono : Monotone rate := fun d d' h ↦
  pow_le_pow_left₀ zero_le (ENNReal.div_le_div_left (by exact_mod_cast Nat.sub_le_sub_left h _) _) _

omit [ShakeTable] in
theorem prob_agrees_empty (P : Equiv.Perm KeccakState → Prop) :
    Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[Agrees (∅ : Finset KeccakState) id σ ∧ P σ] =
      Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[P σ] :=
  prob_congr_perm fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ hu ↦ absurd hu (notMem_empty _), h⟩⟩

omit [ShakeTable] in
theorem prob_agrees_empty_one :
    Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[Agrees (∅ : Finset KeccakState) id σ] = 1 :=
  (SampleableType.prEvent_uniformSample_eq_one_iff _).2 fun _ _ hu ↦ absurd hu (notMem_empty _)

/-- **One key, exposed along its derivation.** -/
theorem prob_not_keyGood_exposed (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey)
    (n : ℕ) (hn : keyMessageCost key.1 ≤ n) :
    Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[¬KeyGood (Spec.keccakOf σ) parameter key.1 key.2.1
        key.2.2 (SignatureWitness.keyMessageValue (Spec.keccakOf σ) parameter seed key)] ≤
      rate n + Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[∃ s ∈ queried σ (keyProg parameter seed key),
        ZeroCapacity (σ s)] := by
  set c := keyProg parameter seed key
  let Fail : HashInput → Equiv.Perm KeccakState → Prop := fun a σ ↦
    ¬KeyGood (Spec.keccakOf σ) parameter key.1 key.2.1 key.2.2 a
  let Avoid : HashInput → Finset KeccakState → Prop := fun a Q ↦
    a.length = hashBytes ∧ ∀ i < selectionCutoff, absorbOne (trial parameter key.1 key.2.1 key.2.2 a i) ∉ Q
  have hleaf : ∀ (a : HashInput) (D : Finset KeccakState) (t : KeccakState → KeccakState),
      Set.InjOn t D → Avoid a D →
      Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[Agrees D t σ ∧ Fail a σ] ≤
        rate #D * Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[Agrees D t σ] :=
    fun a D t ht ha ↦ prob_agrees_not_keyGood_le Spec.keccakOf absorbOne readState keccak_trial
      keccak_trial_inj parameter D t ht key ha.1 ha.2
  have hm : ∀ g : KeccakState → KeccakState, (∀ s ∈ (∅ : Finset KeccakState), g s = id s) →
      #((∅ : Finset KeccakState) ∪ queried g c) ≤ n := fun g _ ↦ by
    rw [empty_union]
    exact (qcount_keyProg parameter seed key g).trans hn
  have hfail := prob_fail_le Fail Avoid rate rate_mono hleaf c ∅ id (by simp) n hm
  rw [prob_agrees_empty, prob_agrees_empty_one, mul_one] at hfail
  refine le_trans (prob_mono_perm fun σ h ↦ ?_) ((prob_or_le_perm _ _).trans (add_le_add hfail le_rfl))
  rw [← run_keyProg] at h
  by_cases hav : Avoid (run σ c) (∅ ∪ queried σ c)
  · exact Or.inl ⟨h, hav⟩
  · refine Or.inr ?_
    by_contra hz
    simp only [not_exists, not_and] at hz
    apply hav
    refine ⟨by rw [run_keyProg]; exact keyMessageValue_length _ _ _ _, fun i _ hi ↦ ?_⟩
    rw [empty_union] at hi
    refine safe_keyProg parameter seed key σ (fun s hs ↦ hz s hs) _ hi ?_
    rw [run_keyProg]
    exact trialState_absorbOne _ _ _ _ (keyMessageValue_length _ _ _ _) _

/-- The zero-capacity hits of one derivation, for `n` queries. -/
theorem prob_hit_keyProg_le (parameter : PublicParameter) (seed : MasterSeed) (key : OtsKey)
    (n : ℕ) (hn : keyMessageCost key.1 ≤ n) :
    ((Fintype.card KeccakState - n : ℕ) : ℝ≥0∞) *
        Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[∃ s ∈ queried σ (keyProg parameter seed key),
          ZeroCapacity (σ s)] ≤ ((n * 2 ^ 1088 : ℕ) : ℝ≥0∞) := by
  have h := prob_hit_le ZeroCapacity (2 ^ 1088) card_filter_zeroCapacity_le
    (keyProg parameter seed key) ∅ id (by simp) (by simp) n fun g _ ↦ by
      rw [empty_union, card_empty, zero_add]
      exact (qcount_keyProg parameter seed key g).trans hn
  rwa [prob_agrees_empty, prob_agrees_empty_one, mul_one, card_empty, zero_add] at h

/-- **The exposed QRPM cutoff, union over the active keys**, for `n` bounding the queries of every
derivation: `keyBound · ((|bad| / (N − n))^(2^19) + n 2^1088 / (N − n))`. -/
theorem prob_not_wotsGood_exposed (parameter : PublicParameter) (seed : MasterSeed) (n : ℕ)
    (hn : ∀ lay, keyMessageCost lay ≤ n) (hnN : n < Fintype.card KeccakState) :
    Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[¬WotsGood (Spec.keccakOf σ) parameter seed] ≤
      (keyBound : ℝ≥0∞) * (rate n +
        ((n * 2 ^ 1088 : ℕ) : ℝ≥0∞) / (Fintype.card KeccakState - n : ℕ)) := by
  have hhit : ∀ key : OtsKey,
      Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[∃ s ∈ queried σ (keyProg parameter seed key),
        ZeroCapacity (σ s)] ≤
        ((n * 2 ^ 1088 : ℕ) : ℝ≥0∞) / (Fintype.card KeccakState - n : ℕ) := fun key ↦ by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (by omega : Fintype.card KeccakState - n ≠ 0)))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
    exact prob_hit_keyProg_le parameter seed key n (hn _)
  refine (prob_mono_perm fun σ hσ ↦ ?_).trans ((prob_exists_le_sum activeKeys
    (fun key σ ↦ ¬KeyGood (Spec.keccakOf σ) parameter key.1 key.2.1 key.2.2
      (SignatureWitness.keyMessageValue (Spec.keccakOf σ) parameter seed key))).trans ?_)
  · rw [wotsGood_iff] at hσ
    simp only [not_forall, exists_prop] at hσ
    exact hσ
  · refine (sum_le_sum fun key _ ↦ (prob_not_keyGood_exposed parameter seed key n (hn _)).trans
      (add_le_add le_rfl (hhit key))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast leanSphincs.Quantum.Selection.card_activeKeys_le) le_rfl

/-! ### Numbers -/

omit [Params] [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem sub_ge_aux (a b : ℕ) : 2 ^ (a + b) ≤ 2 ^ (a + b + 1) - 2 ^ a := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : 2 ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  have h3 : 2 ^ (a + b + 1) = 2 ^ (a + b) * 2 := pow_succ 2 (a + b)
  have h4 : 2 ^ a ≤ 2 ^ a * 2 ^ b := Nat.le_mul_of_pos_right _ h1
  omega

omit [Params] [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem lt_aux (a b : ℕ) : 2 ^ a < 2 ^ (a + b + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

omit [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem card_sub_ge : 2 ^ 1599 ≤ Fintype.card KeccakState - 2 ^ 40 := by
  rw [card_keccakState, show (1600 : ℕ) = 40 + 1559 + 1 from rfl,
    show (1599 : ℕ) = 40 + 1559 from rfl]
  exact sub_ge_aux 40 1559

omit [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem exposed_le : 2 ^ 18 * 2 ^ 40 ≤ Fintype.card KeccakState := by
  rw [card_keccakState, ← pow_add, show (1600 : ℕ) = 18 + 40 + 1541 + 1 from rfl]
  exact (lt_aux (18 + 40) 1541).le

omit [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
theorem two_pow_div_two_pow (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a / 2 ^ (a + b) = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  rw [pow_add, ← one_div, ← ENNReal.mul_div_mul_left 1 (2 ^ b) (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), mul_one]

omit [ShakeTable] [SampleableType (Equiv.Perm KeccakState)] in
/-- The zero-capacity term of `2^31` keys with `2^40` queries each:
`2^31 · 2^40 · 2^1088 / (2^1600 − 2^40) ≤ 2^-440`. -/
theorem hit_le (hk : keyBound ≤ 2 ^ 31) :
    (keyBound : ℝ≥0∞) * (((2 ^ 40 * 2 ^ 1088 : ℕ) : ℝ≥0∞) /
      (Fintype.card KeccakState - 2 ^ 40 : ℕ)) ≤ ((2 : ℝ≥0∞) ^ 440)⁻¹ := by
  have hden : (2 : ℝ≥0∞) ^ 1599 ≤ ((Fintype.card KeccakState - 2 ^ 40 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_sub_ge
  have hk' : (keyBound : ℝ≥0∞) ≤ 2 ^ 31 := by exact_mod_cast hk
  calc (keyBound : ℝ≥0∞) * (((2 ^ 40 * 2 ^ 1088 : ℕ) : ℝ≥0∞) /
        (Fintype.card KeccakState - 2 ^ 40 : ℕ))
      ≤ 2 ^ 31 * ((2 : ℝ≥0∞) ^ 1128 / 2 ^ 1599) := by
        refine mul_le_mul' hk' (ENNReal.div_le_div (le_of_eq ?_) hden)
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    _ = (2 : ℝ≥0∞) ^ 1159 / 2 ^ (1159 + 440) := by
        rw [← mul_div_assoc, ← pow_add]
    _ = ((2 : ℝ≥0∞) ^ 440)⁻¹ := two_pow_div_two_pow 1159 440

/-- The exposed estimate with `2^40` queries per derivation and at most `2^31` keys. -/
theorem prob_not_wotsGood_exposed_le (parameter : PublicParameter) (seed : MasterSeed)
    (hn : ∀ lay, keyMessageCost lay ≤ 2 ^ 40) (hk : keyBound ≤ 2 ^ 31) {L : ℝ≥0∞}
    (hL : (keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) ≤ L) :
    Pr{let σ ← $ᵗ Equiv.Perm KeccakState}[¬WotsGood (Spec.keccakOf σ) parameter seed] ≤
      L + ((2 : ℝ≥0∞) ^ 440)⁻¹ := by
  have hnN : 2 ^ 40 < Fintype.card KeccakState := by
    rw [card_keccakState, show (1600 : ℕ) = 40 + 1559 + 1 from rfl]
    exact lt_aux 40 1559
  refine (prob_not_wotsGood_exposed parameter seed (2 ^ 40) hn hnN).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_mul' le_rfl ?_).trans hL) (hit_le hk)
  exact exposed_rate_pow_le readState (2 ^ 1344) card_readState_fiber (2 ^ 40) exposed_le

end Generic

/-! ### The two keys, at the private material of `Qrpm.privateWin` -/

theorem keyMessageCost_automated :
    ∀ lay : @Layer automatedUsersKey, @keyMessageCost automatedUsersKey lay ≤ 2 ^ 40 := by
  decide

theorem keyMessageCost_standard :
    ∀ lay : @Layer standardUsersKey, @keyMessageCost standardUsersKey lay ≤ 2 ^ 40 := by
  decide

open Spec Private in
/-- **The exposed QRPM WOTS+C cutoff at the private material**, for every `P, T`: what each key
signs is computed by the one permutation itself, along its honest derivation. -/
theorem prob_bad_qrpm_exposed (p : Profile) (P : Word) (T : Table) :
    Pr{let π ← uniformPermutation}[Bad p (Qrpm.publicH π) P T] ≤ qrpmWotsLoss p := by
  let _ := SampleableType.ofFintype (Equiv.Perm KeccakState)
  cases p
  · let _ := Profile.standard.params
    let _ : ShakeTable := ⟨shakeTable P T⟩
    simp only [Bad, keccakTable_qrpm]
    exact prob_not_wotsGood_exposed_le _ _ keyMessageCost_standard
      (by rw [keyBound_standard]; norm_num) standard_bound
  · let _ := Profile.automated.params
    let _ : ShakeTable := ⟨shakeTable P T⟩
    simp only [Bad, keccakTable_qrpm]
    exact prob_not_wotsGood_exposed_le _ _ keyMessageCost_automated
      (by rw [keyBound_automated]; norm_num) automated_bound

open Spec Private in
theorem qrpm_avg_bad_le_exposed (p : Profile) (P : Word) (T : Table) :
    avg (fun π : Qrpm.Permutation ↦ flag (Bad p (Qrpm.publicH π) P T)) ≤ qrpmWotsLoss p := by
  let _ := SampleableType.ofFintype Qrpm.Permutation
  rw [avg_flag_eq_prob]
  exact prob_bad_qrpm_exposed p P T

/-- **The QRPM WOTS+C failure of the private material**, exposed along the honest derivations:
the charged loss `W₀ + 2^-440`. -/
theorem qrpmWotsBad_le_exposed (p : Spec.Profile) : qrpmWotsBad p ≤ qrpmWotsLoss p :=
  avg_le fun P ↦ avg_le fun T ↦ qrpm_avg_bad_le_exposed p P T

end leanSphincs.QuantumGame.StaticWave.Wots

end
