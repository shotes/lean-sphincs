module

public import Proof.Quantum.Selection.Qrom
public import Proof.Quantum.Sampling.Permutation

@[expose] public section

/-!
# The WOTS+C selection cutoff in the QRPM

A uniform permutation `σ` of a finite state space `S`. The scheme's table `hashOf σ` answers a short
`66`-byte input `x` (one padded block, capacity zero) by `out (σ (st x))`, with `st` injective on
those inputs and `out` hitting every output equally often (`F` states each). A state is bad when its
output is rejected; at most `2017` states in `2018` are (`badStates_mul_le`), within the uniform
rate `2047/2048` (`badStates_div_le`).

Distinct trials go to distinct states, so their outputs are drawn **without replacement**
(`Sampling`). Since the permutation also computes the messages, the trials are not independent of
the messages; two arguments avoid conditioning on a root computed from `σ`:

* **Static, union over messages** (`prob_not_wotsGood_le_messages`): every active key fails for some
  `n`-byte message with probability at most `keyBound · 2^160 · (2047/2048)^(2^19)`: `2^-177`
  automated, `2^-187` standard. No assumption beyond the one-block structure.
* **Exposure invariant** (`prob_agrees_not_keyGood_le`): after an exposure `(D, t)` (an injective
  partial table that the trials avoid), a key fails for a fixed message with probability at most
  `(|bad| / (N − |D|))^(2^19)` times that of the exposure. Over a partition of the permutations into
  exclusive exposures that fix every message (the transcripts of an adaptive computation),
  `prob_not_wotsGood_le_partition` bounds the bad permutations by `keyBound · (|bad| / (N − d))^(2^19)`
  with `d` the largest exposure: `2^-337` automated and `2^-347` standard once `2^18 d ≤ N`.
-/

open Finset ENNReal OracleComp OracleSpec

namespace leanSphincs.Quantum.Selection

section Generic

variable [Params] [ShakeTable]

open Concrete Security Sampling

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The states whose output is rejected. -/
def badStates (out : S → HashOutput) : Finset S :=
  univ.filter fun s => TargetSum.decodeOutput (out s) = none

/-- The states of a key's `2^19` trials for a message. -/
def trialStates (st : HashInput → S) (parameter : PublicParameter) (key : OtsKey)
    (message : HashInput) : Finset S :=
  (range selectionCutoff).image fun c => st (trial parameter key.1 key.2.1 key.2.2 message c)

omit [ShakeTable] in
/-- With `F` states per output, `|bad| = |rejecting| · F` and `|S| = 2^256 · F`. -/
theorem badStates_mul_le (out : S → HashOutput) (F : ℕ)
    (hfib : ∀ y, #(univ.filter fun s => out s = y) = F) :
    2018 * #(badStates out) ≤ 2017 * Fintype.card S := by
  have hbad : #(badStates out) = #rejecting * F := by
    rw [badStates, card_eq_sum_card_fiberwise (f := out) (t := rejecting)]
    · rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun y hy => ?_
      rw [← hfib y, filter_filter]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by rw [h]; exact (mem_filter.1 hy).2, h⟩
    · intro s hs
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩
  have hS : Fintype.card S = 2 ^ 256 * F := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := out) (t := univ) (fun _ _ => mem_univ _)]
    simp only [hfib, sum_const, card_univ, card_hashOutput, smul_eq_mul]
  rw [hbad, hS]
  have := card_rejecting_mul_le
  nlinarith

omit [ShakeTable] in
theorem badStates_div_le (out : S → HashOutput) (F : ℕ)
    (hfib : ∀ y, #(univ.filter fun s => out s = y) = F) [Nonempty S] :
    (#(badStates out) : ℝ≥0∞) / Fintype.card S ≤ 2047 / 2048 := by
  have h := div_le_div_of_nat (a := #(badStates out)) (b := Fintype.card S) (p := 2047) (q := 2048)
    Fintype.card_ne_zero (by norm_num) (by have := badStates_mul_le out F hfib; omega)
  exact_mod_cast h

section

variable (hashOf : Equiv.Perm S → QueryImpl HashSpec Id) (st : HashInput → S)
  (out : S → HashOutput)
  (hhash : ∀ σ x, Short.IsShort x → x.length = encLength → hashOf σ x = out (σ (st x)))
  (hst : ∀ x y, Short.IsShort x → Short.IsShort y → x.length = encLength → y.length = encLength →
    st x = st y → x = y)
  (parameter : PublicParameter)

include hst in
theorem card_trialStates (key : OtsKey) {message : HashInput} (hm : message.length = hashBytes) :
    #(trialStates st parameter key message) = selectionCutoff := by
  unfold trialStates
  rw [card_image_of_injOn, card_range]
  intro c hc c' hc' h
  exact trial_injOn_cutoff parameter _ _ _ _ (mem_range.1 hc) (mem_range.1 hc')
    (hst _ _ (trial_isShort parameter _ _ _ hm c) (trial_isShort parameter _ _ _ hm c')
      (trial_length parameter _ _ _ hm c) (trial_length parameter _ _ _ hm c') h)

include hhash in
/-- A key fails for a message exactly when the permutation sends all its trial states to bad states. -/
theorem not_keyGood_iff_trialStates (σ : Equiv.Perm S) (key : OtsKey) {message : HashInput}
    (hm : message.length = hashBytes) :
    ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 message ↔
      ∀ s ∈ trialStates st parameter key message, σ s ∈ badStates out := by
  rw [not_keyGood_iff]
  simp only [trialStates, mem_image, mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, badStates, mem_filter, mem_univ, true_and]
  refine forall₂_congr fun c _ => ?_
  rw [show Wots.encodingInput parameter key.1 key.2.1 key.2.2 message (BitVec.ofNat counterBits c) =
    trial parameter key.1 key.2.1 key.2.2 message c from rfl,
    hhash σ _ (trial_isShort parameter _ _ _ hm c) (trial_length parameter _ _ _ hm c)]

variable [SampleableType (Equiv.Perm S)]

include hhash hst in
/-- **One key, one message, no exposure.** -/
theorem prob_not_keyGood_perm_le (key : OtsKey) {message : HashInput}
    (hm : message.length = hashBytes) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 message] ≤
      ((#(badStates out) : ℝ≥0∞) / Fintype.card S) ^ selectionCutoff := by
  simp only [not_keyGood_iff_trialStates hashOf st out hhash parameter _ key hm]
  have h := prob_allIn_perm_le (trialStates st parameter key message) (badStates out)
  rwa [card_trialStates st hst parameter key hm] at h

include hhash hst in
/-- **Exposure invariant.** After an injective exposure `(D, t)` that the trials avoid, a key fails
for a fixed message with probability at most `(|bad| / (N − |D|))^(2^19)` times that of the
exposure. -/
theorem prob_agrees_not_keyGood_le (D : Finset S) (t : S → S) (ht : Set.InjOn t D) (key : OtsKey)
    {message : HashInput} (hm : message.length = hashBytes)
    (hD : ∀ c < selectionCutoff, st (trial parameter key.1 key.2.1 key.2.2 message c) ∉ D) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees D t σ ∧
        ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 message] ≤
      ((#(badStates out) : ℝ≥0∞) / (Fintype.card S - #D : ℕ)) ^ selectionCutoff *
        Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees D t σ] := by
  simp only [not_keyGood_iff_trialStates hashOf st out hhash parameter _ key hm]
  have hXD : Disjoint (trialStates st parameter key message) D := by
    refine disjoint_left.2 fun s hs => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    exact hD c (mem_range.1 hc)
  have h := prob_agrees_allIn_perm_le D t ht (trialStates st parameter key message) (badStates out) hXD
  rwa [card_trialStates st hst parameter key hm] at h

include hhash hst in
/-- **Static bound, union over messages.** Some active key fails for some `n`-byte message with
probability at most `keyBound · 2^160 · (|bad| / N)^(2^19)`. -/
theorem prob_exists_message_le :
    Pr{let σ ← $ᵗ Equiv.Perm S}[∃ key ∈ activeKeys, ∃ value ∈ (univ : Finset Digest),
        ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 (rootPayload value)] ≤
      ((keyBound * 2 ^ 160 : ℕ) : ℝ≥0∞) *
        ((#(badStates out) : ℝ≥0∞) / Fintype.card S) ^ selectionCutoff := by
  have hlen : ∀ value : Digest, (rootPayload value).length = hashBytes := fun value =>
    Short.bytes16_length value
  have hD : Fintype.card Digest = 2 ^ 160 := by
    rw [Fintype.card_bitVec, digestBits_eq]
  refine (prob_exists_le_sum _ _).trans ?_
  refine (sum_le_sum fun key _ => (prob_exists_le_sum _ _).trans
    (sum_le_sum fun value _ => prob_not_keyGood_perm_le hashOf st out hhash hst parameter key
      (hlen value))).trans ?_
  simp only [sum_const, card_univ, hD, nsmul_eq_mul]
  rw [← mul_assoc]
  gcongr
  push_cast
  gcongr
  exact_mod_cast card_activeKeys_le

include hhash hst in
/-- **The QRPM selection cutoff, static.** For every public parameter and seed, a uniform permutation
is bad with probability at most `keyBound · 2^160 · (|bad| / N)^(2^19)`. -/
theorem prob_not_wotsGood_le_messages (seed : MasterSeed) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤
      ((keyBound * 2 ^ 160 : ℕ) : ℝ≥0∞) *
        ((#(badStates out) : ℝ≥0∞) / Fintype.card S) ^ selectionCutoff := by
  refine (prob_mono_uniform fun σ hσ => ?_).trans (prob_exists_message_le hashOf st out hhash hst parameter)
  rw [wotsGood_iff] at hσ
  simp only [not_forall] at hσ
  obtain ⟨key, hkey, hbad⟩ := hσ
  obtain ⟨value, hv⟩ := keyMessageValue_eq_rootPayload (hashOf σ) parameter seed key
  exact ⟨key, hkey, value, mem_univ _, hv ▸ hbad⟩

include hhash hst in
/-- **Exposure invariant over a partition.** Exclusive exposures `(D j, t j)`, `j ∈ J` (the
transcripts of an adaptive computation), each fixing the message `msg j key` of every active key and
avoided by its trials: some exposure holds with a failing key with probability at most
`keyBound · (|bad| / (N − d))^(2^19)`, `d` bounding the exposures. -/
theorem prob_partition_le {ι : Type} [DecidableEq ι] (J : Finset ι) (D : ι → Finset S)
    (t : ι → S → S) (ht : ∀ j ∈ J, Set.InjOn (t j) (D j)) (msg : ι → OtsKey → HashInput)
    (hmsg : ∀ j ∈ J, ∀ key ∈ activeKeys, (msg j key).length = hashBytes)
    (hD : ∀ j ∈ J, ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      st (trial parameter key.1 key.2.1 key.2.2 (msg j key) c) ∉ D j)
    (hexcl : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ σ, Agrees (D i) (t i) σ → ¬Agrees (D j) (t j) σ)
    (d : ℕ) (hd : ∀ j ∈ J, #(D j) ≤ d) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[∃ j ∈ J, Agrees (D j) (t j) σ ∧ ∃ key ∈ activeKeys,
        ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 (msg j key)] ≤
      (keyBound : ℝ≥0∞) * ((#(badStates out) : ℝ≥0∞) / (Fintype.card S - d : ℕ)) ^ selectionCutoff := by
  set r : ℝ≥0∞ := ((#(badStates out) : ℝ≥0∞) / (Fintype.card S - d : ℕ)) ^ selectionCutoff
  have hstep : ∀ j ∈ J, ∀ key ∈ activeKeys,
      Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees (D j) (t j) σ ∧
        ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 (msg j key)] ≤
        r * Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees (D j) (t j) σ] := by
    intro j hj key hkey
    refine (prob_agrees_not_keyGood_le hashOf st out hhash hst parameter (D j) (t j) (ht j hj) key
      (hmsg j hj key hkey) (hD j hj key hkey)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le
      (ENNReal.div_le_div_left (Nat.cast_le.2 (Nat.sub_le_sub_left (hd j hj) _)) _) _) zero_le
  calc Pr{let σ ← $ᵗ Equiv.Perm S}[∃ j ∈ J, Agrees (D j) (t j) σ ∧ ∃ key ∈ activeKeys,
        ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 (msg j key)]
      ≤ ∑ j ∈ J, ∑ key ∈ activeKeys, Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees (D j) (t j) σ ∧
          ¬KeyGood (hashOf σ) parameter key.1 key.2.1 key.2.2 (msg j key)] := by
        refine (prob_exists_le_sum _ _).trans (sum_le_sum fun j _ => ?_)
        refine le_trans (prob_mono_uniform fun σ hσ => ?_) (prob_exists_le_sum _ _)
        obtain ⟨ha, key, hkey, hbad⟩ := hσ
        exact ⟨key, hkey, ha, hbad⟩
    _ ≤ ∑ j ∈ J, ∑ _key ∈ activeKeys, r * Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees (D j) (t j) σ] :=
        sum_le_sum fun j hj => sum_le_sum fun key hkey => hstep j hj key hkey
    _ = (#activeKeys : ℝ≥0∞) * r * ∑ j ∈ J, Pr{let σ ← $ᵗ Equiv.Perm S}[Agrees (D j) (t j) σ] := by
        simp only [sum_const, nsmul_eq_mul, mul_sum, mul_assoc]
    _ ≤ (#activeKeys : ℝ≥0∞) * r * 1 := by
        gcongr
        exact sum_prob_le_one J (fun j σ => Agrees (D j) (t j) σ) hexcl
    _ ≤ (keyBound : ℝ≥0∞) * r := by
        rw [mul_one]
        gcongr
        exact_mod_cast card_activeKeys_le

include hhash hst in
/-- **The QRPM selection cutoff under an exposure partition.** If every permutation satisfies one
of exclusive exposures, each of which fixes what every active key signs, then a uniform permutation is
bad with probability at most `keyBound · (|bad| / (N − d))^(2^19)`. -/
theorem prob_not_wotsGood_le_partition (seed : MasterSeed) {ι : Type} [DecidableEq ι]
    (J : Finset ι) (D : ι → Finset S) (t : ι → S → S) (ht : ∀ j ∈ J, Set.InjOn (t j) (D j))
    (msg : ι → OtsKey → HashInput)
    (hmsg : ∀ j ∈ J, ∀ key ∈ activeKeys, (msg j key).length = hashBytes)
    (hcover : ∀ σ, ∃ j ∈ J, Agrees (D j) (t j) σ)
    (hfix : ∀ j ∈ J, ∀ σ, Agrees (D j) (t j) σ → ∀ key ∈ activeKeys,
      SignatureWitness.keyMessageValue (hashOf σ) parameter seed key = msg j key)
    (hD : ∀ j ∈ J, ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      st (trial parameter key.1 key.2.1 key.2.2 (msg j key) c) ∉ D j)
    (hexcl : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ σ, Agrees (D i) (t i) σ → ¬Agrees (D j) (t j) σ)
    (d : ℕ) (hd : ∀ j ∈ J, #(D j) ≤ d) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤
      (keyBound : ℝ≥0∞) * ((#(badStates out) : ℝ≥0∞) / (Fintype.card S - d : ℕ)) ^ selectionCutoff := by
  refine (prob_mono_uniform fun σ hσ => ?_).trans
    (prob_partition_le hashOf st out hhash hst parameter J D t ht msg hmsg hD hexcl d hd)
  rw [wotsGood_iff] at hσ
  simp only [not_forall] at hσ
  obtain ⟨key, hkey, hbad⟩ := hσ
  obtain ⟨j, hj, ha⟩ := hcover σ
  exact ⟨j, hj, ha, key, hkey, by rwa [← hfix j hj σ ha key hkey]⟩

end

end Generic

/-! ### The two keys of `Statements/Security.lean` -/

section Profiles

open Concrete Security Sampling

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] [SampleableType (Equiv.Perm S)]

omit [SampleableType (Equiv.Perm S)] in
theorem rate_pow_le [Params] (out : S → HashOutput) (F : ℕ)
    (hfib : ∀ y, #(univ.filter fun s => out s = y) = F) :
    ((#(badStates out) : ℝ≥0∞) / Fintype.card S) ^ selectionCutoff ≤
      ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) :=
  pow_le_pow_left₀ zero_le (badStates_div_le out F hfib) _

omit [SampleableType (Equiv.Perm S)] in
theorem exposed_rate_pow_le [Params] (out : S → HashOutput) (F : ℕ)
    (hfib : ∀ y, #(univ.filter fun s => out s = y) = F) (d : ℕ)
    (hd : 2 ^ 18 * d ≤ Fintype.card S) :
    ((#(badStates out) : ℝ≥0∞) / (Fintype.card S - d : ℕ)) ^ selectionCutoff ≤
      ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) :=
  pow_le_pow_left₀ zero_le (exposed_rate_le Fintype.card_pos (badStates_mul_le out F hfib) hd) _

section Automated

attribute [local instance] automatedUsersKey

variable [ShakeTable]

/-- The automated key, static: a uniform permutation is bad with probability at most `2^-177`. -/
theorem prob_not_wotsGood_automated_messages (hashOf : Equiv.Perm S → QueryImpl HashSpec Id)
    (st : HashInput → S) (out : S → HashOutput)
    (hhash : ∀ σ x, Short.IsShort x → x.length = encLength → hashOf σ x = out (σ (st x)))
    (hst : ∀ x y, Short.IsShort x → Short.IsShort y → x.length = encLength → y.length = encLength →
      st x = st y → x = y)
    (F : ℕ) (hfib : ∀ y, #(univ.filter fun s => out s = y) = F)
    (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤ ((2 : ℝ≥0∞) ^ 177)⁻¹ :=
  (prob_not_wotsGood_le_messages hashOf st out hhash hst parameter seed).trans
    ((mul_le_mul_of_nonneg_left (rate_pow_le out F hfib) zero_le).trans automated_messages_bound)

/-- The automated key under an exposure partition with exposures of at most `d` states,
`2^18 d ≤ N`: a uniform permutation is bad with probability at most `2^-337`. -/
theorem prob_not_wotsGood_automated_partition (hashOf : Equiv.Perm S → QueryImpl HashSpec Id)
    (st : HashInput → S) (out : S → HashOutput)
    (hhash : ∀ σ x, Short.IsShort x → x.length = encLength → hashOf σ x = out (σ (st x)))
    (hst : ∀ x y, Short.IsShort x → Short.IsShort y → x.length = encLength → y.length = encLength →
      st x = st y → x = y)
    (F : ℕ) (hfib : ∀ y, #(univ.filter fun s => out s = y) = F)
    (parameter : PublicParameter) (seed : MasterSeed) {ι : Type} [DecidableEq ι]
    (J : Finset ι) (D : ι → Finset S) (t : ι → S → S) (ht : ∀ j ∈ J, Set.InjOn (t j) (D j))
    (msg : ι → OtsKey → HashInput)
    (hmsg : ∀ j ∈ J, ∀ key ∈ activeKeys, (msg j key).length = hashBytes)
    (hcover : ∀ σ, ∃ j ∈ J, Agrees (D j) (t j) σ)
    (hfix : ∀ j ∈ J, ∀ σ, Agrees (D j) (t j) σ → ∀ key ∈ activeKeys,
      SignatureWitness.keyMessageValue (hashOf σ) parameter seed key = msg j key)
    (hD : ∀ j ∈ J, ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      st (trial parameter key.1 key.2.1 key.2.2 (msg j key) c) ∉ D j)
    (hexcl : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ σ, Agrees (D i) (t i) σ → ¬Agrees (D j) (t j) σ)
    (d : ℕ) (hd : ∀ j ∈ J, #(D j) ≤ d) (hdN : 2 ^ 18 * d ≤ Fintype.card S) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤ ((2 : ℝ≥0∞) ^ 337)⁻¹ :=
  (prob_not_wotsGood_le_partition hashOf st out hhash hst parameter seed J D t ht msg hmsg hcover
    hfix hD hexcl d hd).trans
    ((mul_le_mul_of_nonneg_left (exposed_rate_pow_le out F hfib d hdN) zero_le).trans
      automated_bound)

end Automated

section Standard

attribute [local instance] standardUsersKey

variable [ShakeTable]

/-- The standard key, static: a uniform permutation is bad with probability at most `2^-187`. -/
theorem prob_not_wotsGood_standard_messages (hashOf : Equiv.Perm S → QueryImpl HashSpec Id)
    (st : HashInput → S) (out : S → HashOutput)
    (hhash : ∀ σ x, Short.IsShort x → x.length = encLength → hashOf σ x = out (σ (st x)))
    (hst : ∀ x y, Short.IsShort x → Short.IsShort y → x.length = encLength → y.length = encLength →
      st x = st y → x = y)
    (F : ℕ) (hfib : ∀ y, #(univ.filter fun s => out s = y) = F)
    (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤ ((2 : ℝ≥0∞) ^ 187)⁻¹ :=
  (prob_not_wotsGood_le_messages hashOf st out hhash hst parameter seed).trans
    ((mul_le_mul_of_nonneg_left (rate_pow_le out F hfib) zero_le).trans standard_messages_bound)

/-- The standard key under an exposure partition with exposures of at most `d` states,
`2^18 d ≤ N`: a uniform permutation is bad with probability at most `2^-347`. -/
theorem prob_not_wotsGood_standard_partition (hashOf : Equiv.Perm S → QueryImpl HashSpec Id)
    (st : HashInput → S) (out : S → HashOutput)
    (hhash : ∀ σ x, Short.IsShort x → x.length = encLength → hashOf σ x = out (σ (st x)))
    (hst : ∀ x y, Short.IsShort x → Short.IsShort y → x.length = encLength → y.length = encLength →
      st x = st y → x = y)
    (F : ℕ) (hfib : ∀ y, #(univ.filter fun s => out s = y) = F)
    (parameter : PublicParameter) (seed : MasterSeed) {ι : Type} [DecidableEq ι]
    (J : Finset ι) (D : ι → Finset S) (t : ι → S → S) (ht : ∀ j ∈ J, Set.InjOn (t j) (D j))
    (msg : ι → OtsKey → HashInput)
    (hmsg : ∀ j ∈ J, ∀ key ∈ activeKeys, (msg j key).length = hashBytes)
    (hcover : ∀ σ, ∃ j ∈ J, Agrees (D j) (t j) σ)
    (hfix : ∀ j ∈ J, ∀ σ, Agrees (D j) (t j) σ → ∀ key ∈ activeKeys,
      SignatureWitness.keyMessageValue (hashOf σ) parameter seed key = msg j key)
    (hD : ∀ j ∈ J, ∀ key ∈ activeKeys, ∀ c < selectionCutoff,
      st (trial parameter key.1 key.2.1 key.2.2 (msg j key) c) ∉ D j)
    (hexcl : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ σ, Agrees (D i) (t i) σ → ¬Agrees (D j) (t j) σ)
    (d : ℕ) (hd : ∀ j ∈ J, #(D j) ≤ d) (hdN : 2 ^ 18 * d ≤ Fintype.card S) :
    Pr{let σ ← $ᵗ Equiv.Perm S}[¬WotsGood (hashOf σ) parameter seed] ≤ ((2 : ℝ≥0∞) ^ 347)⁻¹ :=
  (prob_not_wotsGood_le_partition hashOf st out hhash hst parameter seed J D t ht msg hmsg hcover
    hfix hD hexcl d hd).trans
    ((mul_le_mul_of_nonneg_left (exposed_rate_pow_le out F hfib d hdN) zero_le).trans
      standard_bound)

end Standard

end Profiles

end leanSphincs.Quantum.Selection
