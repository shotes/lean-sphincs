module

public import Proof.MultiUser.Reduction.Event
public import Proof.MultiUser.Reduction.LazyHash

@[expose] public section

/-!
# The potential of the collisions with signed encodings

A WOTS+C key signs the first valid encoding of its message. The event `EncColl` is a collision with
it: the encoding with another counter has the same first `n` bytes, or the random oracle gave an
answer with these first `n` bytes to an input with the user's parameter at the address of the
encodings of the key, with a payload of `n + 4` bytes.

The potential is a sum over the keys of all users (`encPot`). For a key whose first valid encoding is
revealed it is the indicator of its collision (`KeyColl`). For any other key it is a deposit
(`deposit`): the share of the valid hash values that the random oracle already gave under the
address of its encodings. When the counter of the key is searched, its first valid encoding is
uniform among the valid hash values, so it meets one of these answers with the probability of the
deposit (`Reduction/EncSearch.lean`).

The potential depends on the revealed encodings and on the random oracle at the inputs of encodings
only (`encPot_congr`), and such an input is not a call of the message digest
(`encPot_of_mem_lazyHash_digest`). A fresh answer of the random oracle is under the address of the
encodings of one key of every user with the parameter of the input, so it raises the potential by at
most `sharing pk / 2^160` on average (`average_encPot_cacheQuery_le`); so does a hash call
(`expectedValue_encPot_lazyHash_le`), given that a revealed encoding input belongs to a searched
key.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security leanSphincs.MultiUser.Cover leanSphincs.MultiUser.Sim
  leanSphincs.MultiUser.RandomOracleModel leanSphincs.MultiUser.Hidden

variable [Params] {N : ℕ}

/-! ## The first valid encoding -/

variable {known known' : ∀ c : Coord N, Option (Val c)} {u : Fin N} {key : KeyAt}

theorem ofNat_toNat_counter (c : Counter) : BitVec.ofNat counterBits c.toNat = c := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A key has one first valid encoding. -/
theorem FirstValid.unique {c c' : Counter} {d d' : Digest} (h : FirstValid known u key c d)
    (h' : FirstValid known u key c' d') : c = c' ∧ d = d' := by
  have hlt : ∀ {a a' : Counter} {e e' : Digest}, FirstValid known u key a e →
      FirstValid known u key a' e' → ¬ a.toNat < a'.toNat := by
    intro a a' e e' ha ha' hlt
    obtain ⟨e'', hk, hinv⟩ := ha'.2.2 a.toNat hlt
    rw [ofNat_toNat_counter, ha.1] at hk
    rw [Option.some.inj hk] at ha
    exact hinv ha.2.1
  have hc : c = c' := BitVec.eq_of_toNat_eq (by
    have h1 := hlt h h'
    have h2 := hlt h' h
    omega)
  subst hc
  exact ⟨rfl, Option.some.inj (h.1.symm.trans h'.1)⟩

/-- The first valid encoding of a key depends on the revealed encodings of the key only. -/
theorem firstValid_congr (hk : ∀ c, encLo known' u key c = encLo known u key c) (c : Counter)
    (d : Digest) : FirstValid known' u key c d ↔ FirstValid known u key c d := by
  unfold FirstValid
  simp only [hk]

theorem FirstValid.mono {c : Counter} {d : Digest} (h : FirstValid known u key c d)
    (hle : KnownLE known known') : FirstValid known' u key c d :=
  ⟨hle _ _ h.1, h.2.1, fun k hk => by
    obtain ⟨d', hd', hv⟩ := h.2.2 k hk
    exact ⟨d', hle _ _ hd', hv⟩⟩

/-- **The search of the counter of a key is over**: its first valid encoding is revealed, or all
its encodings are revealed and none is valid. -/
def Searched (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt) : Prop :=
  (∃ c d, FirstValid known u key c d) ∨
    ∀ k < 2 ^ counterBits, ∃ d' : Digest,
      encLo known u key (BitVec.ofNat counterBits k) = some d' ∧ ¬ validLo d'

theorem Searched.mono (h : Searched known u key) (hle : KnownLE known known') :
    Searched known' u key := by
  rcases h with ⟨c, d, hfv⟩ | hall
  · exact Or.inl ⟨c, d, hfv.mono hle⟩
  · refine Or.inr fun k hk => ?_
    obtain ⟨d', hd', hv⟩ := hall k hk
    exact ⟨d', hle _ _ hd', hv⟩

theorem searched_congr (hk : ∀ c, encLo known' u key c = encLo known u key c) :
    Searched known' u key ↔ Searched known u key := by
  unfold Searched
  simp only [firstValid_congr hk, hk]

/-! ## Revealing an encoding -/

theorem encLo_update_self (known : ∀ c : Coord N, Option (Val c)) (u : Fin N) (key : KeyAt)
    (c : Counter) (v : Digest) :
    encLo (Function.update known (encC u key c) (some v)) u key c = some v :=
  Function.update_self _ _ _

theorem encLo_update_of_ne (known : ∀ c : Coord N, Option (Val c)) {u u' : Fin N}
    {key key' : KeyAt} {c c' : Counter} (h : ¬ (u' = u ∧ key' = key ∧ c' = c)) (v : Digest) :
    encLo (Function.update known (encC u key c) (some v)) u' key' c' = encLo known u' key' c' :=
  Function.update_of_ne (fun he => h (encC_inj he)) _ _

theorem knownLE_update_none {c : Coord N} (hc : known c = none) (v : Val c) :
    KnownLE known (Function.update known c (some v)) := by
  intro c' r hc'
  have hne : c' ≠ c := fun h => by
    subst h
    rw [hc] at hc'
    exact absurd hc' (by simp)
  rw [Function.update_of_ne hne]
  exact hc'

/-! ## The potential of a key -/

/-- The address of the encodings of a key is in range. -/
theorem encAddr_inRange (key : KeyAt) : (encAddr key).InRange :=
  Ix.inRange (i := .inl (.enc key 0)) rfl

/-- Different keys have different addresses of their encodings. -/
theorem encAddr_injective {key key' : KeyAt}
    (h : hashDomainFields (encAddr key) = hashDomainFields (encAddr key')) : key = key' := by
  have h' := hashFields_injective (encAddr_inRange key) (encAddr_inRange key') h
  simp only [encAddr, HashDomain.encoding.injEq] at h'
  exact KeyAt.eq_of_ix h'.1 h'.2.1 h'.2.2

/-- The random oracle gave an answer whose first `n` bytes are `d` to the input with the user's
parameter at the address of the encodings of the key, with a payload of `n + 4` bytes. -/
def Hit (pk : Fin N → PublicKey) (base : Eager.Cache D Rng) (u : Fin N) (key : KeyAt)
    (d : Digest) : Prop :=
  ∃ (payload : HashInput) (y : Rng), payload.length = hashBytes + 4 ∧
    base (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload)) = some y ∧
    truncateHash y.1 = d

/-- **The collision of a key**: its first valid encoding is the encoding with another counter, or
the first `n` bytes of an answer of the random oracle under the address of its encodings. -/
def KeyColl (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c))
    (base : Eager.Cache D Rng) (u : Fin N) (key : KeyAt) : Prop :=
  ∃ c d, FirstValid known u key c d ∧
    ((∃ c' : Counter, c' ≠ c ∧ encLo known u key c' = some d) ∨ Hit pk base u key d)

open Classical in
/-- **The deposit of a key**: the share of the valid hash values that the random oracle gave under
the address of the encodings of the key. -/
noncomputable def deposit (pk : Fin N → PublicKey) (base : Eager.Cache D Rng) (u : Fin N)
    (key : KeyAt) : ℝ≥0∞ :=
  ((validSet.filter fun d => Hit pk base u key d).card : ℝ≥0∞) / validSet.card

open Classical in
/-- **The potential of a key**: the indicator of its collision once its first valid encoding is
revealed, its deposit before. -/
noncomputable def keyPot (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c))
    (base : Eager.Cache D Rng) (u : Fin N) (key : KeyAt) : ℝ≥0∞ :=
  if ∃ c d, FirstValid known u key c d then (if KeyColl pk known base u key then 1 else 0)
  else deposit pk base u key

/-- **The potential of the collisions with signed encodings**: the sum over the keys of all
users. -/
noncomputable def encPot (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c))
    (base : Eager.Cache D Rng) : ℝ≥0∞ :=
  ∑ uk : Fin N × KeyAt, keyPot pk known base uk.1 uk.2

variable {pk : Fin N → PublicKey} {base base' : Eager.Cache D Rng}

/-- The potential of a key is at most that of all keys. -/
theorem keyPot_le_encPot (u : Fin N) (key : KeyAt) :
    keyPot pk known base u key ≤ encPot pk known base :=
  Finset.single_le_sum (f := fun uk : Fin N × KeyAt => keyPot pk known base uk.1 uk.2)
    (s := Finset.univ) (fun _ _ => zero_le) (Finset.mem_univ (u, key))

open Classical in
/-- **The potential bounds the event.** -/
theorem indicator_encColl_le (h : KnownParams pk known) :
    (if EncColl known base then (1 : ℝ≥0∞) else 0) ≤ encPot pk known base := by
  split
  · rename_i henc
    obtain ⟨u, key, c, d, hfv, hcoll⟩ := henc
    have hkc : KeyColl pk known base u key := by
      refine ⟨c, d, hfv, ?_⟩
      rcases hcoll with hother | ⟨P, payload, y, hlen, hP, hbase, hy⟩
      · exact Or.inl hother
      · have hPeq : P = (pk u).parameter := Option.some.inj (hP.symm.trans (h.params u))
        rw [hPeq] at hbase
        exact Or.inr ⟨payload, y, hlen, hbase, hy⟩
    have hone : keyPot pk known base u key = 1 := by
      unfold keyPot
      rw [ite_eq_left ⟨c, d, hfv⟩, ite_eq_left hkc]
    exact hone.symm.le.trans (keyPot_le_encPot u key)
  · exact zero_le

/-! ## What the potential depends on -/

theorem hit_congr (hb : ∀ payload : HashInput, payload.length = hashBytes + 4 →
      base' (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload)) =
        base (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload))) (d : Digest) :
    Hit pk base' u key d ↔ Hit pk base u key d := by
  constructor
  · rintro ⟨payload, y, hlen, hy, hd⟩
    exact ⟨payload, y, hlen, by rw [← hb payload hlen]; exact hy, hd⟩
  · rintro ⟨payload, y, hlen, hy, hd⟩
    exact ⟨payload, y, hlen, by rw [hb payload hlen]; exact hy, hd⟩

/-- The potential of a key depends on the revealed encodings of the key and on the answers of the
random oracle under the address of its encodings. -/
theorem keyPot_congr (hk : ∀ c, encLo known' u key c = encLo known u key c)
    (hb : ∀ payload : HashInput, payload.length = hashBytes + 4 →
      base' (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload)) =
        base (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload))) :
    keyPot pk known' base' u key = keyPot pk known base u key := by
  have h1 : (∃ c d, FirstValid known' u key c d) ↔ ∃ c d, FirstValid known u key c d := by
    simp only [firstValid_congr hk]
  have h2 : KeyColl pk known' base' u key ↔ KeyColl pk known base u key := by
    unfold KeyColl
    simp only [firstValid_congr hk, hk, hit_congr hb]
  have h3 : deposit pk base' u key = deposit pk base u key := by
    classical
    unfold deposit
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞) / validSet.card)
      (congrArg Finset.card (Finset.filter_congr fun d _ => hit_congr hb d))
  unfold keyPot
  classical
  exact if_congr h1 (if_congr h2 rfl rfl) h3

theorem encPot_congr (hk : ∀ u key c, encLo known' u key c = encLo known u key c)
    (hb : ∀ (u : Fin N) (key : KeyAt) (payload : HashInput), payload.length = hashBytes + 4 →
      base' (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload)) =
        base (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload))) :
    encPot pk known' base' = encPot pk known base :=
  Finset.sum_congr rfl fun uk _ => keyPot_congr (hk uk.1 uk.2) (hb uk.1 uk.2)

/-- The input of an encoding with a payload of `n + 4` bytes is no call of the message digest. -/
theorem encInput_ne_digestIn (P : PublicParameter) (key : KeyAt) {payload : HashInput}
    (hlen : payload.length = hashBytes + 4) (P' : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) :
    (.inl (tweakableHashInput P (encAddr key) payload) : D) ≠ digestIn P' root m R := fun h =>
  digest_ne_tweakable_honest P' P root m R (encAddr key) payload hlen (Sum.inl.inj h).symm

/-- **A call of the message digest leaves the potential.** -/
theorem encPot_of_mem_lazyHash_digest (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    {w : Rng × State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hw : w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z)) :
    encPot pk w.2.2.known w.2.2.base = encPot pk z.2.known z.2.base := by
  obtain ⟨hk, -, -, -, hb, -⟩ := of_mem_lazyHash_digest P root m R hw
  refine encPot_congr (fun u key c => by rw [encLo, encLo, hk]) fun u key payload hlen => ?_
  exact hb _ (encInput_ne_digestIn _ key hlen P root m R)

/-! ## One key grows -/

/-- The potentials of all keys but one are kept and that of the one grows by `δ`: the potential
grows by `δ`. -/
theorem encPot_le_add_of_key (u₀ : Fin N) (key₀ : KeyAt) (δ : ℝ≥0∞)
    (hother : ∀ u key, (u, key) ≠ (u₀, key₀) →
      keyPot pk known' base' u key = keyPot pk known base u key)
    (hkey : keyPot pk known' base' u₀ key₀ ≤ keyPot pk known base u₀ key₀ + δ) :
    encPot pk known' base' ≤ encPot pk known base + δ := by
  classical
  unfold encPot
  calc ∑ uk : Fin N × KeyAt, keyPot pk known' base' uk.1 uk.2
      ≤ ∑ uk : Fin N × KeyAt,
          (keyPot pk known base uk.1 uk.2 + if uk = (u₀, key₀) then δ else 0) :=
        Finset.sum_le_sum fun uk _ => by
          by_cases h : uk = (u₀, key₀)
          · subst h
            rw [ite_eq_left rfl]
            exact hkey
          · rw [ite_eq_right h, add_zero]
            exact (hother uk.1 uk.2 h).le
    _ = ∑ uk : Fin N × KeyAt, keyPot pk known base uk.1 uk.2 + δ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (u₀, key₀) fun _ => δ,
          ite_eq_left (Finset.mem_univ _)]

/-! ## A new encoding of a key whose first valid encoding is revealed -/

/-- **A new encoding of a key whose first valid encoding is revealed**: the potential grows only if
the new encoding has the first `n` bytes of the first valid one. -/
theorem encPot_reveal_le {c₀ c : Counter} {d : Digest} (hfv : FirstValid known u key c d)
    (hnone : encLo known u key c₀ = none) (v : Val (encC u key c₀)) :
    encPot pk (Function.update known (encC u key c₀) (some v)) base ≤
      encPot pk known base + if asDigest v = d then 1 else 0 := by
  classical
  have hle : KnownLE known (Function.update known (encC u key c₀) (some v)) :=
    knownLE_update_none hnone v
  refine encPot_le_add_of_key u key _
    (fun u' key' hne => keyPot_congr (fun c' => ?_) fun _ _ => rfl) ?_
  · exact encLo_update_of_ne known (fun h => hne (by rw [h.1, h.2.1])) v
  · have hfv' := hfv.mono hle
    have hex : ∃ c d, FirstValid known u key c d := ⟨c, d, hfv⟩
    have hex' : ∃ c d, FirstValid (Function.update known (encC u key c₀) (some v)) u key c d :=
      ⟨c, d, hfv'⟩
    unfold keyPot
    rw [ite_eq_left hex', ite_eq_left hex]
    by_cases hcoll : KeyColl pk (Function.update known (encC u key c₀) (some v)) base u key
    · rw [ite_eq_left hcoll]
      obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
      obtain ⟨hc₁, hd₁⟩ := hfv₁.unique hfv'
      rw [hc₁, hd₁] at hc
      rcases hc with ⟨c', hc', hk⟩ | hhit
      · by_cases hcc : c' = c₀
        · subst hcc
          have hk' : some (v : Digest) = some d := (encLo_update_self known u key _ v).symm.trans hk
          rw [ite_eq_left (show asDigest v = d from (asDigest_self v).trans (Option.some.inj hk'))]
          exact le_add_self
        · rw [encLo_update_of_ne known (fun h => hcc h.2.2) v] at hk
          have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inl ⟨c', hc', hk⟩⟩
          rw [ite_eq_left hkc]
          exact le_self_add
      · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inr hhit⟩
        rw [ite_eq_left hkc]
        exact le_self_add
    · rw [ite_eq_right hcoll]
      exact zero_le

/-! ## A new answer of the random oracle -/

/-- The input of an encoding of a key of a user: the user's parameter, the address of the
encodings of the key, a payload of `n + 4` bytes. -/
def EncInput (pk : Fin N → PublicKey) (u : Fin N) (key : KeyAt) (x : D) : Prop :=
  ∃ payload : HashInput, payload.length = hashBytes + 4 ∧
    x = .inl (tweakableHashInput (pk u).parameter (encAddr key) payload)

/-- An answer to an input of an encoding of the key adds the first `n` bytes of the answer. -/
theorem hit_cacheQuery {x : D} (hx : EncInput pk u key x) (hbase : base x = none) (y : Rng)
    (d : Digest) :
    Hit pk (base.cacheQuery x y) u key d ↔ Hit pk base u key d ∨ truncateHash y.1 = d := by
  obtain ⟨payload₀, hlen₀, rfl⟩ := hx
  constructor
  · rintro ⟨payload, y', hlen, hy', hd⟩
    by_cases hpay : (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload) : D) =
        .inl (tweakableHashInput (pk u).parameter (encAddr key) payload₀)
    · rw [hpay, QueryCache.cacheQuery_self] at hy'
      rw [← Option.some.inj hy'] at hd
      exact Or.inr hd
    · rw [QueryCache.cacheQuery_of_ne _ _ hpay] at hy'
      exact Or.inl ⟨payload, y', hlen, hy', hd⟩
  · rintro (⟨payload, y', hlen, hy', hd⟩ | hd)
    · have hne : (.inl (tweakableHashInput (pk u).parameter (encAddr key) payload) : D) ≠
          .inl (tweakableHashInput (pk u).parameter (encAddr key) payload₀) := fun h => by
        rw [h, hbase] at hy'
        exact absurd hy' (by simp)
      exact ⟨payload, y', hlen, by rw [QueryCache.cacheQuery_of_ne _ _ hne]; exact hy', hd⟩
    · exact ⟨payload₀, y, hlen₀, QueryCache.cacheQuery_self _ _ _, hd⟩

/-- An answer to an input of an encoding of the key lets its deposit grow only if the first `n`
bytes of the answer are valid, by one of the valid hash values. -/
theorem deposit_cacheQuery_le {x : D} (hx : EncInput pk u key x) (hbase : base x = none)
    (y : Rng) :
    deposit pk (base.cacheQuery x y) u key ≤ deposit pk base u key +
      (if truncateHash y.1 ∈ validSet then 1 else 0) / validSet.card := by
  classical
  unfold deposit
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have hsub : (validSet.filter fun d => Hit pk (base.cacheQuery x y) u key d) ⊆
      (validSet.filter fun d => Hit pk base u key d) ∪
        (if truncateHash y.1 ∈ validSet then {truncateHash y.1} else ∅) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_union, Finset.mem_filter]
    rcases (hit_cacheQuery hx hbase y d).mp hd.2 with h | h
    · exact Or.inl ⟨hd.1, h⟩
    · refine Or.inr ?_
      rw [h, ite_eq_left hd.1]
      exact Finset.mem_singleton_self d
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases hy : truncateHash y.1 ∈ validSet
  · rw [ite_eq_left hy] at hcard ⊢
    rw [Finset.card_singleton] at hcard
    exact_mod_cast hcard
  · rw [ite_eq_right hy] at hcard ⊢
    rw [Finset.card_empty] at hcard
    exact_mod_cast hcard

theorem card_digest : Fintype.card Digest = 2 ^ 160 := by
  rw [Fintype.card_bitVec, digestBits_eq]

/-- The first `n` bytes of a uniform answer are valid, weighted by one of the valid hash values,
with probability at most `2^-160`. -/
theorem average_validShare_le :
    average (fun y : Rng =>
      (if truncateHash y.1 ∈ validSet then (1 : ℝ≥0∞) else 0) / validSet.card) ≤ 1 / 2 ^ 160 := by
  classical
  have h1 : ∀ y : Rng,
      (if truncateHash y.1 ∈ validSet then (1 : ℝ≥0∞) else 0) / validSet.card =
        (validSet.card : ℝ≥0∞)⁻¹ * (if truncateHash y.1 ∈ validSet then (1 : ℝ≥0∞) else 0) :=
    fun y => by rw [div_eq_mul_inv, mul_comm]
  have hV : (Finset.univ.filter fun d : Digest => d ∈ validSet) = validSet := by
    ext d
    simp
  simp only [h1]
  rw [average_const_mul,
    average_truncateHash (fun d => if d ∈ validSet then (1 : ℝ≥0∞) else 0), average_indicator,
    hV, card_digest, div_eq_mul_inv, ← mul_assoc]
  refine (mul_le_mul' (ENNReal.inv_mul_le_one _) le_rfl).trans (le_of_eq ?_)
  rw [one_mul, one_div]
  norm_num

open Classical in
/-- **A new answer of the random oracle lets the potential of a key grow by at most `2^-160`** on
average, and only if it answers an input of an encoding of the key. If the first valid encoding of
the key is revealed, the first `n` bytes of the answer are this encoding with probability
`2^-160`; otherwise the deposit of the key grows by one of the valid hash values, if the first `n`
bytes of the answer are one of them. -/
theorem average_keyPot_cacheQuery_le {x : D} (hbase : base x = none) (u : Fin N) (key : KeyAt) :
    average (fun y : Rng => keyPot pk known (base.cacheQuery x y) u key) ≤
      keyPot pk known base u key + if EncInput pk u key x then 1 / 2 ^ 160 else 0 := by
  by_cases hx : EncInput pk u key x
  · rw [ite_eq_left hx]
    by_cases hfv : ∃ c d, FirstValid known u key c d
    · obtain ⟨c, d, hfv⟩ := hfv
      refine (average_mono (g := fun y : Rng =>
        keyPot pk known base u key + if truncateHash y.1 = d then 1 else 0) fun y => ?_).trans ?_
      · have hex : ∃ c d, FirstValid known u key c d := ⟨c, d, hfv⟩
        unfold keyPot
        simp only [ite_eq_left hex]
        by_cases hcoll : KeyColl pk known (base.cacheQuery x y) u key
        · rw [ite_eq_left hcoll]
          obtain ⟨c₁, d₁, hfv₁, hc⟩ := hcoll
          obtain ⟨hc₁, hd₁⟩ := hfv₁.unique hfv
          rw [hc₁, hd₁] at hc
          rcases hc with hcounter | hhit
          · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inl hcounter⟩
            rw [ite_eq_left hkc]
            exact le_self_add
          · rcases (hit_cacheQuery hx hbase y d).mp hhit with hhit | hy
            · have hkc : KeyColl pk known base u key := ⟨c, d, hfv, Or.inr hhit⟩
              rw [ite_eq_left hkc]
              exact le_self_add
            · rw [ite_eq_left hy]
              exact le_add_self
        · rw [ite_eq_right hcoll]
          exact zero_le
      · rw [average_add, average_const,
          average_truncateHash (fun v => if v = d then (1 : ℝ≥0∞) else 0), average_eq_digest]
    · refine (average_mono (g := fun y : Rng => keyPot pk known base u key +
        (if truncateHash y.1 ∈ validSet then 1 else 0) / validSet.card) fun y => ?_).trans ?_
      · unfold keyPot
        simp only [ite_eq_right hfv]
        exact deposit_cacheQuery_le hx hbase y
      · rw [average_add, average_const]
        exact add_le_add le_rfl average_validShare_le
  · rw [ite_eq_right hx, add_zero]
    refine average_le_of_le fun y => le_of_eq ?_
    exact keyPot_congr (fun _ => rfl) fun payload hlen =>
      QueryCache.cacheQuery_of_ne _ _ fun h => hx ⟨payload, hlen, h.symm⟩

/-- **A new answer of the random oracle lets the potential grow by at most `sharing pk / 2^160`** on
average: the answer is to an input of an encoding of one key of every user with the parameter of
the input, at most. -/
theorem average_encPot_cacheQuery_le {x : D} (hbase : base x = none) :
    average (fun y : Rng => encPot pk known (base.cacheQuery x y)) ≤
      encPot pk known base + sharing pk / 2 ^ 160 := by
  classical
  have hstep : ∀ uk : Fin N × KeyAt,
      average (fun y : Rng => keyPot pk known (base.cacheQuery x y) uk.1 uk.2) ≤
        keyPot pk known base uk.1 uk.2 +
          if EncInput pk uk.1 uk.2 x then (1 : ℝ≥0∞) / 2 ^ 160 else 0 :=
    fun uk => average_keyPot_cacheQuery_le hbase uk.1 uk.2
  have hcount : ∑ uk : Fin N × KeyAt,
      (if EncInput pk uk.1 uk.2 x then (1 : ℝ≥0∞) / 2 ^ 160 else 0) ≤
        (sharing pk : ℝ≥0∞) * (1 / 2 ^ 160) := by
    refine sum_le_sharing pk _ _ (fun uk => by split_ifs <;> simp) fun uk uk' huk huk' => ?_
    obtain ⟨payload, -, rfl⟩ : EncInput pk uk.1 uk.2 x :=
      by_contra fun hc => huk (ite_eq_right hc)
    obtain ⟨payload', -, hx⟩ : EncInput pk uk'.1 uk'.2 _ :=
      by_contra fun hc => huk' (ite_eq_right hc)
    obtain ⟨hf, hP, -⟩ := tweakableInput_injective (Sum.inl.inj hx)
    exact ⟨hP, fun hu => Prod.ext hu (encAddr_injective hf)⟩
  unfold encPot
  rw [average_sum_finset]
  refine (Finset.sum_le_sum fun uk _ => hstep uk).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl (hcount.trans (le_of_eq (mul_one_div _ _)))

/-! ## Reveals with the lazy table -/

section Reveal

variable {κ : Type} {R : κ → Type} {D' Rng' : Type} [DecidableEq κ] [∀ c, DecidableEq (R c)]
  [∀ c, Fintype (R c)] [∀ c, SampleableType (R c)] [DecidableEq D'] [SampleableType Rng']

/-- Reading a list of coordinates: a reveal of the first, then the others. -/
theorem run_readAll_cons_lazy (c : κ) (cs : List κ) (g : ∀ c, R c) (hs : HState κ R D' Rng') :
    (simulateQ (withLazy (impl D' Rng')) (readAll (c :: cs) g)).run hs =
      (simulateQ (withLazy (impl D' Rng')) (reveal c)).run hs >>= fun r =>
        (simulateQ (withLazy (impl D' Rng')) (readAll cs (Function.update g c r.1))).run r.2 := by
  rw [readAll, simulateQ_bind, StateT.run_bind]

/-- A reveal of a coordinate that was not revealed: a uniform value. -/
theorem expectedValue_reveal_lazy_none {c : κ} {hs : HState κ R D' Rng'} (hc : hs.known c = none)
    (f : R c × HState κ R D' Rng' → ℝ≥0∞) :
    expectedValue ((simulateQ (withLazy (impl D' Rng')) (reveal c)).run hs) f =
      average fun r => f (r, { hs with known := Function.update hs.known c (some r) }) := by
  rw [run_reveal_lazy, hc]
  dsimp only
  rw [expectedValue_map, expectedValue_uniformSample]

end Reveal

/-- Reveals that reveal no new encoding leave the potential. -/
theorem encPot_of_mem_readAll {cs : List (Coord N)} {g : Table N}
    {hs : HState (Coord N) (Val (N := N)) D Rng} {r : Table N × HState (Coord N) (Val (N := N)) D Rng}
    (hr : r ∈ support ((simulateQ (withLazy (impl D Rng)) (readAll cs g)).run hs))
    (hcs : ∀ (u : Fin N) (key : KeyAt) (c : Counter), encC u key c ∈ cs →
      (hs.known (encC u key c)).isSome = true) :
    encPot pk r.2.known r.2.base = encPot pk hs.known hs.base := by
  obtain ⟨h1, -, -, h4, -, h6⟩ := of_mem_support_readAll_lazy _ _ _ r hr
  refine encPot_congr (fun u key c => ?_) fun u key payload _ => by rw [h1]
  unfold encLo
  by_cases hmem : encC u key c ∈ cs
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hcs u key c hmem)
    rw [h4 _ v hv, hv]
  · exact (h6 _ hmem).1

/-- A uniform value of the first `n` bytes of an encoding is a given hash value with probability
`2^-160`. -/
theorem average_encC_eq (u : Fin N) (key : KeyAt) (c : Counter) (d : Digest) :
    average (fun v : Val (encC u key c) => if asDigest v = d then (1 : ℝ≥0∞) else 0) =
      1 / 2 ^ 160 := by
  have h : ∀ v : Digest, asDigest v = v := asDigest_self
  exact (average_eq_digest d) ▸ (congrArg average (funext fun v : Digest =>
    if_congr ⟨fun e => (h v).symm.trans e, fun e => (h v).trans e⟩ rfl rfl))

/-! ## A hash call -/

/-- The parts of the answer of a node, as coordinates: its first `n` bytes, then the others. -/
theorem outs_eq_cons (b : Node N) :
    (builder N).graph.outs b = partC b .lo ::
      ([Tag.hi, .wide, .narrow, .param, .prf, .tail] ++ List.ofFn Tag.sec).map (partC b) := rfl

/-- Only the first `n` bytes of an encoding are an encoding coordinate. -/
theorem encC_not_mem_rest (b : Node N) (u : Fin N) (key : KeyAt) (c : Counter) :
    encC u key c ∉ ([Tag.hi, .wide, .narrow, .param, .prf, .tail] ++ List.ofFn Tag.sec).map
      (partC b) := by
  intro h
  obtain ⟨t, ht, he⟩ := List.mem_map.mp h
  have hlo : t = .lo := congrArg Prod.snd (Sum.inr.inj he)
  subst hlo
  simp at ht

/-- **A hash call lets the potential grow by at most `sharing pk / 2^160`** in expectation, when
the random oracle was asked for logged inputs only, and every encoding whose input is made of
revealed values belongs to a searched key. A fresh answer is `average_encPot_cacheQuery_le`. An
answer from the table reveals a label; if it reveals a new encoding of a key, the input of the
encoding is made of revealed values, so the search of the key is over and its first valid encoding
is revealed: the new encoding is uniform and has the first `n` bytes of the first valid one with
probability `2^-160`. -/
theorem expectedValue_encPot_lazyHash_le
    {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng} (hz : Fresh z)
    (hsearch : ∀ (T₀ : Table N) (u : Fin N) (key : KeyAt) (c : Counter),
      (∀ c' ∈ insOf (ixNode u (.inl (.enc key c))), z.2.known c' = some (T₀ c')) →
        Searched z.2.known u key)
    (x : D) :
    expectedValue ((lazyHash (builder N).graph x).run z)
        (fun w => encPot pk w.2.2.known w.2.2.base) ≤
      encPot pk z.2.known z.2.base + sharing pk / 2 ^ 160 := by
  obtain ⟨s, hs⟩ := z
  rcases hlog : s.log x with _ | y
  · rcases hfind : findL hs.known ((builder N).graph.claims x) with _ | b
    · rw [expectedValue_lazyHash_fresh _ hlog hfind (hz x hlog)]
      exact average_encPot_cacheQuery_le (hz x hlog)
    · rw [lazyHash_run, hlog]
      dsimp only
      rw [hfind]
      dsimp only
      rw [expectedValue_map]
      dsimp only [Function.comp_def, hashNodeL]
      by_cases hall : ∀ (u : Fin N) (key : KeyAt) (c : Counter),
          encC u key c ∈ (builder N).graph.outs b → (hs.known (encC u key c)).isSome = true
      · refine (expectedValue_le_of_mem_support fun r hr => ?_).trans le_self_add
        exact (encPot_of_mem_readAll hr hall).le
      · simp only [not_forall] at hall
        obtain ⟨u, key, c, hmem, hnone⟩ := hall
        have hb : b = ixNode u (.inl (.enc key c)) := by
          obtain ⟨t, -, he⟩ := List.mem_map.mp hmem
          exact (congrArg Prod.fst (Sum.inr.inj he))
        subst hb
        have hnone' : hs.known (encC u key c) = none := Option.not_isSome_iff_eq_none.mp hnone
        obtain ⟨T₀, -, hins⟩ := Builder.build_of_findL _ hfind
        have hsearched : Searched hs.known u key := hsearch T₀ u key c hins
        obtain ⟨c₁, d₁, hfv⟩ : ∃ c₁ d₁, FirstValid hs.known u key c₁ d₁ := by
          rcases hsearched with hfv | hinv
          · exact hfv
          · obtain ⟨d', hk, -⟩ := hinv c.toNat c.isLt
            rw [ofNat_toNat_counter] at hk
            change hs.known (encC u key c) = some d' at hk
            rw [hnone'] at hk
            exact absurd hk (by simp)
        rw [outs_eq_cons, run_readAll_cons_lazy, expectedValue_bind,
          expectedValue_reveal_lazy_none (hs := addCost _ hs) hnone']
        refine (average_mono (g := fun v : Val (encC u key c) =>
          encPot pk hs.known hs.base + if asDigest v = d₁ then 1 else 0) fun v => ?_).trans ?_
        · refine (expectedValue_le_of_mem_support fun r hr => ?_).trans
            (encPot_reveal_le (pk := pk) (base := hs.base) hfv hnone' v)
          refine (encPot_of_mem_readAll hr fun u' key' c' hmem' => ?_).le
          exact absurd hmem' (encC_not_mem_rest _ u' key' c')
        · rw [average_add, average_const, average_encC_eq]
          exact add_le_add le_rfl (one_div_le_sharing_div pk)
  · rw [lazyHash_run_logged _ hlog, expectedValue_pure]
    exact le_self_add

end leanSphincs.MultiUser.Core

end
