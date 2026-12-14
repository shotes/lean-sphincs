module

public import Proof.MultiUser.Reduction.Distinct
public import Proof.MultiUser.Simulator.LazyReveal
public import Proof.MultiUser.Simulator.LazySteps

@[expose] public section

/-!
# A hash call under the lazy table

When the parameters of the users are revealed (`KnownParams`), a hash call under the simulator
with the lazy table is cheap. The candidates for an input are:

* for the key derivation input `T ‖ ADRS(KEYS) ‖ S` (SHAKE256): the key derivation of every user,
  each a guess at a seed (`2^-256`);
* for every other input: at most one node of every user whose parameter the input names
  (`Cand`: a SHAKE256 derivation of secrets, a Keccak-256 node or a randomizer), each claim of it
  a guess at a part of at least `n` bytes (`2^-160`).

Two users may have the same parameter; at most `sharing pk` users have one parameter, one more
than the number of pairs of users with the same parameter. So the guesses of one call cost at most
`N / 2^256 + sharing pk / 2^160` (`findCost_le`), checking the targets of a fresh answer at most
`sharing pk / 2^160` (`targetCost_le`), and a fresh answer meets a target with probability at most
`sharing pk / 2^160` (`average_anyL_le`): a target is the first `n` bytes of a fresh answer.

A call of the message digest is the input of no node and aims at nothing: it is a call to the
random oracle and nothing else (`lazyHash_run_digest`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security leanSphincs.MultiUser.Cover leanSphincs.MultiUser.Sim
  leanSphincs.MultiUser.RandomOracleModel leanSphincs.MultiUser.Hidden

variable [Params] {N : ℕ}

/-- An expectation is at most a bound on the values in the support. -/
theorem expectedValue_le_of_mem_support {α : Type} {mx : ProbComp α} {g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x ∈ support mx, g x ≤ c) : expectedValue mx g ≤ c :=
  (expectedValue_mono_of_support h).trans (expectedValue_const mx c).le

/-! ## Users with the same parameter -/

/-- The number of pairs of users with the same parameter. -/
def sharedPairs (pk : Fin N → PublicKey) : ℕ :=
  (Finset.univ.filter fun q : Fin N × Fin N =>
    q.1 < q.2 ∧ (pk q.1).parameter = (pk q.2).parameter).card

/-- One more than the number of pairs of users with the same parameter: at most this many users
have one parameter (`card_parameter_le`). It is `1` when no two users have the same parameter. -/
def sharing (pk : Fin N → PublicKey) : ℕ := 1 + sharedPairs pk

/-- At most `sharing pk` users have a given parameter. -/
theorem card_parameter_le (pk : Fin N → PublicKey) (P : PublicParameter) :
    (Finset.univ.filter fun u => (pk u).parameter = P).card ≤ sharing pk := by
  classical
  rcases (Finset.univ.filter fun u => (pk u).parameter = P).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Nat.zero_le _
  · have hmin := Finset.min'_mem _ h
    have hcard : ((Finset.univ.filter fun u => (pk u).parameter = P).erase
        (Finset.min' _ h)).card ≤ sharedPairs pk := by
      refine Finset.card_le_card_of_injOn (fun v => (Finset.min' _ h, v)) (fun v hv => ?_)
        fun v _ v' _ hvv' => (Prod.mk.inj hvv').2
      have hv' := Finset.mem_erase.mp (Finset.mem_coe.mp hv)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (Finset.min'_le _ v hv'.2) (Ne.symm hv'.1), ?_⟩)
      exact (Finset.mem_filter.mp hmin).2.trans (Finset.mem_filter.mp hv'.2).2.symm
    rw [Finset.card_erase_of_mem hmin] at hcard
    unfold sharing
    omega

theorem sharing_cast (pk : Fin N → PublicKey) :
    (sharing pk : ℝ≥0∞) = 1 + sharedPairs pk := by
  rw [sharing, Nat.cast_add, Nat.cast_one]

/-- The pairs of users with the same parameter, counted one by one. -/
theorem sharedPairs_cast (pk : Fin N → PublicKey) :
    (sharedPairs pk : ℝ≥0∞) = ∑ v : Fin N, ∑ u : Fin N,
      if u < v ∧ (pk u).parameter = (pk v).parameter then 1 else 0 := by
  unfold sharedPairs
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type_right]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem one_div_le_sharing_div (pk : Fin N → PublicKey) :
    (1 : ℝ≥0∞) / 2 ^ 160 ≤ sharing pk / 2 ^ 160 :=
  ENNReal.div_le_div_right (Nat.one_le_cast.mpr (Nat.le_add_right 1 (sharedPairs pk))) _

/-- A sum over things of the users whose terms that are not zero belong to users with one
parameter, at most one for each user. -/
theorem sum_le_sharing {β : Type} [Fintype β] (pk : Fin N → PublicKey)
    (f : Fin N × β → ℝ≥0∞) (c : ℝ≥0∞)
    (hle : ∀ b, f b ≤ c)
    (hpar : ∀ b b', f b ≠ 0 → f b' ≠ 0 →
      (pk b.1).parameter = (pk b'.1).parameter ∧ (b.1 = b'.1 → b = b')) :
    ∑ b, f b ≤ sharing pk * c := by
  classical
  by_cases h0 : ∃ b₀, f b₀ ≠ 0
  · obtain ⟨b₀, hb₀⟩ := h0
    have hsum : ∑ b, f b = ∑ b ∈ Finset.univ.filter (fun b => f b ≠ 0), f b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : f b = 0
      · rw [ite_eq_right (not_not.mpr hb), hb]
      · rw [ite_eq_left hb]
    rw [hsum]
    refine (Finset.sum_le_card_nsmul _ _ c fun b _ => hle b).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul' (Nat.cast_le.mpr ((Finset.card_le_card_of_injOn (fun b => b.1)
      (fun b hb => ?_) fun b hb b' hb' hbb' => ?_).trans
        (card_parameter_le pk (pk b₀.1).parameter))) le_rfl
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hpar b b₀ (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 hb₀).1⟩)
    · exact (hpar b b' (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hb')).2).2 hbb'
  · simp only [ne_eq, not_exists, not_not] at h0
    simp [h0]

/-! ## Calls of the message digest -/

/-- The input of a call of the message digest. -/
abbrev digestIn (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) : D :=
  .inl (messageDigestInput P root m R)

/-- A call of the message digest claims nothing. -/
theorem claims_digestIn (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    (builder N).graph.claims (digestIn P root m R) = [] := by
  change (Finset.univ.toList.filterMap fun b =>
    ((builder N).claimsAt b _).map fun cl => (b, cl)) = []
  rw [List.filterMap_eq_nil_iff]
  intro b _
  have hnone : (builder N).claimsAt b (digestIn P root m R) = none := by
    unfold Builder.claimsAt
    rw [dite_eq_right]
    rintro ⟨T, hT⟩
    exact build_ne_digestInput T b P root m R hT
  rw [hnone]
  rfl

/-- A call of the message digest aims at nothing. -/
theorem targets_digestIn (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness)
    (y : Rng) : (builder N).graph.targets (digestIn P root m R) y = [] := by
  change (Finset.univ.toList.filterMap fun b => target b _ y) = []
  rw [List.filterMap_eq_nil_iff]
  rintro ⟨u, (d | i | m')⟩ _
  · rfl
  · rcases htg : target (ixNode u i) (digestIn P root m R) y with _ | cl
    · rfl
    · exfalso
      obtain ⟨P', dom, payload, t, -, hlen, hx, -, -⟩ := target_eq_some htg
      exact digest_ne_tweakable_honest P P' root m R dom payload hlen hx
  · rfl

/-- **A call of the message digest under the lazy table**: an answer of the random oracle, logged;
nothing is revealed, no guess is made, the flag stays. -/
theorem lazyHash_run_digest (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness)
    {s : State D Rng} {hs : HState (Coord N) (Val (N := N)) D Rng}
    (hlog : s.log (digestIn P root m R) = none) (hbase : hs.base (digestIn P root m R) = none) :
    (lazyHash (builder N).graph (digestIn P root m R)).run (s, hs) =
      (fun y => (y, (⟨Function.update s.log (digestIn P root m R) (some y), s.flag⟩ : State D Rng),
        { hs with base := hs.base.cacheQuery (digestIn P root m R) y })) <$> ($ᵗ Rng) := by
  rw [lazyHash_run_fresh _ hlog (by rw [claims_digestIn]; rfl) hbase]
  refine congrArg (· <$> ($ᵗ Rng)) (funext fun y => ?_)
  simp [hashFreshL, claims_digestIn, targets_digestIn, findCost, targetCost, anyL]

/-- A call of the message digest under the lazy table, whatever was asked before: nothing is
revealed, no guess is made, the flag stays, and the random oracle and the log change at its input
only. -/
theorem of_mem_lazyHash_digest (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness)
    {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    {w : Rng × State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hw : w ∈ support ((lazyHash (builder N).graph (digestIn P root m R)).run z)) :
    w.2.2.known = z.2.known ∧ w.2.2.cost = z.2.cost ∧ w.2.2.hit = z.2.hit ∧
      w.2.1.flag = z.1.flag ∧
      (∀ x', x' ≠ digestIn P root m R → w.2.2.base x' = z.2.base x') ∧
      ∀ x', x' ≠ digestIn P root m R → w.2.1.log x' = z.1.log x' := by
  obtain ⟨s, hs⟩ := z
  rw [lazyHash_run] at hw
  rcases hlog : s.log (digestIn P root m R) with _ | y
  · rw [hlog] at hw
    have hfind : findL hs.known ((builder N).graph.claims (digestIn P root m R)) = none := by
      rw [claims_digestIn]
      rfl
    dsimp only at hw
    rw [hfind] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    have hr2 : ∀ x', x' ≠ digestIn P root m R → r.2 x' = hs.base x' := by
      intro x' hx'
      rw [Eager.hashStep_run] at hr
      rcases hb : hs.base (digestIn P root m R) with _ | u
      · rw [hb] at hr
        simp only [support_map, Set.mem_image] at hr
        obtain ⟨u, -, rfl⟩ := hr
        exact QueryCache.cacheQuery_of_ne _ _ hx'
      · rw [hb] at hr
        simp only [support_pure, Set.mem_singleton_iff] at hr
        rw [hr]
    refine ⟨rfl, ?_, rfl, ?_, hr2, fun x' hx' => ?_⟩
    · simp [hashFreshL, claims_digestIn, targets_digestIn, findCost, targetCost, addCost]
    · simp [hashFreshL, targets_digestIn, anyL]
    · simp [hashFreshL, Function.update_of_ne hx']
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## The parameters of the users -/

/-- The parameters of the users are revealed: those of the public keys, which are different keys.
Two users may have the same parameter. -/
structure KnownParams (pk : Fin N → PublicKey) (known : ∀ c : Coord N, Option (Val c)) :
    Prop where
  inj : Function.Injective pk
  params : ∀ u, known (paramC u) = some (pk u).parameter

theorem KnownParams.mono {pk : Fin N → PublicKey} {known known' : ∀ c : Coord N, Option (Val c)}
    (h : KnownParams pk known) (hle : KnownLE known known') : KnownParams pk known' :=
  ⟨h.inj, fun u => hle _ _ (h.params u)⟩

/-- A node that is not a key derivation and hashes an input under a table with the parameter of
its user. -/
def Cand (pk : Fin N → PublicKey) (x : D) (b : Node N) : Prop :=
  b.2.isRight = true ∧ ∃ T : Table N, build T b = x ∧ param T b.1 = (pk b.1).parameter

/-- The payload of a Keccak-256 node of a key has the honest length of its address. -/
theorem length_payOf_site (T : Table N) (u : Fin N) {i : Ix} {dom : HashDomain}
    (hs : i.site = .tweak dom) : (payOf i.atoms (lab T u)).length = honestLength dom := by
  rw [length_payOf, Ix.atomsLength_eq hs]

/-- **The candidates for an input belong to users with one parameter, and each of these users has
at most one of them.** -/
theorem Cand.parameter_eq {pk : Fin N → PublicKey} {x : D} {b b' : Node N}
    (hb : Cand pk x b) (hb' : Cand pk x b') :
    (pk b.1).parameter = (pk b'.1).parameter ∧ (b.1 = b'.1 → b = b') := by
  obtain ⟨u, k⟩ := b
  obtain ⟨u', k'⟩ := b'
  obtain ⟨hk, T, hT, hP⟩ := hb
  obtain ⟨hk', T', hT', hP'⟩ := hb'
  have h : build T (u, k) = build T' (u', k') := hT.trans hT'.symm
  dsimp only at hP hP' ⊢
  rcases k with d | i | m
  · exact absurd hk (by simp)
  · rcases k' with d' | i' | m'
    · exact absurd hk' (by simp)
    · rcases hs : i.site with ⟨read, dom⟩ | dom <;>
        rcases hs' : i'.site with ⟨read', dom'⟩ | dom'
      · rw [build_derive T u hs, build_derive T' u' hs'] at h
        obtain ⟨hpar, rfl, -⟩ := keygenInput_injective (Sum.inr.inj h)
        refine ⟨hP.symm.trans (hpar.trans hP'), fun hu => ?_⟩
        subst hu
        rw [Ix.eq_of_derive hs hs']
      · rw [build_derive T u hs, build_tweak T' u' hs'] at h
        exact absurd h (by simp)
      · rw [build_tweak T u hs, build_derive T' u' hs'] at h
        exact absurd h (by simp)
      · rw [build_tweak T u hs, build_tweak T' u' hs'] at h
        obtain ⟨hf, hpar, hpay⟩ := tweakableInput_injective (Sum.inl.inj h)
        refine ⟨hP.symm.trans (hpar.trans hP'), fun hu => ?_⟩
        subst hu
        rcases Ix.eq_of_fields hs hs' hf with rfl | ⟨key, c, c', rfl, rfl⟩
        · rfl
        · rw [counter_eq_of_payOf hpay]
    · exfalso
      rcases hs : i.site with ⟨read, dom⟩ | dom
      · rw [build_derive T u hs] at h
        exact absurd h (by simp [build])
      · rw [build_tweak T u hs] at h
        exact randomizer_ne_tweakable_honest _ _ _ _ _ _ (length_payOf_site T u hs)
          (Sum.inl.inj h).symm
  · rcases k' with d' | i' | m'
    · exact absurd hk' (by simp)
    · exfalso
      rcases hs : i'.site with ⟨read, dom⟩ | dom
      · rw [build_derive T' u' hs] at h
        exact absurd h (by simp [build])
      · rw [build_tweak T' u' hs] at h
        exact randomizer_ne_tweakable_honest _ _ _ _ _ _ (length_payOf_site T' u' hs)
          (Sum.inl.inj h)
    · obtain ⟨-, hpar, hm⟩ := randomizerHashInput_injective (Sum.inl.inj h)
      refine ⟨hP.symm.trans (hpar.trans hP'), fun hu => ?_⟩
      change u = u' at hu
      subst hu
      rw [hm]

/-! ## The cost of a hash call -/

/-- A guess at a coordinate that an input is made of is right with probability at most
`2^-160`. -/
theorem inv_card_le_of_mem_insOf {b : Node N} {c : Coord N} (hc : c ∈ insOf b) :
    1 / (Fintype.card (Val c) : ℝ≥0∞) ≤ 1 / 2 ^ 160 := by
  have h256 : (1 : ℝ≥0∞) / 2 ^ 256 ≤ 1 / 2 ^ 160 :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) 1
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · simp only [insOf, List.mem_singleton] at hc
    subst hc
    rw [card_seedC]
    exact h256
  · rcases hs : i.site with ⟨read, dom⟩ | dom
    · rw [insOf_derive u hs] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [card_paramC]
      · rw [card_seedC]
        exact h256
    · rw [insOf_tweak u hs] at hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨jt, hjt, rfl⟩
      · rw [card_paramC]
      · rw [card_partC_of_width (b := ixNode u jt.1) (t := jt.2)
          (Ix.width_of_mem_atoms (mem_atomReads.mp hjt))]
  · simp only [insOf, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [card_paramC]
    · rw [card_prfC]
      exact h256

variable {pk : Fin N → PublicKey} {known : ∀ c : Coord N, Option (Val c)}

/-- The input of a node that is not a key derivation starts with its user's parameter. -/
theorem exists_insOf_cons {u : Fin N} {k : Ix ⊕ Message} :
    ∃ rest, insOf ((u, .inr k) : Node N) = paramC u :: rest := by
  rcases k with i | m
  · rcases hs : i.site with ⟨read, dom⟩ | dom
    · exact ⟨_, insOf_derive u hs⟩
    · exact ⟨_, insOf_tweak u hs⟩
  · exact ⟨_, rfl⟩

open Classical in
/-- The cost of a node as a candidate for an input: a guess at a seed for a key derivation, and
guesses at parts of at least `n` bytes for a node that can hash the input under the parameter of
its user. -/
theorem nodeCost_le (h : KnownParams pk known) (x : D) (b : Node N) :
    (builder N).nodeCost known x b ≤
      (if b.2.isLeft = true then 1 / 2 ^ 256 else 0) + (if Cand pk x b then 1 / 2 ^ 160 else 0) := by
  unfold Builder.nodeCost
  rcases hcl : (builder N).claimsAt b x with _ | cl
  · exact zero_le
  · obtain ⟨T, hT, rfl⟩ := (builder N).claimsAt_eq_some hcl
    change failCost known ((insOf b).map fun c => ⟨c, T c⟩) ≤ _
    obtain ⟨u, (d | k)⟩ := b
    · refine le_trans (failCost_le known _ (1 / 2 ^ 256) fun e he => ?_) ?_
      · simp only [insOf, List.map_cons, List.map_nil, List.mem_singleton] at he
        subst he
        exact (congrArg (fun c : ℝ≥0∞ => 1 / c) (card_seedC u)).le
      · simp
    · by_cases hP : param T u = (pk u).parameter
      · have hc : Cand pk x (u, .inr k) := ⟨rfl, T, hT, hP⟩
        rw [ite_eq_left hc]
        refine le_trans (failCost_le known _ (1 / 2 ^ 160) fun e he => ?_) le_add_self
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
        exact inv_card_le_of_mem_insOf hc
      · obtain ⟨rest, hrest⟩ := exists_insOf_cons (u := u) (k := k)
        have hne : ¬ known (paramC u) = some (T (paramC u)) := by
          rw [h.params u]
          exact fun heq => hP (Option.some.inj heq).symm
        rw [hrest, List.map_cons, failCost, ite_eq_right hne, guessCost,
          ite_eq_left (by rw [h.params u]; rfl)]
        exact zero_le

/-- The key derivations of the users: `N` of them. -/
theorem sum_isLeft (a : ℝ≥0∞) :
    ∑ b : Node N, (if b.2.isLeft = true then a else 0) = N * a := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : Fin N,
      ∑ k : Unit ⊕ Ix ⊕ Message, (if ((u, k) : Node N).2.isLeft = true then a else 0) = a := by
    intro u
    rw [Fintype.sum_sum_type]
    simp only [Sum.isLeft_inl, Sum.isLeft_inr, ite_true, Bool.false_eq_true, ite_false,
      Finset.sum_const_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Looking for the node of an input costs at most `N / 2^256 + sharing pk / 2^160`**: one seed
guess for every key derivation, and one candidate for every user with the parameter of the
input. -/
theorem findCost_le (h : KnownParams pk known) (x : D) :
    findCost known ((builder N).graph.claims x) ≤ N / 2 ^ 256 + sharing pk / 2 ^ 160 := by
  classical
  refine ((builder N).findCost_le known x).trans ?_
  refine (Finset.sum_le_sum fun b _ => nodeCost_le h x b).trans ?_
  rw [Finset.sum_add_distrib, sum_isLeft, mul_one_div]
  refine add_le_add le_rfl ?_
  refine (sum_le_sharing pk _ _ (fun b => by split_ifs <;> simp) fun b b' hb hb' =>
    Cand.parameter_eq (by_contra fun hc => hb (ite_eq_right hc))
      (by_contra fun hc => hb' (ite_eq_right hc))).trans (le_of_eq (mul_one_div _ _))

/-- A target that costs something is that of a node of a user whose parameter the input names,
at the address that aims at a part of the node. -/
theorem siteCost_ne_zero (h : KnownParams pk known) {x : D} {y : Rng} {b : Node N}
    (hb : (builder N).siteCost known x y b ≠ 0) :
    ∃ (u : Fin N) (i : Ix) (dom : HashDomain) (payload : HashInput) (t : Tag), b = ixNode u i ∧
      dom.InRange ∧ x = .inl (tweakableHashInput (pk u).parameter dom payload) ∧
      aim dom = some (i, t) := by
  unfold Builder.siteCost at hb
  rcases htg : (builder N).target b x y with _ | tg
  · rw [htg] at hb
    exact absurd rfl hb
  · rw [htg] at hb
    have htg' : target b x y = some tg := htg
    obtain ⟨u, ⟨⟩ | i | m⟩ := b
    · exact absurd htg' (by simp [target])
    · rcases x with x | x
      · obtain ⟨P, dom, payload, t, hdom, -, hx, haim, rfl⟩ := target_eq_some htg'
        by_cases hP : P = (pk u).parameter
        · subst hP
          exact ⟨u, i, dom, payload, t, rfl, hdom, by rw [hx], haim⟩
        · exfalso
          refine hb ?_
          have hne : ¬ known (paramC u) = some P := by
            rw [h.params u]
            exact fun heq => hP (Option.some.inj heq).symm
          change failCost known [⟨paramC u, P⟩, _] = 0
          rw [failCost]
          dsimp only
          split
          · exact absurd ‹_› hne
          · rw [guessCost]
            split
            · rfl
            · rename_i hk
              rw [h.params u] at hk
              exact absurd rfl hk
      · exact absurd htg' (by simp [target])
    · exact absurd htg' (by simp [target])

/-- An answer to an input with an address aims at a part of one node per user at most. -/
theorem eq_of_aim {P P' : PublicParameter} {dom dom' : HashDomain} {payload payload' : HashInput}
    {i i' : Ix} {t t' : Tag} (hdom : dom.InRange) (hdom' : dom'.InRange)
    (hx : tweakableHashInput P dom payload = tweakableHashInput P' dom' payload')
    (haim : aim dom = some (i, t)) (haim' : aim dom' = some (i', t')) :
    P = P' ∧ i = i' ∧ t = t' := by
  obtain ⟨hf, hP, -⟩ := tweakableInput_injective hx
  obtain rfl := hashFields_injective hdom hdom' hf
  rw [haim] at haim'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj haim')
  exact ⟨hP, rfl, rfl⟩

/-- **Checking the targets of an answer costs at most `sharing pk / 2^160`**: one target for every
user with the parameter of the input. -/
theorem targetCost_le (h : KnownParams pk known) (x : D) (y : Rng) :
    targetCost known ((builder N).graph.targets x y) ≤ sharing pk / 2 ^ 160 := by
  rw [(builder N).targetCost_eq known x y]
  refine (sum_le_sharing pk _ _ (fun b => ?_) fun b b' hb hb' => ?_).trans
    (le_of_eq (mul_one_div _ _))
  · unfold Builder.siteCost
    rcases htg : (builder N).target b x y with _ | tg
    · exact zero_le
    · have htg' : target b x y = some tg := htg
      refine failCost_le known tg _ fun e he => ?_
      obtain ⟨u, ⟨⟩ | i | m⟩ := b
      · exact absurd htg' (by simp [target])
      · rcases x with x | x
        · obtain ⟨P, dom, payload, t, -, -, -, haim, rfl⟩ := target_eq_some htg'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact (congrArg (fun c : ℝ≥0∞ => 1 / c) (card_paramC u)).le
          · exact (congrArg (fun c : ℝ≥0∞ => 1 / c)
              (card_partC_of_width (b := ixNode u i) (t := t) (width_of_aim haim))).le
        · exact absurd htg' (by simp [target])
      · exact absurd htg' (by simp [target])
  · obtain ⟨u, i, dom, payload, t, rfl, hdom, hx, haim⟩ := siteCost_ne_zero h hb
    obtain ⟨u', i', dom', payload', t', rfl, hdom', hx', haim'⟩ := siteCost_ne_zero h hb'
    obtain ⟨hP, rfl, -⟩ := eq_of_aim hdom hdom' (Sum.inl.inj (hx.symm.trans hx')) haim haim'
    refine ⟨hP, fun hu => ?_⟩
    change u = u' at hu
    subst hu
    rfl

/-- **A hash call costs at most `2 N / 2^256 + 2 · sharing pk / 2^160`.** (The bound needs
`N / 2^256` only; the factor `2` keeps the form of the plan.) -/
theorem cost_le_of_mem_lazyHash {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (h : KnownParams pk z.2.known) {x : D}
    {w : Rng × State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (hw : w ∈ support ((lazyHash (builder N).graph x).run z)) :
    w.2.2.cost ≤ z.2.cost + (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 160) := by
  obtain ⟨s, hs⟩ := z
  have hfind : findCost hs.known ((builder N).graph.claims x) ≤ 2 * N / 2 ^ 256 + sharing pk / 2 ^ 160 :=
    (findCost_le h x).trans (add_le_add (ENNReal.div_le_div_right
      (le_mul_of_one_le_left zero_le (by norm_num)) _) le_rfl)
  have htwo : 2 * (sharing pk : ℝ≥0∞) / 2 ^ 160 =
      sharing pk / 2 ^ 160 + sharing pk / 2 ^ 160 := by
    rw [← ENNReal.add_div, two_mul]
  rw [lazyHash_run] at hw
  rcases hlog : s.log x with _ | y
  · rw [hlog] at hw
    rcases hfindL : findL hs.known ((builder N).graph.claims x) with _ | b
    · dsimp only at hw
      rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      change hs.cost + (findCost hs.known ((builder N).graph.claims x) +
        targetCost hs.known ((builder N).graph.targets x r.1)) ≤ _
      rw [htwo, ← add_assoc (2 * (N : ℝ≥0∞) / 2 ^ 256)]
      exact add_le_add le_rfl (add_le_add hfind (targetCost_le h x r.1))
    · dsimp only at hw
      rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      obtain ⟨-, -, hcost, -⟩ := of_mem_support_readAll_lazy _ _ _ r hr
      change r.2.cost ≤ _
      rw [hcost]
      change hs.cost + findCost hs.known ((builder N).graph.claims x) ≤ _
      exact add_le_add le_rfl (hfind.trans (add_le_add le_rfl (by rw [htwo]; exact le_self_add)))
  · rw [hlog] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact le_self_add

/-! ## The flag -/

/-- The first `n` bytes of the Keccak-256 component of a uniform answer are uniform. -/
theorem average_truncateHash (f : Digest → ℝ≥0∞) :
    average (fun y : Rng => f (truncateHash y.1)) = average f := by
  rw [average_prod]
  simp only [average_const]
  rw [← average_equiv loHiEquiv.symm, average_prod]
  simp only [truncateHash_loHiEquiv_symm, average_const]

/-- A uniform hash value is a given one with probability `2^-160`. -/
theorem average_eq_digest (d : Digest) :
    average (fun v : Digest => if v = d then (1 : ℝ≥0∞) else 0) = 1 / 2 ^ 160 := by
  rw [average_indicator, Finset.filter_eq', ite_eq_left (Finset.mem_univ _), Finset.card_singleton,
    show Fintype.card Digest = 2 ^ digestBits from Fintype.card_bitVec _, digestBits_eq]
  norm_num

/-- A revealed part of the answer of a node, as a hash value. -/
def knownPart (known : ∀ c : Coord N, Option (Val c)) (b : Node N) (t : Tag) : Option Digest :=
  (known (partC b t)).map fun v : BitVec (width b t) => asDigest v

/-- A target that an answer meets is that of a node of a user whose parameter the input names: the
aimed part of the node is revealed, and it is the first `n` bytes of the answer. -/
theorem anyL_spec (h : KnownParams pk known) {x : D} {y : Rng}
    (hy : anyL known ((builder N).graph.targets x y) = true) :
    ∃ (u : Fin N) (i : Ix) (dom : HashDomain) (payload : HashInput) (t : Tag), dom.InRange ∧
      x = .inl (tweakableHashInput (pk u).parameter dom payload) ∧ aim dom = some (i, t) ∧
      known (partC (ixNode u i) t) = some (ofDigest (truncateHash y.1)) := by
  obtain ⟨b, tg, htg, hall⟩ := ((builder N).anyL_eq_true known x y).mp hy
  have htg' : target b x y = some tg := htg
  obtain ⟨u, ⟨⟩ | i | m⟩ := b
  · exact absurd htg' (by simp [target])
  · rcases x with x | x
    · obtain ⟨P, dom, payload, t, hdom, -, hx, haim, rfl⟩ := target_eq_some htg'
      have h0 : known (paramC u) = some P := hall ⟨paramC u, P⟩ (by simp)
      have h1 := hall ⟨partC (ixNode u i) t, ofDigest (truncateHash y.1)⟩ (by simp)
      have hP : (pk u).parameter = P := Option.some.inj ((h.params u).symm.trans h0)
      subst hP
      exact ⟨u, i, dom, payload, t, hdom, by rw [hx], haim, h1⟩
    · exact absurd htg' (by simp [target])
  · exact absurd htg' (by simp [target])

/-- **A fresh answer meets a target with probability at most `sharing pk / 2^160`**: one target
for every user with the parameter of the input, each the first `n` bytes of the answer. -/
theorem average_anyL_le (h : KnownParams pk known) (x : D) :
    average (fun y : Rng =>
      if anyL known ((builder N).graph.targets x y) = true then (1 : ℝ≥0∞) else 0) ≤
      sharing pk / 2 ^ 160 := by
  classical
  by_cases hex : ∃ y, anyL known ((builder N).graph.targets x y) = true
  · obtain ⟨y₀, hy₀⟩ := hex
    obtain ⟨u₀, i₀, dom₀, payload₀, t₀, hdom₀, hx₀, haim₀, -⟩ := anyL_spec h hy₀
    have hy : ∀ y, anyL known ((builder N).graph.targets x y) = true →
        ∃ u, (pk u).parameter = (pk u₀).parameter ∧
          knownPart known (ixNode u i₀) t₀ = some (truncateHash y.1) := by
      intro y hy
      obtain ⟨u, i, dom, payload, t, hdom, hx, haim, hk⟩ := anyL_spec h hy
      obtain ⟨hP, rfl, rfl⟩ :=
        eq_of_aim hdom hdom₀ (Sum.inl.inj (hx.symm.trans hx₀)) haim haim₀
      refine ⟨u, hP, ?_⟩
      unfold knownPart
      rw [hk, Option.map_some]
      exact congrArg some ((asDigest_eq_iff (width_of_aim haim) _ _).mpr rfl)
    refine (average_mono (g := fun y : Rng =>
      ∑ u ∈ Finset.univ.filter (fun u => (pk u).parameter = (pk u₀).parameter),
        if truncateHash y.1 = (knownPart known (ixNode u i₀) t₀).getD 0
          then (1 : ℝ≥0∞) else 0)
      fun y => ?_).trans ?_
    · split_ifs with h1
      · obtain ⟨u, hu, hk⟩ := hy y h1
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))
        rw [hk, Option.getD_some, ite_eq_left rfl]
      · exact zero_le
    · rw [average_sum_finset]
      refine (Finset.sum_le_sum fun u _ => ((average_truncateHash fun d =>
        if d = (knownPart known (ixNode u i₀) t₀).getD 0 then (1 : ℝ≥0∞) else 0).le.trans
          (average_eq_digest _).le)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (card_parameter_le pk _)) _
  · refine (average_mono fun y => ?_).trans ((average_const 0).le.trans zero_le)
    rw [ite_eq_right fun hy => hex ⟨y, hy⟩]

/-- **A hash call sets the flag with probability at most `sharing pk / 2^160`.** -/
theorem expectedValue_flag_lazyHash_le
    {z : State D Rng × HState (Coord N) (Val (N := N)) D Rng}
    (h : KnownParams pk z.2.known) (hz : Fresh z) (x : D) :
    expectedValue ((lazyHash (builder N).graph x).run z)
        (fun w => if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) ≤
      (if z.1.flag = true then 1 else 0) + sharing pk / 2 ^ 160 := by
  obtain ⟨s, hs⟩ := z
  rcases hlog : s.log x with _ | y
  · rcases hfindL : findL hs.known ((builder N).graph.claims x) with _ | b
    · rw [expectedValue_lazyHash_fresh _ hlog hfindL (hz x hlog)]
      refine (average_mono fun y => ?_).trans ((average_add _ _).le.trans
        (add_le_add (average_const _).le (average_anyL_le h x)))
      change (if (s.flag || anyL hs.known ((builder N).graph.targets x y)) = true
        then (1 : ℝ≥0∞) else 0) ≤ _
      cases s.flag <;> cases anyL hs.known ((builder N).graph.targets x y) <;> simp
    · refine (expectedValue_le_of_mem_support fun w hw => ?_).trans le_self_add
      rw [lazyHash_run, hlog] at hw
      dsimp only at hw
      rw [hfindL] at hw
      simp only [support_map, Set.mem_image] at hw
      obtain ⟨r, -, rfl⟩ := hw
      exact le_rfl
  · rw [lazyHash_run_logged _ hlog, expectedValue_pure]
    exact le_self_add

end leanSphincs.MultiUser.Core

end
