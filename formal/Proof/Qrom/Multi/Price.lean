module

public import Proof.Quantum.Expectation.Certified
public import Proof.Quantum.Curves.Rates
public import Proof.MultiUser.Reduction.Bits

@[expose] public section

/-!
# Exact and certified initial forecast prices

**The price/coverMax bridge.** The FORS price of a list of disclosed kept views is exactly the
classical covered fraction `Cover.coveredFraction Fors.Covers h b`, with denominator
`2^h · 2^(k a)`: the price multiplies the uniform covered fraction among the `2^b` kept indices by
the landing factor `2^(b - h)` already (`price_eq_coveredFraction`). Hence the expected maximum
price over `N` independent streams of `r` views is `Cover.coverMax` (`coverMax_eq`), not the
maximum of the expectations.

**Initial prices.** For a profile `p`, population `n` and total signing cap `B`, with
`s = p.limit` and `t = min B (n * 2^27)`:

* `poolPrice p n B = streamPrice t`, the pooled forecast;
* `sepPrice p n = coverMax Fors.Covers 30 b n s`, the separate forecast (17 trees of height 10);
* `forecastPrice = min poolPrice sepPrice`, the exact forecast minimum `d★`;
* `certPrice`, the certified majorant: `0` at `t = 0`, `Curves.priceBound p` for `0 < t ≤ s`, the
  tier constant `tierPrice p (tierAt n)` for `t > s` and `n ≤ 2^40`, else `d★` itself.

`forecastPrice_le_certPrice` is the refined comparison, `certPrice_le_tierPrice` the comparison
with every tier constant above the population, `certPrice_shared`/`certPrice_perUser` the
evaluations at the policy endpoints, and `certPrice_mono` the monotonicity in the cap for
`n ≤ 2^40`. No monotonicity across the last tier and the symbolic fallback is claimed.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open Spec Security ForsPrice Quantum.Expectation Base.Domination

/-! ## The bridge -/

section Bridge

variable [Params]

theorem coverAll_iff_covers (target : View) (l : List View) :
    CoverAll target (l : Multiset View) ↔
      MultiUser.Fors.Covers (MultiUser.Cover.openedAt l target.1) target.2 := by
  simp only [CoverAll, TreeCovered, MultiUser.Fors.Covers, MultiUser.Cover.openedAt,
    Multiset.mem_coe, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro h κ
    obtain ⟨v, hv, h1, h2⟩ := h κ
    exact ⟨v.2, ⟨v, ⟨hv, h1⟩, rfl⟩, h2⟩
  · rintro h κ
    obtain ⟨_, ⟨v, ⟨hv, h1⟩, rfl⟩, h2⟩ := h κ
    exact ⟨v, hv, h1, h2⟩

/-- **The price is the classical covered fraction**, landing included. -/
theorem price_eq_coveredFraction (l : List View) :
    price (l : Multiset View) =
      MultiUser.Cover.coveredFraction (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
        totalHeight subtreeHeight l := by
  classical
  have hsum : ∑ t, witness t (l : Multiset View) =
      ((Finset.univ.filter fun digest : View =>
        MultiUser.Fors.Covers (MultiUser.Cover.openedAt l digest.1) digest.2).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold witness
    by_cases h : CoverAll t (l : Multiset View)
    · rw [ite_eq_left h, ite_eq_left ((coverAll_iff_covers t l).1 h), Nat.cast_one]
    · rw [ite_eq_right h, ite_eq_right (mt (coverAll_iff_covers t l).2 h), Nat.cast_zero]
  have hcard : ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞) *
      (Fintype.card View : ℝ≥0∞) = 2 ^ totalHeight * (Fintype.card (FTree → FLeaf) : ℝ≥0∞) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
      subtree_size_mul]
    push_cast
    rfl
  unfold price landing freshAvg MultiUser.Cover.coveredFraction
  rw [hsum, Finset.card_univ, ← mul_assoc,
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    hcard, div_eq_mul_inv, mul_comm]

theorem average_eq_avg {α : Type} [Fintype α] (f : α → ℝ≥0∞) :
    MultiUser.Cover.average f = avg f := by
  rw [MultiUser.Cover.average, avg, div_eq_mul_inv, mul_comm]

/-- **The expected maximum price is `coverMax`.** -/
theorem coverMax_eq (N r : ℕ) :
    MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
        totalHeight subtreeHeight N r =
      avg fun digests : Fin N → Fin r → View =>
        ⨆ u, price (List.ofFn (digests u) : Multiset View) := by
  rw [MultiUser.Cover.coverMax, average_eq_avg]
  simp only [price_eq_coveredFraction]

theorem price_zero : price (0 : Multiset View) = 0 := by
  have hw : ∀ t : View, witness t 0 = 0 := fun t => by
    unfold witness
    refine ite_eq_right fun h => ?_
    obtain ⟨v, hv, _⟩ := h ⟨0, Params.forsTrees_pos⟩
    exact Multiset.notMem_zero v hv
  unfold price
  simp only [hw]
  unfold freshAvg
  simp

theorem streamPrice_zero : streamPrice 0 = 0 := by
  unfold streamPrice disclosedOf
  simp only [List.ofFn_zero, Multiset.coe_nil, price_zero]
  unfold freshAvg
  simp

end Bridge

/-! ## Profile prices -/

/-- The kept height of a profile, out of 30. -/
def keptBits : Profile → ℕ
  | .standard => 20
  | .automated => 30

theorem limit_pos (p : Profile) : 0 < p.limit := by cases p <;> decide

theorem limit_le_room (p : Profile) : p.limit ≤ 2^27 := by cases p <;> decide

/-- The pooled initial price: one stream of `t = min B (n * 2^27)` views. -/
noncomputable def poolPrice (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  letI := p.params
  streamPrice (min B (n * 2^27))

/-- The separate initial price: the expected maximum over `n` streams of `s` views. -/
noncomputable def sepPrice (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := 17) (a := 10)) 30 (keptBits p) n p.limit

/-- The exact forecast minimum `d★`. -/
noncomputable def forecastPrice (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  min (poolPrice p n B) (sepPrice p n)

theorem sepPrice_eq (p : Profile) (n : ℕ) :
    letI := p.params
    sepPrice p n = avg fun digests : Fin n → Fin p.limit → View =>
      ⨆ u, price (List.ofFn (digests u) : Multiset View) := by
  cases p
  · exact @coverMax_eq standardUsersKey n _
  · exact @coverMax_eq automatedUsersKey n _

/-- The pooled price is monotone in the cap. -/
theorem poolPrice_mono (p : Profile) (n : ℕ) : Monotone (poolPrice p n) := fun _ _ h =>
  @streamPrice_mono p.params _ _ (min_le_min_right _ h)

theorem forecastPrice_mono (p : Profile) (n : ℕ) : Monotone (forecastPrice p n) := fun _ _ h =>
  min_le_min_right _ (poolPrice_mono p n h)

theorem forecastPrice_le_poolPrice (p : Profile) (n B : ℕ) : forecastPrice p n B ≤ poolPrice p n B :=
  min_le_left _ _

theorem forecastPrice_le_sepPrice (p : Profile) (n B : ℕ) : forecastPrice p n B ≤ sepPrice p n :=
  min_le_right _ _

/-- **Case split on the two forecasts.** A bound monotone in the price that holds at both
expectations holds at their minimum. -/
theorem le_of_forecastPrice {f : ℝ≥0∞ → ℝ≥0∞} {x : ℝ≥0∞} (p : Profile) (n B : ℕ)
    (hpool : x ≤ f (poolPrice p n B)) (hsep : x ≤ f (sepPrice p n)) : x ≤ f (forecastPrice p n B) := by
  unfold forecastPrice
  rcases min_choice (poolPrice p n B) (sepPrice p n) with h | h <;> rw [h]
  exacts [hpool, hsep]

/-- The simple fallback: the forecast price is at most one landing. -/
theorem forecastPrice_le_landing (p : Profile) (n B : ℕ) :
    forecastPrice p n B ≤ @landing p.params := by
  let := p.params
  refine (forecastPrice_le_poolPrice p n B).trans ?_
  unfold poolPrice streamPrice
  exact (freshAvg_mono _ fun s _ => price_le_landing _).trans_eq (freshAvg_const _ Finset.univ_nonempty _)

theorem forecastPrice_ne_top (p : Profile) (n B : ℕ) : forecastPrice p n B ≠ ⊤ :=
  ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (@landing_le_one p.params))
    (forecastPrice_le_landing p n B)

/-- One stream of at most `s` views has at most the single-key certified price. -/
theorem poolPrice_le_priceBound (p : Profile) {n B : ℕ} (ht : min B (n * 2^27) ≤ p.limit) :
    poolPrice p n B ≤ Curves.priceBound p := by
  cases p
  · exact streamPrice_standard_le_of_le ht
  · exact streamPrice_automated_le_of_le ht

theorem poolPrice_zero (p : Profile) {n B : ℕ} (ht : min B (n * 2^27) = 0) : poolPrice p n B = 0 := by
  unfold poolPrice
  rw [ht]
  exact @streamPrice_zero p.params

/-! ## Tier constants -/

/-- The numerators of the tier table. -/
def tierNum : Profile → Fin 4 → ℕ
  | .standard => ![728, 622, 719, 564]
  | .automated => ![680, 710, 595, 807]

/-- The binary exponents of the tier table. -/
def tierExp : Profile → Fin 4 → ℕ
  | .standard => ![154, 148, 144, 140]
  | .automated => ![155, 151, 147, 144]

/-- The certified expected maximum price at most `2^(10 (k+1))` users above one key's cap. -/
noncomputable def tierPrice (p : Profile) (k : Fin 4) : ℝ≥0∞ :=
  (tierNum p k : ℝ≥0∞) / (1000 * 2 ^ tierExp p k)

theorem tierPrice_eq_ofReal (p : Profile) (k : Fin 4) :
    tierPrice p k = ENNReal.ofReal ((tierNum p k : ℝ) / 1000 / 2 ^ tierExp p k) := by
  rw [tierPrice, div_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem tierPrice_ne_top (p : Profile) (k : Fin 4) : tierPrice p k ≠ ⊤ := by
  rw [tierPrice_eq_ofReal]
  exact ENNReal.ofReal_ne_top

/-- The tier containing a population: the least `ν ∈ {10,20,30,40}` with `n ≤ 2^ν`, saturated. -/
def tierAt (n : ℕ) : Fin 4 :=
  if n ≤ 2 ^ 10 then 0 else if n ≤ 2 ^ 20 then 1 else if n ≤ 2 ^ 30 then 2 else 3

theorem tier_index {n : ℕ} {k : Fin 4} (hn : n ≤ 2 ^ (10 * (k.val + 1))) {j : ℕ}
    (h : ¬n ≤ 2 ^ (10 * j)) : j ≤ k.val := by
  by_contra hk
  exact h (hn.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem tierAt_le {n : ℕ} {k : Fin 4} (hn : n ≤ 2 ^ (10 * (k.val + 1))) : tierAt n ≤ k := by
  unfold tierAt
  split_ifs with h1 h2 h3
  · exact Fin.zero_le _
  · exact Fin.mk_le_mk.2 (tier_index hn (j := 1) h1)
  · exact Fin.mk_le_mk.2 (tier_index hn (j := 2) h2)
  · exact Fin.mk_le_mk.2 (tier_index hn (j := 3) h3)

theorem le_users_tierAt {n : ℕ} (hn : n ≤ 2 ^ 40) : n ≤ 2 ^ (10 * ((tierAt n).val + 1)) := by
  unfold tierAt
  split_ifs <;> assumption

theorem tierAt_users (k : Fin 4) : tierAt (2 ^ (10 * (k.val + 1))) = k := by
  fin_cases k <;> decide

theorem tierPrice_mono (p : Profile) : Monotone (tierPrice p) := by
  intro i j hij
  simp only [tierPrice_eq_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  cases p <;> fin_cases i <;> fin_cases j <;> simp_all [tierNum, tierExp] <;> norm_num

theorem priceBound_le_tierPrice (p : Profile) (k : Fin 4) : Curves.priceBound p ≤ tierPrice p k := by
  refine le_trans ?_ (tierPrice_mono p (Fin.zero_le k))
  rw [tierPrice_eq_ofReal]
  cases p <;> refine ENNReal.ofReal_le_ofReal ?_ <;> norm_num [tierNum, tierExp]

/-- **The separate price below every tier constant**, from the read-only classical certificates
`MultiUser.Core.coverMax_{standard,automated}_users{10,20,30,40}`. -/
theorem sepPrice_le_tierPrice (p : Profile) (k : Fin 4) {n : ℕ} (hn : n ≤ 2 ^ (10 * (k.val + 1))) :
    sepPrice p n ≤ tierPrice p k := by
  rw [tierPrice_eq_ofReal]
  cases p <;> fin_cases k <;> unfold sepPrice keptBits <;> simp only [tierNum, tierExp] at hn ⊢
  · exact (MultiUser.Core.coverMax_standard_users10 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_standard_users20 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_standard_users30 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_standard_users40 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_automated_users10 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_automated_users20 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_automated_users30 n hn).trans_eq (by simp)
  · exact (MultiUser.Core.coverMax_automated_users40 n hn).trans_eq (by simp)

/-! ## The certified price -/

/-- **The certified initial price**, a majorant of `d★`. -/
noncomputable def certPrice (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  if min B (n * 2^27) = 0 then 0
  else if min B (n * 2^27) ≤ p.limit then Curves.priceBound p
  else if n ≤ 2 ^ 40 then tierPrice p (tierAt n)
  else forecastPrice p n B

/-- **The refined comparison**: the exact forecast minimum is below the certified price. -/
theorem forecastPrice_le_certPrice (p : Profile) (n B : ℕ) :
    forecastPrice p n B ≤ certPrice p n B := by
  unfold certPrice
  split_ifs with h0 h1 h2
  · exact (forecastPrice_le_poolPrice p n B).trans (poolPrice_zero p h0).le
  · exact (forecastPrice_le_poolPrice p n B).trans (poolPrice_le_priceBound p h1)
  · exact (forecastPrice_le_sepPrice p n B).trans (sepPrice_le_tierPrice p _ (le_users_tierAt h2))
  · exact le_rfl

theorem certPrice_le_tierPrice_of_le (p : Profile) {n : ℕ} (B : ℕ) (hn : n ≤ 2 ^ 40) :
    certPrice p n B ≤ tierPrice p (tierAt n) := by
  unfold certPrice
  split_ifs
  · exact zero_le
  · exact priceBound_le_tierPrice p _
  · exact le_rfl

/-- **Comparison with every tier constant above the population**, for every cap. -/
theorem certPrice_le_tierPrice (p : Profile) (k : Fin 4) {n : ℕ} (hn : n ≤ 2 ^ (10 * (k.val + 1)))
    (B : ℕ) : certPrice p n B ≤ tierPrice p k :=
  (certPrice_le_tierPrice_of_le p B (hn.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans
    (tierPrice_mono p (tierAt_le hn))

theorem certPrice_ne_top (p : Profile) (n B : ℕ) : certPrice p n B ≠ ⊤ := by
  unfold certPrice
  split_ifs
  · exact ENNReal.zero_ne_top
  · cases p <;> exact ENNReal.ofReal_ne_top
  · exact tierPrice_ne_top p _
  · exact forecastPrice_ne_top p n B

/-- **Shared endpoint**: `t = s` and the single-key certificate. -/
theorem certPrice_shared (p : Profile) {n : ℕ} (hn : 0 < n) : certPrice p n p.limit = Curves.priceBound p := by
  have ht : min p.limit (n * 2^27) = p.limit := min_eq_left ((limit_le_room p).trans (Nat.le_mul_of_pos_left _ hn))
  unfold certPrice
  rw [ht, ite_eq_right (limit_pos p).ne', ite_eq_left le_rfl]

/-- **Per-user endpoint** at `2^(10 (k+1))` users: the tier constant. -/
theorem certPrice_perUser (p : Profile) (k : Fin 4) :
    certPrice p (2 ^ (10 * (k.val + 1))) (2 ^ (10 * (k.val + 1)) * p.limit) = tierPrice p k := by
  have h1 : 1 < 2 ^ (10 * (k.val + 1)) := Nat.one_lt_two_pow (by omega)
  have hs := limit_pos p
  unfold certPrice
  rw [min_eq_left (Nat.mul_le_mul_left _ (limit_le_room p)), ite_eq_right (Nat.mul_ne_zero (by positivity) hs.ne'),
    ite_eq_right (not_le.2 (lt_mul_left hs h1)),
    ite_eq_left (Nat.pow_le_pow_right (by norm_num) (by omega)), tierAt_users]

/-- **Monotone in the cap** below `2^40` users. -/
theorem certPrice_mono (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) : Monotone (certPrice p n) := by
  intro B B' hB
  have ht : min B (n * 2^27) ≤ min B' (n * 2^27) := min_le_min_right _ hB
  unfold certPrice
  split_ifs <;> first
    | exact zero_le
    | exact le_rfl
    | exact priceBound_le_tierPrice p _
    | omega

end leanSphincs.QuantumGame.Multi
