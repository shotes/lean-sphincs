module

public import Proof.MultiUser.Reduction.LazyCover
public import Proof.MultiUser.Reduction.EncGame
public import Proof.MultiUser.Reduction.EncClash
public import Proof.MultiUser.Reduction.Count
public import Proof.MultiUser.Reduction.ForgeryBound
public import Proof.MultiUser.Simulator.RevealLaw

@[expose] public section

/-!
# The bound of the game of `N` keys

The game with revealed keys, under the lazy table, ends in `Event r` or pays for its guesses with
probability at most (`expectedValue_event_cost_le`)

* `qH · coverMax + qH · 2 / 2^160`: the digest of the forgery is covered
  (`expectedValue_coverHit_le` with `lazyLaws` and `lazyGameLaws`);
* `qH · sharing / 2^160`: an answer of the random oracle met a target (the flag);
* `qH · sharing / 2^160`: a signed encoding has a collision;
* `qH · (2N / 2^256 + 2 · sharing / 2^160)`: the cost of the guesses at hidden values;

where `sharing = 1 + sharedPairs` for the revealed public keys. The revealed public keys have the
parameters of a uniform table, so the expected number of pairs of users with the same parameter is
at most `N (N - 1) / 2 / 2^160` (`expectedValue_sharedPairs_le`). Together:
`qH · (coverMax + 6 / 2^160 + 2N / 2^256) + N (N - 1) / 2 · (1 / 2^160) · (qH · 4 / 2^160)`.

With the tables that are not good (`average_not_good_le`) or have an encoding clash
(`average_not_noEncClash_le`), this bounds the game of `N` keys from uniform seeds under the random
oracle (`average_seededGame_le_bound`), and with the number of hashes of a key (`count_le`) by
`forgeryBound N qH hashCount (coverMax …)` (`average_seededGame_le_forgeryBound`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel Cover

variable [Params] {N : ℕ}

/-- An event that implies one of three others holds at most as often as they do. -/
theorem indicator_le_three (A B C E : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable E] (h : E → B ∨ C ∨ A) :
    (if E then (1 : ℝ≥0∞) else 0) ≤
      (if A then 1 else 0) + (if B then 1 else 0) + (if C then 1 else 0) := by
  by_cases hE : E
  · rw [ite_eq_left hE]
    rcases h hE with hb | hc | ha
    · rw [ite_eq_left hb]
      exact le_trans le_add_self le_self_add
    · rw [ite_eq_left hc]
      exact le_add_self
    · rw [ite_eq_left ha]
      exact le_trans le_self_add le_self_add
  · rw [ite_eq_right hE]
    exact bot_le

/-- **The revealed keys have the parameters of a uniform table**: the expected number of pairs
of users with the same parameter is at most `N (N - 1) / 2 / 2^160`. -/
theorem expectedValue_sharedPairs_le :
    expectedValue ((simulateQ (lazySim (builder N).graph)
        (sequenceFin fun u : Fin N => revealPublicKey u)).run
          ((State.init : State D Rng), Hidden.State.init ∅))
      (fun a => (sharedPairs a.1 : ℝ≥0∞)) ≤ (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 160) := by
  classical
  simp only [sharedPairs_cast]
  rw [expectedValue_finsetSum]
  simp only [expectedValue_finsetSum]
  rw [← sum_lt_const N]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · rw [ite_eq_left huv]
    refine (expectedValue_lazySim_le_average (builder N).graph _
      (fun T u => tablePublicKey T u) (fun T => (List.ofFn fun u : Fin N => pkCoords u).flatten)
      (fun T => RevealsT.sequenceFin N fun u => revealsT_revealPublicKey (T := T) u)
      (fun w hw => (start_of_mem_publicKeys hw).2.2.1)
      (fun pk => u < v ∧ (pk u).parameter = (pk v).parameter)).trans ?_
    refine le_of_eq_of_le (congrArg average (funext fun T => ?_))
      (average_param_eq_le (ne_of_lt huv))
    by_cases hp : param T u = param T v
    · rw [ite_eq_left ⟨huv, hp⟩, ite_eq_left hp]
    · rw [ite_eq_right fun h => hp h.2, ite_eq_right hp]
  · rw [ite_eq_right huv]
    exact expectedValue_le_of_le _ fun a => by rw [ite_eq_right fun h => huv h.1]

/-- **The game with revealed keys, under the lazy table**: it ends in `Event r` or pays for its
guesses with probability at most `qH · (coverMax + 6 / 2^160 + 2N / 2^256)` and what users with
the same parameter add, `sharedPairs · qH · 4 / 2^160` in expectation. -/
theorem expectedValue_event_cost_le (qH r : ℕ) (A : Main N) :
    expectedValue ((simulateQ (lazySim (builder N).graph) (tableGame qH A)).run
          ((State.init : State D Rng), Hidden.State.init ∅))
        (fun w => (if Event r ((w.1, w.2.1), w.2.2) then 1 else 0) + w.2.2.cost) ≤
      qH * (coverMax forsCovers totalHeight subtreeHeight N r + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 160) * (qH * (4 / 2 ^ 160)) := by
  classical
  rw [expectedValue_lazy_tableGame]
  refine (expectedValue_mono_of_support (h := fun a =>
    qH * (coverMax forsCovers totalHeight subtreeHeight N r + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
      (sharedPairs a.1 : ℝ≥0∞) * (qH * (4 / 2 ^ 160))) fun a ha => ?_).trans ?_
  · obtain ⟨hstate, -, hcost, henc, -⟩ := start_of_mem_publicKeys ha
    have hflag0 : a.2.1.flag = false := by
      rw [hstate]
      rfl
    by_cases hinj : Function.Injective a.1
    · rw [ite_eq_left hinj]
      have hz : LInv a.1 ({}, a.2) := linv_start ha hinj
      have hlog : ∀ x, (lazyView (N := N)).log a.2 x = none := fun x => by
        change a.2.1.log x = none
        rw [hstate]
        rfl
      have h1 := expectedValue_coverHit_le (lazyLaws a.1) hinj r (lazyGameLaws a.1 qH) A hz hlog
      have h2 := expectedValue_flag_le qH A hz
      have h3 := expectedValue_encColl_le_start qH A ha hinj
      have h4 := expectedValue_cost_le qH A hz
      rw [hflag0, ite_eq_right Bool.false_ne_true, zero_add] at h2
      rw [hcost, zero_add] at h4
      refine (expectedValue_mono _ (h := fun b : Outcome N × SimState N =>
        (if CoverHit r a.1 b.1 ((lazyView (N := N)).log b.2) then (1 : ℝ≥0∞) else 0) +
          (if b.2.1.flag = true then 1 else 0) +
          (if EncColl b.2.2.known b.2.2.base then 1 else 0) + b.2.2.cost) fun b => ?_).trans ?_
      · refine add_le_add (indicator_le_three _ _ _ _ ?_) le_rfl
        rintro (hf | hc | ⟨pk', o', heq, hcov⟩)
        · exact Or.inl hf
        · exact Or.inr (Or.inl hc)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
          exact Or.inr (Or.inr (coverHit_of_logged hcov.1 hcov.2.1 hcov.2.2.1 hcov.2.2.2.2))
      · rw [expectedValue_add, expectedValue_add, expectedValue_add]
        refine (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq ?_)
        rw [sharing_cast]
        unfold hashCost
        simp only [div_eq_mul_inv]
        ring
    · rw [ite_eq_right hinj, hcost, add_zero, ite_eq_right]
      · exact bot_le
      · rintro (hf | ⟨u, key, c, d, hfv, -⟩ | ⟨pk', o', heq, -⟩)
        · rw [hflag0] at hf
          exact absurd hf (by simp)
        · have h1 := hfv.1
          rw [encLo, henc] at h1
          exact absurd h1 (by simp)
        · exact absurd heq (by simp)
  · rw [expectedValue_add, expectedValue_const,
      expectedValue_mul_const _ (fun a : (Fin N → PublicKey) × SimState N =>
        (sharedPairs a.1 : ℝ≥0∞))]
    exact add_le_add le_rfl (mul_le_mul' expectedValue_sharedPairs_le le_rfl)

/-- **The game of `N` keys.** From uniform seeds and under the random oracle, the game with `qH`
hash calls and the request bound `r` is won with probability at most

* `N (N - 1) / 2 · (1 / 2^256 + (1 + |sep|) / 2^320)`: the table is not good;
* `N (N - 1) / 2 · 2 · (|KeyAt| · 2^32) / 2^320`: the table has an encoding clash;
* `qH · (coverMax + 6 / 2^160 + 2N / 2^256)`: the covered digests, the flag, the collisions with
  signed encodings and the guesses;
* `N (N - 1) / 2 · (1 / 2^160) · (qH · 4 / 2^160)`: the same for users with the same
  parameter. -/
theorem average_seededGame_le_bound (hb : 0 < keptHeight topLayer) (qH r : ℕ) (A : Main N) :
    Cover.average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won r z.1]) ≤
      ((N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 256 + (1 + sep.card) / 2 ^ 320) +
        (N * (N - 1) / 2 : ℕ) * (2 * (Fintype.card KeyAt * 2 ^ 32) / 2 ^ 320)) +
      (qH * (coverMax forsCovers totalHeight subtreeHeight N r + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 160) * (qH * (4 / 2 ^ 160))) := by
  classical
  refine (average_seededGame_le_event hb qH r A).trans
    (add_le_add ?_ (expectedValue_event_cost_le qH r A))
  refine (average_mono (g := fun T : Table N =>
    (if Good T then (0 : ℝ≥0∞) else 1) + if NoEncClash T then (0 : ℝ≥0∞) else 1)
    fun T => ?_).trans ?_
  · by_cases hT : Good T
    · by_cases hE : NoEncClash T
      · rw [ite_eq_left (show Good T ∧ NoEncClash T from ⟨hT, hE⟩)]
        exact zero_le
      · rw [ite_eq_right hE]
        exact le_trans (by split_ifs <;> simp) le_add_self
    · rw [ite_eq_right hT]
      exact le_trans (by split_ifs <;> simp) le_self_add
  · rw [average_add]
    exact add_le_add average_not_good_le average_not_noEncClash_le

/-- The bound of `average_seededGame_le_bound` is at most `forgeryBound`, for keys with at most
`hashes` hashes in the sense of `count_le`. -/
theorem bound_le_forgeryBound (qH : ℕ) (c : ℝ≥0∞) {sep keys hashes : ℕ}
    (hcount : 1 + sep + 2 * (keys * 2 ^ 32) ≤ 2 * hashes + 1) :
    ((N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 256 + (1 + (sep : ℝ≥0∞)) / 2 ^ 320) +
        (N * (N - 1) / 2 : ℕ) * (2 * ((keys : ℝ≥0∞) * 2 ^ 32) / 2 ^ 320)) +
      (qH * (c + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 160) * (qH * (4 / 2 ^ 160))) ≤
      forgeryBound N qH hashes c := by
  have hXX : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← pow_add]
  have hcast : 1 + (sep : ℝ≥0∞) + 2 * ((keys : ℝ≥0∞) * 2 ^ 32) ≤ 2 * (hashes : ℝ≥0∞) + 1 := by
    exact_mod_cast hcount
  calc ((N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 256 + (1 + (sep : ℝ≥0∞)) / 2 ^ 320) +
        (N * (N - 1) / 2 : ℕ) * (2 * ((keys : ℝ≥0∞) * 2 ^ 32) / 2 ^ 320)) +
      (qH * (c + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
        (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 160) * (qH * (4 / 2 ^ 160)))
      = qH * (c + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) + (N * (N - 1) / 2 : ℕ) *
          ((2 ^ 256)⁻¹ + ((1 + (sep : ℝ≥0∞) + 2 * ((keys : ℝ≥0∞) * 2 ^ 32)) + 4 * qH) *
            (2 ^ 320)⁻¹) := by
        simp only [div_eq_mul_inv]
        rw [hXX]
        ring
    _ ≤ qH * (c + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) + (N * (N - 1) / 2 : ℕ) *
          ((2 ^ 256)⁻¹ + ((2 * (hashes : ℝ≥0∞) + 1) + 4 * qH) * (2 ^ 320)⁻¹) := by
        gcongr
    _ = forgeryBound N qH hashes c := by
        unfold forgeryBound
        simp only [div_eq_mul_inv, one_mul]

/-- **The game of `N` keys, by `forgeryBound`.** From uniform seeds and under the random oracle,
the game with `qH` hash calls and the request bound `r` is won with probability at most
`forgeryBound N qH hashCount (coverMax forsCovers totalHeight subtreeHeight N r)`. -/
theorem average_seededGame_le_forgeryBound (hb : 0 < keptHeight topLayer) (qH r : ℕ)
    (A : Main N) :
    Cover.average (fun seeds : Fin N → MasterSeed =>
        Pr{let z ← (simulateQ (impl D Rng) (seededGame qH A seeds)).run ∅}[Won r z.1]) ≤
      forgeryBound N qH hashCount (coverMax forsCovers totalHeight subtreeHeight N r) :=
  (average_seededGame_le_bound hb qH r A).trans (bound_le_forgeryBound qH _ count_le)

end leanSphincs.MultiUser.Core

end
