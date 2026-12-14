module

public import Proof.MultiUser.Reduction.Walk
public import Proof.MultiUser.Cover.Relations

@[expose] public section

/-!
# The potential of the covered digests, in the game

The game runs against a simulator of the unified oracle and of the two queries to the keys, with
states `σ`. The potential reads two things from a state (`SimView`): the log of the answers of the
unified oracle, and the instances that are dead for a user (in the lazy table: a key on the path of
the instance has no valid encoding). What the simulator does is described by `Laws` (the steps of
the hash calls, the samples, the walks and the tails), which the simulator of the lazy table
satisfies.

The potential `coverPot qH r` of a state of the game:

* the potential of the covered digests (`coverGameX`), at most 1: the points are those whose
  digest calls the unified oracle answered, without the points of the signatures of the game, the
  points of the users that were asked for more than `r` distinct messages (`Excl`), and the points
  in dead instances; the signature digests of a user are those of the indices that the game opened,
  then those of the tape, from the number of its answered requests on, and nothing once it was
  asked for more than `r` messages (`finalL`);
* what a signature can lose when its randomizers meet touched points (`pullSum`): for every
  touched point whose request was not answered and whose user was asked for at most `r` messages,
  `pullRate` when the walk ends at it and `2^-160` when it passes it; and `hashCost = 2 / 2^160`
  for every hash call that is left.

A hash call within the budget does not raise the potential in expectation (`coverPot_hash_le`); the
potential is at least 1 when the digest of the forgery is covered (`one_le_coverPot`); it starts at
most at `qH · coverMax + qH · 2 / 2^160` (`coverPot_start`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params] {N : ℕ}

/-! ## The cover relation -/

/-- The cover relation of FORS, on the selections of the scheme. -/
abbrev forsCovers : List Sel → Sel → Prop := Fors.Covers

theorem forsCovers_mono : ∀ L L' s, L ⊆ L' → forsCovers L s → forsCovers L' s :=
  fun L L' s h hc => Fors.covers_mono L L' s h hc

theorem forsCovers_nil (s : Sel) : ¬ forsCovers [] s :=
  Fors.not_covers_nil Params.forsTrees_pos s

/-! ## What the potential reads from the simulator -/

/-- What the potential reads from a state of the simulator: the log of the answers of the unified
oracle, and the instances that are dead for a user. -/
structure SimView (N : ℕ) (σ : Type) where
  log : σ → D → Option Rng
  dead : σ → Fin N → Index → Prop

variable {σ : Type}

/-- Every instance that is dead in `s` is dead in `s'`. -/
def SimView.DeadLE (V : SimView N σ) (s s' : σ) : Prop :=
  ∀ u i, V.dead s u i → V.dead s' u i

theorem SimView.DeadLE.refl (V : SimView N σ) (s : σ) : V.DeadLE s s := fun _ _ h => h

theorem SimView.DeadLE.trans {V : SimView N σ} {s s' s'' : σ} (h : V.DeadLE s s')
    (h' : V.DeadLE s' s'') : V.DeadLE s s'' := fun u i hd => h' u i (h u i hd)

/-- **What the simulator does**, from the states where `J g` holds (`g` is the state of the game):

* a hash call at an answered input answers from the log and changes nothing;
* a hash call at the digest input of a point that was not answered answers uniformly, and only
  writes the answer into the log (the dead instances can only grow);
* a hash call keeps `J g`, logs its answer, leaves the log at the other inputs, and the dead
  instances can only grow;
* a sample leaves the log, and the dead instances can only grow;
* the walk of a request keeps `J g` and the log, and the dead instances can only grow;
* the tail of a signature keeps the log, the dead instances can only grow, and when it is not
  there, its instance is dead. -/
structure Laws (V : SimView N σ) (impl : QueryImpl (GameSpec N) (StateT σ ProbComp))
    (pk : Fin N → PublicKey) (J : GameState N → σ → Prop) : Prop where
  hash_logged : ∀ (g : GameState N) (s : σ) (x : D) (y : Rng), J g s → V.log s x = some y →
    (impl (.inl (.inr x))).run s = (pure (y, s) : ProbComp (Rng × σ))
  hash_fresh : ∀ (g : GameState N) (s : σ) (π : Pt N), J g s → V.log s (dIn pk π) = none →
    ∃ next : Rng → σ, (impl (.inl (.inr (dIn pk π)))).run s =
        ((fun y => (y, next y)) <$> ($ᵗ Rng) : ProbComp (Rng × σ)) ∧
      ∀ y, V.log (next y) = Function.update (V.log s) (dIn pk π) (some y) ∧ V.DeadLE s (next y)
  hash_mem : ∀ (g : GameState N) (s : σ) (x : D) (w : Rng × σ), J g s →
    w ∈ support ((impl (.inl (.inr x))).run s) →
      J g w.2 ∧ V.log w.2 x = some w.1 ∧ (∀ x', x' ≠ x → V.log w.2 x' = V.log s x') ∧
        V.DeadLE s w.2
  sample_mem : ∀ (g : GameState N) (s : σ) (n : ℕ) (w : Fin (n + 1) × σ), J g s →
    w ∈ support ((impl (.inl (.inl n))).run s) → V.log w.2 = V.log s ∧ V.DeadLE s w.2
  walk_mem : ∀ (g : GameState N) (s : σ) (u : Fin N) (m : Message) (w : Randomness × σ), J g s →
    w ∈ support ((impl (.inr (.inl (u, m)))).run s) →
      J g w.2 ∧ V.log w.2 = V.log s ∧ V.DeadLE s w.2
  tail_mem : ∀ (g : GameState N) (s : σ) (u : Fin N) (i : Index) (sel : Sel) (w : Tail × σ),
    J g s → w ∈ support ((impl (.inr (.inr (u, i, sel)))).run s) →
      V.log w.2 = V.log s ∧ V.DeadLE s w.2 ∧ (w.1 = none → V.dead w.2 u i)

/-! ## The signature digests -/

/-- The signature digests of a user among the opened indices. -/
def openedBy (O : List (Fin N × Index × Sel)) (u : Fin N) : List (Index × Sel) :=
  O.filterMap fun e => if e.1 = u then some e.2 else none

theorem mem_openedBy {O : List (Fin N × Index × Sel)} {u : Fin N} {d : Index × Sel} :
    d ∈ openedBy O u ↔ (u, d) ∈ O := by
  unfold openedBy
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hu : e.1 = u
    · rw [ite_eq_left hu] at h
      rw [← hu, ← Option.some.inj h]
      exact he
    · rw [ite_eq_right hu] at h
      exact absurd h (by simp)
  · intro h
    exact ⟨(u, d), h, by simp⟩

/-- **The signature digests of the users at the end**: nothing for a user that was asked for more
than `r` messages (`r < ptr u`); otherwise those of the opened indices, then those of the tape,
from the slot of the next signature of the user on. -/
def finalL {r : ℕ} (O : List (Fin N × Index × Sel)) (ptr : Fin N → ℕ)
    (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (u : Fin N) : List (Index × Sel) :=
  if r < ptr u then []
  else openedBy O u ++
    ((List.ofFn fun n : Fin r => tape (u, n)).drop (ptr u)).map (placeDigest place u)

theorem finalL_of_lt {r : ℕ} (O : List (Fin N × Index × Sel)) (ptr : Fin N → ℕ)
    (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) {u : Fin N} (h : r < ptr u) :
    finalL O ptr tape u = [] := by
  unfold finalL
  rw [ite_eq_left h]

theorem finalL_of_le {r : ℕ} (O : List (Fin N × Index × Sel)) (ptr : Fin N → ℕ)
    (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) {u : Fin N} (h : ptr u ≤ r) :
    finalL O ptr tape u = openedBy O u ++
      ((List.ofFn fun n : Fin r => tape (u, n)).drop (ptr u)).map (placeDigest place u) := by
  unfold finalL
  rw [ite_eq_right (by omega)]

/-- The signature digests lie in the kept subtree, when the opened indices do. -/
theorem landed_of_mem_finalL {r : ℕ} {O : List (Fin N × Index × Sel)}
    (hO : ∀ e ∈ O, Landed e.2.1) {ptr : Fin N → ℕ}
    {tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel} {u : Fin N} {d : Index × Sel}
    (hd : d ∈ finalL O ptr tape u) : Landed d.1 := by
  unfold finalL at hd
  split_ifs at hd with h
  · exact absurd hd (by simp)
  · rcases List.mem_append.mp hd with hd | hd
    · exact hO (u, d) (mem_openedBy.mp hd)
    · obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
      exact landed_place u d'.1

/-- A digest outside the kept subtree is not covered. -/
theorem not_digestCovered_of_not_landed {r : ℕ} {O : List (Fin N × Index × Sel)}
    (hO : ∀ e ∈ O, Landed e.2.1) {ptr : Fin N → ℕ}
    {tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel} {u : Fin N} {d : Index × Sel}
    (hd : ¬ Landed d.1) : ¬ DigestCovered forsCovers (finalL O ptr tape u) d := by
  have hempty : Cover.openedAt (finalL O ptr tape u) d.1 = [] := by
    unfold Cover.openedAt
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he
    have hland := landed_of_mem_finalL hO he
    simp only [decide_eq_true_eq]
    intro heq
    rw [heq] at hland
    exact hd hland
  unfold DigestCovered
  rw [hempty]
  exact forsCovers_nil _

/-! ## The points that do not count -/

/-- The game gave a signature with the randomizer of the point, for the request of the point. -/
def SigPt (g : GameState N) (π : Pt N) : Prop :=
  ∃ e ∈ g.signed, e.1 = (π.1, π.2.1) ∧ ∃ sig, e.2 = some sig ∧ sig.randomness = π.2.2

/-- **The points that do not count**: those of the signatures of the game, and those of the users
that were asked for more than `r` distinct messages. -/
def Excl (r : ℕ) (g : GameState N) (π : Pt N) : Prop :=
  SigPt g π ∨ g.Exhausted r π.1

/-! ## The potential -/

/-- **The potential of the covered digests in the game.** -/
noncomputable def coverGameX (V : SimView N σ) (pk : Fin N → PublicKey) (qH r : ℕ)
    (s : GameState N × σ) : ℝ≥0∞ :=
  coverX forsCovers pk (V.log s.2) (Excl r s.1) (V.dead s.2) (qH - s.1.hashes)
    (finalL (r := r) s.1.opened s.1.requests)

/-- What the walk of the request of a point meets at the point, by the log: the end of the walk
when its digest call was answered with an index that lands, a candidate that it passes when the
index does not land, and nothing when the call was not answered. -/
def meet (pk : Fin N → PublicKey) (ℓ : D → Option Rng) (π : Pt N) : Meet :=
  match ℓ (dIn pk π) with
  | some y => if Landed (blockIndex y.1) then .stop else .pass
  | none => .free

open Classical in
/-- What a point costs while its request was not answered and its user was asked for at most `r`
messages. -/
noncomputable def pullTerm (r : ℕ) (pk : Fin N → PublicKey) (g : GameState N)
    (ℓ : D → Option Rng) (π : Pt N) : ℝ≥0∞ :=
  if g.answer (π.1, π.2.1) = none ∧ ¬ g.Exhausted r π.1 then pullWeight (meet pk ℓ π) else 0

/-- **What the points whose request was not answered can cost.** -/
noncomputable def pullSum (r : ℕ) (pk : Fin N → PublicKey) (g : GameState N)
    (ℓ : D → Option Rng) : ℝ≥0∞ :=
  ∑ π : Pt N, pullTerm r pk g ℓ π

/-- What a hash call that is left can add to the cost of the points: `2 / 2^160`. -/
noncomputable def hashCost : ℝ≥0∞ := 2 / 2 ^ 160

/-- **The potential of the covered digests, with the touched points.** -/
noncomputable def coverPot (V : SimView N σ) (pk : Fin N → PublicKey) (qH r : ℕ)
    (s : GameState N × σ) : ℝ≥0∞ :=
  min 1 (coverGameX V pk qH r s) +
    (pullSum r pk s.1 (V.log s.2) + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * hashCost)

variable {pk : Fin N → PublicKey}

/-- A point that counts under one log, exclusion, dead instances and lists, counts under others
that agree at its digest call, exclude less, have fewer dead instances and larger lists. -/
theorem Counts.of_le {ℓ ℓ' : D → Option Rng} {excl excl' : Pt N → Prop}
    {dead dead' : Fin N → Index → Prop} {lists lists' : Fin N → List (Index × Sel)}
    {fill : Fill N} {π : Pt N} (hlog : ℓ' (dIn pk π) = ℓ (dIn pk π)) (hexcl : excl π → excl' π)
    (hdead : ∀ i, dead π.1 i → dead' π.1 i) (hsub : lists' π.1 ⊆ lists π.1)
    (hc : Counts forsCovers pk ℓ' excl' dead' lists' fill π) :
    Counts forsCovers pk ℓ excl dead lists fill π := by
  obtain ⟨ht, hex, hd, hcov⟩ := hc
  rw [outs_congr hlog] at hd hcov
  exact ⟨(touched_congr hlog).mp ht, fun h => hex (hexcl h), fun h => hd (hdead _ h),
    digestCovered_mono forsCovers forsCovers_mono _ _ _ hsub hcov⟩

/-- What the walk meets at a point depends on the answer to its digest call. -/
theorem meet_congr {ℓ ℓ' : D → Option Rng} {π : Pt N} (h : ℓ' (dIn pk π) = ℓ (dIn pk π)) :
    meet pk ℓ' π = meet pk ℓ π := by
  unfold meet
  rw [h]

theorem pullSum_congr (r : ℕ) (g : GameState N) {ℓ ℓ' : D → Option Rng}
    (h : ∀ π : Pt N, ℓ' (dIn pk π) = ℓ (dIn pk π)) : pullSum r pk g ℓ' = pullSum r pk g ℓ := by
  unfold pullSum pullTerm
  exact Finset.sum_congr rfl fun π _ => by rw [meet_congr (h π)]

/-- The cost of the points grows by at most the cost of one point. -/
theorem pullSum_le_add {r : ℕ} {g g' : GameState N} {ℓ ℓ' : D → Option Rng} (π₀ : Pt N)
    (c : ℝ≥0∞) (h : ∀ π : Pt N, π ≠ π₀ → pullTerm r pk g' ℓ' π ≤ pullTerm r pk g ℓ π)
    (h₀ : pullTerm r pk g' ℓ' π₀ ≤ pullTerm r pk g ℓ π₀ + c) :
    pullSum r pk g' ℓ' ≤ pullSum r pk g ℓ + c := by
  classical
  unfold pullSum
  calc ∑ π : Pt N, pullTerm r pk g' ℓ' π
      ≤ ∑ π : Pt N, (pullTerm r pk g ℓ π + if π = π₀ then c else 0) :=
        Finset.sum_le_sum fun π _ => by
          by_cases hπ : π = π₀
          · rw [ite_eq_left hπ, hπ]
            exact h₀
          · rw [ite_eq_right hπ, add_zero]
            exact h π hπ
    _ = ∑ π : Pt N, pullTerm r pk g ℓ π + c := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ π₀ fun _ => c,
          ite_eq_left (Finset.mem_univ _)]

/-- What a new answer to the digest call of a point can add to the cost of the point. -/
noncomputable def pullStep (y : Rng) : ℝ≥0∞ :=
  if Landed (blockIndex y.1) then pullRate else 1 / 2 ^ 160

/-- **A new answer to the digest call of a point** changes the cost of this point only. -/
theorem pullSum_update_le (hpk : Function.Injective pk) (r : ℕ) (g : GameState N)
    {ℓ : D → Option Rng} {π : Pt N} (y : Rng) :
    pullSum r pk g (Function.update ℓ (dIn pk π) (some y)) ≤ pullSum r pk g ℓ + pullStep y := by
  classical
  refine pullSum_le_add π _ (fun π' hπ' => le_of_eq ?_) ?_
  · unfold pullTerm
    rw [meet_congr (Function.update_of_ne (fun heq => hπ' (dIn_injective hpk heq)) _ _)]
  · refine le_trans ?_ le_add_self
    unfold pullTerm
    split_ifs
    · unfold meet pullStep
      rw [Function.update_self]
      dsimp only
      split_ifs <;> exact le_rfl
    · exact bot_le

/-- **A new answer costs at most `hashCost` on the average.** -/
theorem average_pullStep_le : average (fun y : Rng => pullStep y) ≤ hashCost := by
  have hsplit : ∀ y : Rng, pullStep y ≤
      pullRate * (if Landed (blockIndex y.1) then (1 : ℝ≥0∞) else 0) + 1 / 2 ^ 160 := by
    intro y
    unfold pullStep
    split_ifs
    · rw [mul_one]
      exact le_self_add
    · exact le_add_self
  refine (average_mono hsplit).trans (le_of_eq ?_)
  rw [average_add, average_const, average_const_mul, average_landed_first_rng,
    pullRate_mul_landProb, ENNReal.div_add_div_same]
  unfold hashCost
  norm_num

/-- Before the unified oracle is asked, no point costs anything. -/
theorem pullSum_of_log_none (r : ℕ) (g : GameState N) {ℓ : D → Option Rng}
    (h : ∀ x, ℓ x = none) : pullSum r pk g ℓ = 0 := by
  classical
  unfold pullSum
  refine Finset.sum_eq_zero fun π _ => ?_
  unfold pullTerm meet
  rw [h]
  dsimp only
  split_ifs <;> rfl

theorem coverPot_le_of {V : SimView N σ} {qH r : ℕ} {s s' : GameState N × σ}
    (hX : coverGameX V pk qH r s' ≤ coverGameX V pk qH r s)
    (hpull : pullSum r pk s'.1 (V.log s'.2) ≤ pullSum r pk s.1 (V.log s.2))
    (hhash : s.1.hashes ≤ s'.1.hashes) :
    coverPot V pk qH r s' ≤ coverPot V pk qH r s :=
  add_le_add (min_le_min le_rfl hX) (add_le_add hpull
    (mul_le_mul' (Nat.cast_le.mpr (by omega)) le_rfl))

/-! ## A hash call -/

/-- A bound on a function on the support bounds its expectation. -/
theorem expectedValue_le_const_of_support {α : Type} {mx : ProbComp α} {f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (h : ∀ x ∈ support mx, f x ≤ c) : expectedValue mx f ≤ c :=
  (expectedValue_mono_of_support (h := fun _ => c) h).trans (expectedValue_const mx c).le

theorem coverGameX_hash_le {V : SimView N σ} {qH r : ℕ} {g g' : GameState N} {z z' : σ}
    (hsigned : g'.signed = g.signed) (hopened : g'.opened = g.opened)
    (hhash : g.hashes ≤ g'.hashes)
    (hlog : ∀ π : Pt N, V.log z' (dIn pk π) = V.log z (dIn pk π)) (hdead : V.DeadLE z z') :
    coverGameX V pk qH r (g', z') ≤ coverGameX V pk qH r (g, z) := by
  have hreq : g'.requests = g.requests := by
    unfold GameState.requests
    rw [hsigned]
  unfold coverGameX
  dsimp only
  rw [hopened, hreq]
  refine coverX_mono (by omega) (fun tape fill => ?_) fun _ => le_rfl
  rintro ⟨π, hc⟩
  refine ⟨π, Counts.of_le (hlog π) (fun h => ?_) (fun i hd => hdead _ _ hd) (fun _ h => h) hc⟩
  unfold Excl SigPt GameState.Exhausted at h ⊢
  rw [hsigned, hreq]
  exact h

/-- **A hash call within the budget does not raise the potential in expectation.** -/
theorem coverPot_hash_le {V : SimView N σ} {impl : QueryImpl (GameSpec N) (StateT σ ProbComp)}
    {J : GameState N → σ → Prop} (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    (qH r : ℕ) {g : GameState N} {z : σ} (hJ : J g z) (hlt : g.hashes < qH) (x : D) :
    expectedValue ((impl (.inl (.inr x))).run z)
        (fun w => coverPot V pk qH r (({ g with hashes := g.hashes + 1 } : GameState N), w.2)) ≤
      coverPot V pk qH r (g, z) := by
  classical
  by_cases hx : ∃ π : Pt N, x = dIn pk π
  · obtain ⟨π, rfl⟩ := hx
    rcases hlog : V.log z (dIn pk π) with _ | y
    · -- a new answer to the digest call of a point
      obtain ⟨next, hrun, hnext⟩ := hL.hash_fresh g z π hJ hlog
      rw [hrun, expectedValue_map, expectedValue_uniformSample]
      have hβ : ((qH - g.hashes - 1 : ℕ) : ℝ≥0∞) * hashCost + hashCost =
          ((qH - g.hashes : ℕ) : ℝ≥0∞) * hashCost := by
        have h1 : qH - g.hashes = qH - g.hashes - 1 + 1 := by omega
        conv_rhs => rw [h1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine (average_mono (g := fun y : Rng =>
        min 1 (coverX forsCovers pk (Function.update (V.log z) (dIn pk π) (some y))
          (Excl r g) (V.dead z) (qH - g.hashes - 1) (finalL (r := r) g.opened g.requests)) +
        (pullSum r pk g (V.log z) + pullStep y +
          ((qH - g.hashes - 1 : ℕ) : ℝ≥0∞) * hashCost)) fun y => ?_).trans ?_
      · obtain ⟨hly, hdy⟩ := hnext y
        refine add_le_add (min_le_min le_rfl ?_) (add_le_add ?_ (le_of_eq ?_))
        · unfold coverGameX
          dsimp only
          rw [hly, Nat.sub_add_eq]
          refine coverX_mono le_rfl (fun tape fill => ?_) fun _ => le_rfl
          rintro ⟨π', hc⟩
          exact ⟨π', Counts.of_le rfl id (fun i hd => hdy _ _ hd) (fun _ h => h) hc⟩
        · dsimp only
          rw [hly]
          exact pullSum_update_le hpk r g y
        · dsimp only
          rw [Nat.sub_add_eq]
      · rw [average_add, average_add, average_add, average_const, average_const]
        refine add_le_add (le_min (average_le_of_le fun _ => min_le_left _ _)
          ((average_mono fun _ => min_le_right _ _).trans ?_)) ?_
        · exact average_coverX_update_le hpk (Excl r g) (V.dead z) (by omega) _ hlog
        · rw [add_assoc, add_comm (average _), ← hβ]
          exact add_le_add le_rfl (add_le_add le_rfl average_pullStep_le)
    · -- an answered input
      rw [hL.hash_logged g z _ y hJ hlog, expectedValue_pure]
      exact coverPot_le_of (coverGameX_hash_le rfl rfl (Nat.le_succ _) (fun _ => rfl)
        (SimView.DeadLE.refl V z)) le_rfl (Nat.le_succ _)
  · -- another input: the log of the digest calls stays
    refine expectedValue_le_const_of_support fun w hw => ?_
    obtain ⟨-, -, hframe, hdead⟩ := hL.hash_mem g z x w hJ hw
    have hlogw : ∀ π : Pt N, V.log w.2 (dIn pk π) = V.log z (dIn pk π) :=
      fun π => hframe _ fun heq => hx ⟨π, heq.symm⟩
    exact coverPot_le_of (coverGameX_hash_le rfl rfl (Nat.le_succ _) hlogw hdead)
      (le_of_eq (pullSum_congr r g hlogw)) (Nat.le_succ _)

/-! ## The end and the start -/

/-- **The digest of the forgery is covered**, in the terms of the potential: the digest call of the
point of the forgery was answered with `y`, the game gave no signature with its randomizer for its
request, its user was asked for at most `r` distinct messages, and the selections that the game
opened for this user at the index of the digest of `y` cover the selection of this digest. -/
def CoverHit (r : ℕ) (pk : Fin N → PublicKey) (o : Outcome N) (ℓ : D → Option Rng) : Prop :=
  ∃ y : Rng, ℓ (dIn pk (o.1.1.1, o.1.1.2.message, o.1.1.2.signature.randomness)) = some y ∧
    ¬ SigPt o.2 (o.1.1.1, o.1.1.2.message, o.1.1.2.signature.randomness) ∧
    o.2.requests o.1.1.1 ≤ r ∧
    forsCovers
      (o.2.opened.filterMap fun e =>
        if e.1 = o.1.1.1 ∧ e.2.1 = digestIndex (digestOfAnswer y.1) then some e.2.2 else none)
      (digestLeaves (digestOfAnswer y.1))

/-- The index of the digest of an answer is the block index of the answer. -/
theorem digestIndex_digestOfAnswer (y : HashOutput) :
    digestIndex (digestOfAnswer y) = blockIndex y :=
  digestIndex_truncate _

/-- **The potential is at least 1 when the digest of the forgery is covered**, from a state where
the instances of the opened indices are not dead. -/
theorem one_le_coverPot (V : SimView N σ) (qH r : ℕ) {g : GameState N} {z : σ}
    (halive : ∀ e ∈ g.opened, ¬ V.dead z e.1 e.2.1) (forgery : (Fin N × SignedMessage) × Bool)
    (hcov : CoverHit r pk (forgery, g) (V.log z)) : 1 ≤ coverPot V pk qH r (g, z) := by
  classical
  obtain ⟨y, hy, hnosig, hreq, hcovers⟩ := hcov
  set π : Pt N := (forgery.1.1, forgery.1.2.message, forgery.1.2.signature.randomness) with hπ
  have hd : ptD y.1 = (digestIndex (digestOfAnswer y.1), digestLeaves (digestOfAnswer y.1)) := by
    unfold ptD
    rw [digestIndex_digestOfAnswer]
  have hone : ∀ (tape : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel) (fill : Fill N),
      hit forsCovers pk (V.log z) (Excl r g) (V.dead z)
        (finalL g.opened g.requests tape) fill = 1 := by
    intro tape fill
    unfold hit
    rw [ite_eq_left]
    have hout : outs pk (V.log z) fill π = y.1 := outs_of_logged hy fill
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · unfold Touched
      rw [hy]
      rfl
    · rintro (h | h)
      · exact hnosig h
      · change r < g.requests forgery.1.1 at h
        change g.requests forgery.1.1 ≤ r at hreq
        omega
    · rw [hout, hd]
      -- an index was opened in the instance, so it is not dead
      have hne : ∃ e ∈ g.opened, e.1 = forgery.1.1 ∧
          e.2.1 = digestIndex (digestOfAnswer y.1) := by
        by_contra hno
        have hnil : (g.opened.filterMap fun e =>
            if e.1 = forgery.1.1 ∧ e.2.1 = digestIndex (digestOfAnswer y.1)
            then some e.2.2 else none) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro e he
          rw [ite_eq_right fun hc => hno ⟨e, he, hc⟩]
        exact forsCovers_nil _ (hnil ▸ hcovers)
      obtain ⟨e, he, hu, hidx⟩ := hne
      have := halive e he
      rw [hu, hidx] at this
      exact this
    · rw [hout, hd]
      unfold DigestCovered
      dsimp only
      rw [finalL_of_le _ _ _ hreq]
      refine forsCovers_mono _ _ _ (fun s hs => ?_) hcovers
      obtain ⟨e, he, hes⟩ := List.mem_filterMap.mp hs
      by_cases hc : e.1 = forgery.1.1 ∧ e.2.1 = digestIndex (digestOfAnswer y.1)
      · rw [ite_eq_left hc] at hes
        unfold Cover.openedAt
        refine List.mem_map.mpr ⟨(e.2.1, e.2.2), List.mem_filter.mpr
          ⟨List.mem_append_left _ (mem_openedBy.mpr ?_), decide_eq_true hc.2⟩,
          Option.some.inj hes⟩
        rw [← hc.1]
        exact he
      · rw [ite_eq_right hc] at hes
        exact absurd hes (by simp)
  refine le_trans ?_ le_self_add
  refine le_min le_rfl ?_
  calc (1 : ℝ≥0∞) = average (fun _ : Fin N × Fin r → Fin (2 ^ subtreeHeight) × Sel =>
        (1 : ℝ≥0∞)) := (average_const 1).symm
    _ ≤ coverGameX V pk qH r (g, z) := by
        refine average_mono fun tape => le_trans (le_of_eq ?_) le_self_add
        unfold hitAvg
        rw [show (fun fill : Fill N => hit forsCovers pk (V.log z) (Excl r g) (V.dead z)
          (finalL g.opened g.requests tape) fill) = fun _ => 1 from
          funext (hone tape), average_const]

/-- **The potential at the start**, when the unified oracle was not asked. -/
theorem coverPot_start (V : SimView N σ) (qH r : ℕ) {z : σ} (hlog : ∀ x, V.log z x = none) :
    coverPot V pk qH r ({}, z) ≤
      qH * coverMax forsCovers totalHeight subtreeHeight N r + qH * hashCost := by
  classical
  have hnot : ∀ π : Pt N, ¬ Touched pk (V.log z) π := by
    intro π hπ
    unfold Touched at hπ
    rw [hlog] at hπ
    exact absurd hπ (by simp)
  have hpull : pullSum r pk ({} : GameState N) (V.log z) = 0 := pullSum_of_log_none r _ hlog
  have hX : coverGameX V pk qH r (({} : GameState N), z) =
      qH * coverMax forsCovers totalHeight subtreeHeight N r := by
    rw [← average_maxFraction_eq_coverMax forsCovers (place (N := N)) place_injective
      forsCovers_nil, ← average_const_mul]
    unfold coverGameX coverX
    refine congrArg average (funext fun tape => ?_)
    have hh : hitAvg forsCovers pk (V.log z) (Excl r ({} : GameState N)) (V.dead z)
        (finalL ({} : GameState N).opened ({} : GameState N).requests tape) = 0 := by
      refine le_antisymm (average_le_of_le fun fill => ?_) bot_le
      unfold hit
      rw [ite_eq_right]
      rintro ⟨π, ht, -⟩
      exact hnot π ht
    have hL : finalL ({} : GameState N).opened ({} : GameState N).requests tape = fun u =>
        (List.ofFn fun n : Fin r => tape (u, n)).map (placeDigest place u) := by
      funext u
      have h0 : ({} : GameState N).requests u = 0 := rfl
      rw [finalL_of_le _ _ _ (by rw [h0]; exact Nat.zero_le _), h0]
      rfl
    rw [hh, zero_add, hL]
    rfl
  unfold coverPot
  rw [hX]
  dsimp only
  rw [hpull, zero_add]
  exact add_le_add (min_le_right _ _) (le_of_eq (by simp))

end leanSphincs.MultiUser.Core

end
