module

public import Proof.MultiUser.Reduction.Grind

@[expose] public section

/-!
# The bound on the covered digests

A signature does not raise the potential `coverPot` in expectation:

* for a user that was asked for fewer than `r` messages (`coverPot_sign_le`): the base randomizer of
  a request that was not answered is uniform (`GameLaws.walk_uniform`), the walk loses at most the
  cost of the touched points of the request (`expectedValue_sign_coverGameX_le`), and these points
  stop paying once the request is answered (`pullSum_after_le`);
* for a user that was asked for `r` messages or more (`coverPot_sign_exhausted_le`): the potential
  does not grow at all, on every outcome (`coverGameX_sign_exhausted_le`, `pullSum_after_le'`).

So the potential bounds the probability that the digest of the forgery is covered, in the game
against a simulator that satisfies `Laws` and `GameLaws` (`expectedValue_coverHit_le`):

`Pr[CoverHit r] ≤ qH · coverMax forsCovers totalHeight subtreeHeight N r + qH · 2 / 2^160`.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params] {N : ℕ} {σ : Type} {impl : QueryImpl (GameSpec N) (StateT σ ProbComp)}
  {V : SimView N σ} {J : GameState N → σ → Prop} {pk : Fin N → PublicKey}

/-! ## The points of a request -/

/-- A sum over the points of a request, as a sum over all points. -/
theorem sum_request (u : Fin N) (m : Message) (f : Pt N → ℝ≥0∞) :
    ∑ R : Randomness, f (u, m, R) =
      ∑ π : Pt N, (open Classical in if π.1 = u ∧ π.2.1 = m then f π else 0) := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · exact Finset.sum_congr rfl fun R _ => (ite_eq_left ⟨rfl, rfl⟩).symm
    · intro m' _ hm'
      exact Finset.sum_eq_zero fun R _ => ite_eq_right fun h => hm' h.2
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hu' h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The points of a request that was not answered, of a user that was asked for at most `r`
messages, are among those that pay. -/
theorem request_le_pullSum {r : ℕ} {g : GameState N} (ℓ : D → Option Rng)
    (request : Fin N × Message) (hans : g.answer request = none)
    (hex : ¬ g.Exhausted r request.1) :
    ∑ R : Randomness, pullWeight (meet pk ℓ (request.1, request.2, R)) ≤ pullSum r pk g ℓ := by
  classical
  rw [sum_request request.1 request.2 fun π => pullWeight (meet pk ℓ π)]
  unfold pullSum pullTerm
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hπ : π.1 = request.1 ∧ π.2.1 = request.2
  · have hreq : (π.1, π.2.1) = request := by rw [hπ.1, hπ.2]
    rw [ite_eq_left hπ, hreq, ite_eq_left ⟨hans, hπ.1 ▸ hex⟩]
  · rw [ite_eq_right hπ]
    exact bot_le

/-- After a signature, a point of another request pays at most what it paid before. -/
theorem pullTerm_after_le (hL : Laws V impl pk J) (hpk : Function.Injective pk) (r : ℕ)
    {g : GameState N} {z : σ} (hJ : J g z) (request : Fin N × Message)
    {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z))
    {π : Pt N} (hπ : (π.1, π.2.1) ≠ request) :
    pullTerm r pk (g.after request w.1) (V.log w.2) π ≤ pullTerm r pk g (V.log z) π := by
  classical
  unfold pullTerm
  by_cases hafter : (g.after request w.1).answer (π.1, π.2.1) = none ∧
      ¬ (g.after request w.1).Exhausted r π.1
  · obtain ⟨hne, hnone⟩ := GameState.answer_after_eq_none hafter.1
    have hex : ¬ g.Exhausted r π.1 := fun h => hafter.2
      (lt_of_lt_of_le h (g.requests_le_after request w.1 π.1))
    have hlog : V.log w.2 (dIn pk π) = V.log z (dIn pk π) :=
      log_of_mem_signVia hL hpk hJ hw fun heq => hπ heq
    rw [ite_eq_left hafter, ite_eq_left ⟨hnone, hex⟩, meet_congr hlog]
  · rw [ite_eq_right hafter]
    exact bot_le

/-- After a signature, the points of its request pay nothing. -/
theorem pullTerm_after_self (r : ℕ) (g : GameState N) (request : Fin N × Message)
    (found : Option (Signature × Index × Sel)) (ℓ : D → Option Rng) {π : Pt N}
    (hπ : (π.1, π.2.1) = request) : pullTerm r pk (g.after request found) ℓ π = 0 := by
  classical
  unfold pullTerm
  refine ite_eq_right fun h => ?_
  have hsome := GameState.isSome_answer_after_self g request found
  have h1 := h.1
  rw [hπ] at h1
  rw [h1] at hsome
  exact absurd hsome (by simp)

/-- **The points of a request stop paying once it is answered.** -/
theorem pullSum_after_le (hL : Laws V impl pk J) (hpk : Function.Injective pk) (r : ℕ)
    {g : GameState N} {z : σ} (hJ : J g z) (request : Fin N × Message)
    (hans : g.answer request = none) (hex : ¬ g.Exhausted r request.1)
    {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)) :
    pullSum r pk (g.after request w.1) (V.log w.2) +
        ∑ R : Randomness, pullWeight (meet pk (V.log z) (request.1, request.2, R)) ≤
      pullSum r pk g (V.log z) := by
  classical
  rw [sum_request request.1 request.2 fun π => pullWeight (meet pk (V.log z) π)]
  unfold pullSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hπ : π.1 = request.1 ∧ π.2.1 = request.2
  · have hreq : (π.1, π.2.1) = request := by rw [hπ.1, hπ.2]
    rw [pullTerm_after_self r g request w.1 _ hreq, ite_eq_left hπ, zero_add]
    unfold pullTerm
    rw [hreq, ite_eq_left ⟨hans, hπ.1 ▸ hex⟩]
  · rw [ite_eq_right hπ, add_zero]
    exact pullTerm_after_le hL hpk r hJ request hw fun heq =>
      hπ ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- After a signature, no point pays more than before. -/
theorem pullSum_after_le' (hL : Laws V impl pk J) (hpk : Function.Injective pk) (r : ℕ)
    {g : GameState N} {z : σ} (hJ : J g z) (request : Fin N × Message)
    {w : Option (Signature × Index × Sel) × σ}
    (hw : w ∈ support ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)) :
    pullSum r pk (g.after request w.1) (V.log w.2) ≤ pullSum r pk g (V.log z) := by
  classical
  unfold pullSum
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hπ : (π.1, π.2.1) = request
  · rw [pullTerm_after_self r g request w.1 _ hπ]
    exact bot_le
  · exact pullTerm_after_le hL hpk r hJ request hw hπ

/-! ## A signature -/

/-- **A signature raises the potential of the covered digests by at most the cost of the
touched points of its request**, in expectation, while its user was asked for fewer than `r`
messages and its base randomizer is uniform. -/
theorem expectedValue_sign_coverGameX_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    (qH r : ℕ) {g : GameState N} {z : σ} (hJ : J g z) (hO : OpenedLanded g)
    (request : Fin N × Message)
    (hwalk : ∀ f : Randomness → ℝ≥0∞,
      expectedValue ((impl (.inr (.inl (request.1, request.2)))).run z) (fun w => f w.1) =
        average f)
    (hlt : g.requests request.1 < r) :
    expectedValue ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)
        (fun w => min 1 (coverGameX V pk qH r (g.after request w.1, w.2))) ≤
      min 1 (coverGameX V pk qH r (g, z)) +
        ∑ R : Randomness, pullWeight (meet pk (V.log z) (request.1, request.2, R)) := by
  classical
  rw [run_signVia, expectedValue_bind]
  obtain ⟨Fw, hFw⟩ : ∃ Fw : Randomness → ℝ≥0∞, Fw = fun R0 =>
      min 1 (coverGameX V pk qH r (g, z)) +
        walkLoss (1 - landProb) (fun R' => meet pk (V.log z) (request.1, request.2, R'))
          digestAttemptLimit R0 := ⟨_, rfl⟩
  refine (expectedValue_mono_of_support (h := fun w1 : Randomness × σ => Fw w1.1)
    fun w1 hw1 => ?_).trans ?_
  · obtain ⟨hJ1, hlog1, hdead1⟩ := hL.walk_mem g z request.1 request.2 w1 hJ hw1
    rw [hFw]
    dsimp only
    refine (expectedValue_signFrom_le hL hpk qH r hO request hlt digestAttemptLimit le_rfl
      w1.1 w1.2 hJ1).trans ?_
    rw [hlog1]
    exact add_le_add (min_le_min le_rfl (coverGameX_hash_le rfl rfl le_rfl
      (fun π => by rw [hlog1]) hdead1)) le_rfl
  · refine (le_of_eq (hwalk Fw)).trans ?_
    rw [hFw, average_add, average_const]
    exact add_le_add le_rfl (average_walkLoss_le_pull _ digestAttemptLimit)

/-- **A signature for a user that was asked for fewer than `r` messages does not raise the
potential in expectation.** -/
theorem coverPot_sign_le (hL : Laws V impl pk J) (hpk : Function.Injective pk) (qH r : ℕ)
    {g : GameState N} {z : σ} (hJ : J g z) (hO : OpenedLanded g) (request : Fin N × Message)
    (hans : g.answer request = none)
    (hwalk : ∀ f : Randomness → ℝ≥0∞,
      expectedValue ((impl (.inr (.inl (request.1, request.2)))).run z) (fun w => f w.1) =
        average f)
    (hlt : g.requests request.1 < r) :
    expectedValue ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)
        (fun w => coverPot V pk qH r (g.after request w.1, w.2)) ≤
      coverPot V pk qH r (g, z) := by
  classical
  have hex : ¬ g.Exhausted r request.1 := by
    unfold GameState.Exhausted
    omega
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ≥0∞, a = ∑ R : Randomness,
      pullWeight (meet pk (V.log z) (request.1, request.2, R)) := ⟨_, rfl⟩
  have ha : a ≤ pullSum r pk g (V.log z) := by
    rw [ha_def]
    exact request_le_pullSum (V.log z) request hans hex
  have hatop : a ≠ ⊤ := by
    rw [ha_def]
    exact ENNReal.sum_ne_top.mpr fun R _ => pullWeight_ne_top _
  have hX := expectedValue_sign_coverGameX_le hL hpk qH r hJ hO request hwalk hlt
  rw [← ha_def] at hX
  refine (expectedValue_mono_of_support (h := fun w =>
    min 1 (coverGameX V pk qH r (g.after request w.1, w.2)) +
      (pullSum r pk g (V.log z) - a + ((qH - g.hashes : ℕ) : ℝ≥0∞) * hashCost))
    fun w hw => ?_).trans ?_
  · have hA : pullSum r pk (g.after request w.1) (V.log w.2) + a ≤ pullSum r pk g (V.log z) := by
      rw [ha_def]
      exact pullSum_after_le hL hpk r hJ request hans hex hw
    unfold coverPot
    exact add_le_add le_rfl (add_le_add (ENNReal.le_sub_of_add_le_right hatop hA) le_rfl)
  · rw [expectedValue_add]
    refine (add_le_add hX (expectedValue_le_of_le _ fun _ => le_rfl)).trans (le_of_eq ?_)
    unfold coverPot
    rw [add_assoc, ← add_assoc a, add_tsub_cancel_of_le ha]

/-- **A signature for a user that was asked for `r` messages or more does not raise the
potential**, on any outcome. -/
theorem coverPot_sign_exhausted_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    (qH r : ℕ) {g : GameState N} {z : σ} (hJ : J g z) (request : Fin N × Message)
    (hge : r ≤ g.requests request.1) :
    expectedValue ((simulateQ impl (signVia (pk request.1) request.1 request.2)).run z)
        (fun w => coverPot V pk qH r (g.after request w.1, w.2)) ≤
      coverPot V pk qH r (g, z) :=
  expectedValue_le_const_of_support fun _w hw => coverPot_le_of
    (coverGameX_sign_exhausted_le hL hpk qH r hJ request hge hw)
    (pullSum_after_le' hL hpk r hJ request hw) le_rfl

/-! ## The bound -/

/-- The digest asks the unified oracle for its one call, whatever answers it gets. -/
theorem logH_messageDigest (H : HashFun) (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) :
    logH H (messageDigest P root m R : OracleComp SchemeHashSpec _) =
      [.inl (messageDigestInput P root m R)] := by
  have hcall : (messageDigestCall P root m R : OracleComp SchemeHashSpec _) =
      liftM (SchemeHashSpec.query (.inl (messageDigestInput P root m R))) >>= pure := by
    rw [bind_pure]
    rfl
  rw [messageDigest_eq_map, logH_map, hcall, logH_query_bind, logH_pure]
  rfl

/-- **The digest of the forgery is covered, from the log of the answers**: when every input of the
digest of the forgery under the answers of the log `ℓ` (`default` where it has none) was answered,
the game gave no signature with its randomizer for its request, its user was asked for at most `r`
messages, and the selections that the game opened for this user at the index of this digest cover
its selection, then `CoverHit r pk o ℓ`. -/
theorem coverHit_of_logged {r : ℕ} {o : Outcome N} {ℓ : D → Option Rng}
    (hlogged : ∀ input ∈ logH (fun x => (ℓ x).getD default)
        (messageDigest (pk o.1.1.1).parameter (pk o.1.1.1).root o.1.1.2.message
          o.1.1.2.signature.randomness : OracleComp SchemeHashSpec _),
      (ℓ input).isSome = true)
    (hnosig : ¬ ∃ e ∈ o.2.signed, e.1 = (o.1.1.1, o.1.1.2.message) ∧
      ∃ sig, e.2 = some sig ∧ sig.randomness = o.1.1.2.signature.randomness)
    (hreq : o.2.requests o.1.1.1 ≤ r)
    (hcov : forsCovers
      (o.2.opened.filterMap fun e =>
        if e.1 = o.1.1.1 ∧ e.2.1 = digestIndex (evalH (fun x => (ℓ x).getD default)
          (messageDigest (pk o.1.1.1).parameter (pk o.1.1.1).root o.1.1.2.message
            o.1.1.2.signature.randomness : OracleComp SchemeHashSpec _))
        then some e.2.2 else none)
      (digestLeaves (evalH (fun x => (ℓ x).getD default)
        (messageDigest (pk o.1.1.1).parameter (pk o.1.1.1).root o.1.1.2.message
          o.1.1.2.signature.randomness : OracleComp SchemeHashSpec _)))) :
    CoverHit r pk o ℓ := by
  set π : Pt N := (o.1.1.1, o.1.1.2.message, o.1.1.2.signature.randomness) with hπ
  have hsome : (ℓ (dIn pk π)).isSome = true :=
    hlogged _ (by rw [logH_messageDigest]; exact List.mem_singleton.mpr rfl)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hdig : evalH (fun x => (ℓ x).getD default)
      (messageDigest (pk o.1.1.1).parameter (pk o.1.1.1).root o.1.1.2.message
        o.1.1.2.signature.randomness : OracleComp SchemeHashSpec _) = digestOfAnswer y.1 := by
    have h := evalH_messageDigest_dIn (pk := pk) (fun x => (ℓ x).getD default) π
    rw [hy] at h
    exact h
  rw [hdig] at hcov
  exact ⟨y, hy, hnosig, hreq, hcov⟩

/-- **What the game against the simulator keeps**, with the invariant `I` of its states:

* `I` gives the invariant `J` of the laws of the simulator;
* the base randomizer of a request that the game did not answer is uniform;
* the instances of the opened indices are not dead;
* the queries of the adversary and of the verification keep `I`. -/
structure GameLaws (V : SimView N σ) (impl : QueryImpl (GameSpec N) (StateT σ ProbComp))
    (pk : Fin N → PublicKey) (J : GameState N → σ → Prop) (qH : ℕ)
    (I : GameState N × σ → Prop) : Prop where
  inv_J : ∀ s, I s → J s.1 s.2
  walk_uniform : ∀ (g : GameState N) (z : σ) (u : Fin N) (m : Message), I (g, z) →
    g.answer (u, m) = none → ∀ f : Randomness → ℝ≥0∞,
      expectedValue ((impl (.inr (.inl (u, m)))).run z) (fun w => f w.1) = average f
  alive : ∀ (g : GameState N) (z : σ), I (g, z) → ∀ e ∈ g.opened, ¬ V.dead z e.1 e.2.1
  pres : QueryImpl.PreservesInv (coverStack impl qH pk) I
  pres_world : QueryImpl.PreservesInv (coverWorld impl qH) I

/-- The queries of the verification keep the opened indices. -/
theorem opened_of_mem_coverWorld (qH : ℕ) (t : UWorld.Domain) (s : GameState N × σ)
    {w : UWorld.Range t × GameState N × σ} (hw : w ∈ support ((coverWorld impl qH t).run s)) :
    w.2.1.opened = s.1.opened := by
  obtain ⟨g, z⟩ := s
  rcases t with n | x
  · rw [coverWorld_sample_run, support_map] at hw
    obtain ⟨v, -, rfl⟩ := hw
    rfl
  · rw [coverWorld_hash_run] at hw
    split_ifs at hw
    · rw [support_map] at hw
      obtain ⟨v, -, rfl⟩ := hw
      rfl
    · rw [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      rfl

/-- **The queries of the adversary keep the opened indices in the kept subtree.** -/
theorem preservesInv_coverStack (hL : Laws V impl pk J) {qH : ℕ} {I : GameState N × σ → Prop}
    (hG : GameLaws V impl pk J qH I) :
    QueryImpl.PreservesInv (coverStack impl qH pk) fun s => I s ∧ OpenedLanded s.1 := by
  rintro (t | request) ⟨g, z⟩ hs w hw
  · refine ⟨hG.pres _ _ hs.1 w hw, ?_⟩
    rw [coverStack_world] at hw
    rw [OpenedLanded, opened_of_mem_coverWorld qH t (g, z) hw]
    exact hs.2
  · refine ⟨hG.pres _ _ hs.1 w hw, ?_⟩
    rw [coverStack_sign_run] at hw
    cases hans : g.answer request with
    | some answer =>
      rw [hans] at hw
      dsimp only at hw
      rw [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hs.2
    | none =>
      rw [hans] at hw
      dsimp only at hw
      rw [support_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact hs.2.after request (frame_of_mem_signVia hL (hG.inv_J _ hs.1) hv).2.2

theorem preservesInv_coverWorld {qH : ℕ} {I : GameState N × σ → Prop}
    (hG : GameLaws V impl pk J qH I) :
    QueryImpl.PreservesInv (coverWorld impl qH) fun s => I s ∧ OpenedLanded s.1 := by
  intro t s hs w hw
  refine ⟨hG.pres_world _ _ hs.1 w hw, ?_⟩
  rw [OpenedLanded, opened_of_mem_coverWorld qH t s hw]
  exact hs.2

/-- **No query of the adversary raises the potential in expectation.** -/
theorem expectedValue_coverStack_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    {qH : ℕ} (r : ℕ) {I : GameState N × σ → Prop} (hG : GameLaws V impl pk J qH I)
    (t : (UWorld + SignSpec N).Domain) (s : GameState N × σ) (hs : I s ∧ OpenedLanded s.1) :
    expectedValue ((coverStack impl qH pk t).run s) (fun w => coverPot V pk qH r w.2) ≤
      coverPot V pk qH r s := by
  obtain ⟨g, z⟩ := s
  have hJ : J g z := hG.inv_J _ hs.1
  rcases t with (n | x) | request
  · rw [coverStack_world, coverWorld_sample_run, expectedValue_map]
    refine expectedValue_le_const_of_support fun w hw => ?_
    obtain ⟨hlog, hdead⟩ := hL.sample_mem g z n w hJ hw
    exact coverPot_le_of (coverGameX_hash_le rfl rfl le_rfl (fun π => by rw [hlog]) hdead)
      (le_of_eq (by rw [hlog])) le_rfl
  · rw [coverStack_world, coverWorld_hash_run]
    split_ifs with hlt
    · rw [expectedValue_map]
      exact coverPot_hash_le hL hpk qH r hJ hlt x
    · rw [expectedValue_pure]
      exact le_rfl
  · rw [coverStack_sign_run]
    cases hans : g.answer request with
    | some answer =>
      dsimp only
      rw [expectedValue_pure]
    | none =>
      dsimp only
      rw [expectedValue_map]
      by_cases hlt : g.requests request.1 < r
      · exact coverPot_sign_le hL hpk qH r hJ hs.2 request hans
          (hG.walk_uniform g z request.1 request.2 hs.1 hans) hlt
      · exact coverPot_sign_exhausted_le hL hpk qH r hJ request (by omega)

/-- **The digest of the forgery is covered with probability at most
`qH · coverMax + qH · 2 / 2^160`**, in the game against a simulator that satisfies the laws, from
a state where the unified oracle was not asked. -/
theorem expectedValue_coverHit_le (hL : Laws V impl pk J) (hpk : Function.Injective pk)
    {qH : ℕ} (r : ℕ) {I : GameState N × σ → Prop} (hG : GameLaws V impl pk J qH I) (A : Main N)
    {z : σ} (hz : I ({}, z)) (hlog : ∀ x, V.log z x = none) :
    expectedValue ((simulateQ impl (play qH A pk)).run z)
        (fun w => open Classical in if CoverHit r pk w.1 (V.log w.2) then (1 : ℝ≥0∞) else 0) ≤
      qH * coverMax forsCovers totalHeight subtreeHeight N r + qH * hashCost := by
  classical
  refine (expectedValue_play_le impl qH A pk (fun s => I s ∧ OpenedLanded s.1)
    (preservesInv_coverStack hL hG) (preservesInv_coverWorld hG) (coverPot V pk qH r)
    (expectedValue_coverStack_le hL hpk r hG) ⟨hz, fun e he => absurd he (by simp)⟩ _
    fun forgery s hs => ?_).trans (coverPot_start V qH r hlog)
  obtain ⟨g, z'⟩ := s
  dsimp only
  split_ifs with hcov
  · exact one_le_coverPot V qH r (hG.alive g z' hs.1) forgery hcov
  · exact bot_le

end leanSphincs.MultiUser.Core

end
