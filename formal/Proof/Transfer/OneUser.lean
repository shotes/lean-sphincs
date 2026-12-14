module

public import Proof.Transfer.SingleUser
public import Proof.Spec.Eager

@[expose] public section

/-!
# One user: the statement's game and the one-key game

The statement's game (`Model/SufCma.lean`) with `numUsers = 1` is the one-key game of the proofs
(`Proof/Transfer/SingleUser.lean`) with the adversary that drops the user from its signing requests
and from its forgery (`oneKeyAdversary`): the two games return the same winning bit and the same
counts (`forgeryGame_one`), and in the first the count `sign` is at most the count `signTarget`, as
the one user is the user of the forgery (`sign_le_signTarget_of_mem_support`). So one-key security
up to `maxSignings` signatures is security for one user under the bound `maxSignings` on
`signTarget` (`stronglyUnforgeable_one`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Transfer

open Model

variable {Seed PK SK M Sig : Type}

/-! ## The adversary of the one-key game -/

/-- The queries of an adversary against one user, as queries of the one-key game: a coin or a call
of `π` or `π⁻¹` as it is, a signing request without its user. -/
def toOneKey :
    QueryImpl (RandomPermutationOracles + SigningOracle 1 M Sig)
      (OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)))
  | .inl t => liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query (.inl t))
  | .inr (_, message) => liftM ((RandomPermutationOracles + (M →ₒ Option Sig)).query (.inr message))

/-- The adversary of the one-key game made from an adversary against one user: the user dropped
from its signing requests and from its forgery. -/
def oneKeyAdversary (adversary : Adversary 1 PK M Sig) :
    PK → OracleComp (RandomPermutationOracles + (M →ₒ Option Sig)) (M × Sig) :=
  fun pk ↦ (fun r ↦ (r.2.1, r.2.2)) <$> simulateQ toOneKey (adversary fun _ ↦ pk)

/-- An entry of the transcript without its user. -/
def oneKeyEntry (entry : (_ : Fin 1 × M) × Option Sig) : (_ : M) × Option Sig :=
  ⟨entry.1.2, entry.2⟩

/-! ## The adversary's phase -/

variable (scheme : SignatureScheme Seed PK SK M Sig)

/-- A call of `π` or `π⁻¹`, or a coin, in the counted run: passed on and counted as `direct`. -/
theorem usersRun_query_bind_inl {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t →
      OracleComp (RandomPermutationOracles + SigningOracle numUsers M Sig) α)
    (L : QueryLog (SigningOracle numUsers M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys)
      (liftM ((RandomPermutationOracles + SigningOracle numUsers M Sig).query (.inl t)) >>= k)).run
        (L, C) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦
        (simulateQ (countedOracles scheme secretKeys) (k u)).run
          (L, C + QueryCounts.single .direct (permutationCallCost t)) := by
  simp [countedOracles]

/-- A signing request in the counted run: signed under the user's key, logged and counted. -/
theorem usersRun_query_bind_inr {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (user : Fin numUsers) (message : M)
    (k : Option Sig → OracleComp (RandomPermutationOracles + SigningOracle numUsers M Sig) α)
    (L : QueryLog (SigningOracle numUsers M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys)
      (liftM ((RandomPermutationOracles + SigningOracle numUsers M Sig).query
        (.inr (user, message))) >>= k)).run (L, C) =
      withQueryCost permutationCallCost (scheme.sign (secretKeys user) message) >>= fun r ↦
        (simulateQ (countedOracles scheme secretKeys) (k r.1)).run
          (L ++ [⟨(user, message), r.1⟩],
            C + QueryCounts.single .sign 1 + QueryCounts.single .signer r.2) := by
  simp [countedOracles]

/-- The run of an adversary against one user, with the user dropped from the transcript, is the run
of its queries in the one-key game. -/
theorem run_countedOracles_one {α : Type} (secretKeys : Fin 1 → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle 1 M Sig) α)
    (L : QueryLog (SigningOracle 1 M Sig)) (C : QueryCounts) :
    (fun z ↦ (z.1, z.2.1.map oneKeyEntry, z.2.2)) <$>
        (simulateQ (countedOracles scheme secretKeys) oa).run (L, C) =
      (simulateQ (SingleUser.countedOracles scheme (secretKeys 0)) (simulateQ toOneKey oa)).run
        (L.map oneKeyEntry, C) := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | ⟨user, message⟩
    · rw [usersRun_query_bind_inl, map_bind]
      simp [SingleUser.countedOracles, toOneKey, ih]
    · obtain rfl : user = 0 := Subsingleton.elim _ _
      rw [usersRun_query_bind_inr, map_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, toOneKey]
      simp [SingleUser.countedOracles, ih, oneKeyEntry]

/-- The count `sign` of the adversary's phase is the length of the transcript. -/
theorem sign_eq_length_of_mem_support {numUsers : ℕ} {α : Type}
    (secretKeys : Fin numUsers → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle numUsers M Sig) α) :
    ∀ (L : QueryLog (SigningOracle numUsers M Sig)) (C : QueryCounts), C .sign = L.length →
      ∀ z ∈ support ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C)),
        z.2.2 .sign = z.2.1.length := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro L C hLC z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hLC
  | query_bind t k ih =>
    intro L C hLC z hz
    rcases t with t | ⟨user, message⟩
    · rw [usersRun_query_bind_inl, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      exact ih u _ _ (by simpa [QueryCounts.single] using hLC) z hz
    · rw [usersRun_query_bind_inr, mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      exact ih r.1 _ _ (by simp [QueryCounts.single, hLC]) z hz

/-! ## The two games -/

variable [DecidableEq M] [DecidableEq Sig]

/-- With one user, the statement's game returns the winning bit and the counts of the one-key game
with `oneKeyAdversary`. -/
theorem forgeryGame_one (adversary : Adversary 1 PK M Sig) :
    (fun result ↦ (result.won, result.counts)) <$> forgeryGame scheme adversary =
      SingleUser.forgeryGame scheme (oneKeyAdversary adversary) := by
  simp only [forgeryGame, SingleUser.forgeryGame, oneKeyAdversary, Fin.mOfFn_succ, Fin.mOfFn_zero,
    bind_assoc, pure_bind, map_bind]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  have hkeys : ∀ user : Fin 1,
      (Fin.cons keys (Fin.elim0 : Fin 0 → (PK × SK) × ℕ) : Fin 1 → (PK × SK) × ℕ) user = keys :=
    fun user ↦ by rw [Fin.fin_one_eq_zero user]; rfl
  simp only [hkeys, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hrun := run_countedOracles_one scheme (fun _ ↦ keys.1.2) (adversary fun _ ↦ keys.1.1) [] 0
  rw [List.map_nil] at hrun
  rw [simulateQ_map, StateT.run_map, ← hrun]
  simp only [bind_map_left, map_pure]
  refine bind_congr fun z ↦ bind_congr fun v ↦ ?_
  congr 3
  swap
  · rw [List.length_map, List.countP_eq_length.mpr fun e _ ↦ by
      simp [Subsingleton.elim e.1.1 z.1.1]]
  rw [decide_eq_decide]
  refine not_congr ⟨fun ⟨e, he, h1, h2⟩ ↦
    ⟨oneKeyEntry e, List.mem_map_of_mem he, congrArg Prod.snd h1, h2⟩, fun ⟨e', he', h1, h2⟩ ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  exact ⟨e, he, Prod.ext (Subsingleton.elim _ _) h1, h2⟩

/-- With one user, the count `sign` is at most the count `signTarget`. -/
theorem sign_le_signTarget_of_mem_support (adversary : Adversary 1 PK M Sig)
    (result : GameResult) (h : result ∈ support (forgeryGame scheme adversary)) :
    result.counts .sign ≤ result.counts .signTarget := by
  simp only [forgeryGame, Fin.mOfFn_succ, Fin.mOfFn_zero, bind_assoc, pure_bind,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨_, _, _, _, z, hz, _, _, hresult⟩ := h
  subst hresult
  have hlen := sign_eq_length_of_mem_support scheme _ _ [] 0 rfl z hz
  have hcount : z.2.1.countP (fun entry ↦ entry.1.1 = z.1.1) = z.2.1.length :=
    List.countP_eq_length.mpr fun e _ ↦ by simp [Subsingleton.elim e.1.1 z.1.1]
  simp only [QueryCounts.single, Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true,
    Pi.single_eq_of_ne, Pi.single_eq_same, add_zero, hlen, hcount]
  omega

/-- A computation of the model run after a map. -/
theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (game : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> game) = f <$> runWithRandomPermutation game := by
  simp [runWithRandomPermutation]

/-- Security in the one-key game up to `maxSignings` signatures is security for one user under the
bound `maxSignings` on the signing requests for the user of the forgery. -/
theorem stronglyUnforgeable_one {maxSignings : ℕ} {mode : Finset QueryKind} {securityBits : ℕ}
    (h : SingleUser.StronglyUnforgeable scheme maxSignings mode securityBits) :
    StronglyUnforgeable scheme 1 maxSignings mode securityBits := by
  intro numUsers hlow hhigh q hq adversary
  obtain rfl : numUsers = 1 := le_antisymm hhigh hlow
  refine le_trans ?_ (h q hq (oneKeyAdversary adversary))
  rw [SingleUser.advantage, ← forgeryGame_one, runWithRandomPermutation_map, prEvent_map, advantage]
  refine prEvent_mono_of_support _ _ _ fun r hr hwin ↦ ?_
  have hsign := sign_le_signTarget_of_mem_support scheme adversary r
    (support_simulateQ_run'_subset _ _ _ hr)
  obtain ⟨hw, hwork, htarget⟩ := hwin
  exact ⟨hw, hwork, hsign.trans htarget⟩

end leanSphincs.Transfer

end
