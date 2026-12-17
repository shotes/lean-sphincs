module

public import Proof.Transfer.OneUser

/-! # The counted run of a classical adversary

Two facts about `countedOracles` (`Model/SufCma.lean`): a run from a transcript `L` and counts `C`
is the run from the empty transcript and zero counts, with `L` prepended and `C` added
(`run_countedOracles_shift`); and the run never counts `signTarget`
(`signTarget_eq_zero_of_mem_support`). -/

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumSanity

open Model Transfer

variable {Seed PK SK M Sig : Type} (scheme : SignatureScheme Seed PK SK M Sig)

/-- A run from `(L, C)` is the run from `([], 0)` with `L` prepended to the transcript and `C`
added to the counts. -/
theorem run_countedOracles_shift {numUsers : ℕ} {α : Type} (secretKeys : Fin numUsers → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle numUsers M Sig) α)
    (L : QueryLog (SigningOracle numUsers M Sig)) (C : QueryCounts) :
    (simulateQ (countedOracles scheme secretKeys) oa).run (L, C) =
      (fun z ↦ (z.1, L ++ z.2.1, C + z.2.2)) <$>
        (simulateQ (countedOracles scheme secretKeys) oa).run ([], 0) := by
  induction oa using OracleComp.inductionOn generalizing L C with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | ⟨user, message⟩
    · rw [usersRun_query_bind_inl, usersRun_query_bind_inl, map_bind]
      refine bind_congr fun u ↦ ?_
      rw [ih u L]
      conv_rhs => rw [ih u []]
      rw [Functor.map_map]
      congr 1
      funext z
      simp [add_assoc]
    · rw [usersRun_query_bind_inr, usersRun_query_bind_inr, map_bind]
      refine bind_congr fun r ↦ ?_
      rw [ih r.1 (L ++ _)]
      conv_rhs => rw [ih r.1 ([] ++ _)]
      rw [Functor.map_map]
      congr 1
      funext z
      simp [add_assoc]

/-- The adversary's phase never counts `signTarget`. -/
theorem signTarget_eq_zero_of_mem_support {numUsers : ℕ} {α : Type}
    (secretKeys : Fin numUsers → SK)
    (oa : OracleComp (RandomPermutationOracles + SigningOracle numUsers M Sig) α) :
    ∀ (L : QueryLog (SigningOracle numUsers M Sig)) (C : QueryCounts), C .signTarget = 0 →
      ∀ z ∈ support ((simulateQ (countedOracles scheme secretKeys) oa).run (L, C)),
        z.2.2 .signTarget = 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro L C hC z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hC
  | query_bind t k ih =>
    intro L C hC z hz
    rcases t with t | ⟨user, message⟩
    · rw [usersRun_query_bind_inl, mem_support_bind_iff] at hz
      obtain ⟨u, -, hz⟩ := hz
      exact ih u _ _ (by simpa [QueryCounts.single] using hC) z hz
    · rw [usersRun_query_bind_inr, mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      exact ih r.1 _ _ (by simp [QueryCounts.single, hC]) z hz

end leanSphincs.QuantumSanity
