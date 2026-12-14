module

public import Model.SufCma

@[expose] public section

/-!
# The game of the statement for many users, unfolded

The game of the statement (`Model/SufCma.lean`) in three steps: the keys of the users, each with the
count of its calls of `π` (`userKeys`), the adversary's phase, and the rest of the game
(`usersTail`). `usersGame` is these steps in turn, with the user of the forgery next to the result
(`forgeryGame_eq_users`).
-/

open OracleComp OracleSpec

namespace leanSphincs.Transfer

open Model

variable {Seed PK SK M Sig : Type}

/-- `Fin.mOfFn` commutes with a simulation. -/
theorem simulateQ_mOfFn {ι : Type} {spec : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m) {α : Type} :
    ∀ (n : ℕ) (g : Fin n → OracleComp spec α),
      simulateQ impl (Fin.mOfFn n g) = Fin.mOfFn n fun j ↦ simulateQ impl (g j)
  | 0, _ => by simp [Fin.mOfFn_zero]
  | n + 1, g => by
    simp only [Fin.mOfFn_succ, simulateQ_bind, simulateQ_pure, simulateQ_mOfFn impl n]

variable (scheme : SignatureScheme Seed PK SK M Sig)

/-- The keys of one user in the game: a seed, and key generation with its calls of `π` counted. -/
noncomputable def userKeys : OracleComp RandomPermutationOracles ((PK × SK) × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  withQueryCost permutationCallCost (scheme.generateKeys seed)

/-- The game of the statement after the adversary's phase, unfolded, with the user of the forgery
next to the result. -/
noncomputable def usersTail [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (keys : Fin n → (PK × SK) × ℕ)
    (z : (Fin n × M × Sig) × (QueryLog (SigningOracle n M Sig) × QueryCounts)) :
    OracleComp RandomPermutationOracles (GameResult × Fin n) :=
  withQueryCost permutationCallCost (scheme.verify (keys z.1.1).1.1 z.1.2.1 z.1.2.2) >>= fun v ↦
    pure ({ won := v.1 && decide (¬∃ entry ∈ z.2.1, entry.1 = (z.1.1, z.1.2.1) ∧
              entry.2 = some z.1.2.2)
            counts := z.2.2 + QueryCounts.single .keygen (∑ user, (keys user).2) +
              QueryCounts.single .signTarget (z.2.1.countP fun entry ↦ entry.1.1 = z.1.1) +
              QueryCounts.single .verifier v.2 }, z.1.1)

/-- The game of the statement, unfolded, with the user of the forgery next to the result. -/
noncomputable def usersGame [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (adversary : Adversary n PK M Sig) :
    OracleComp RandomPermutationOracles (GameResult × Fin n) :=
  Fin.mOfFn n (fun _ ↦ userKeys scheme) >>= fun keys ↦
    (simulateQ (countedOracles scheme fun user ↦ (keys user).1.2)
      (adversary fun user ↦ (keys user).1.1)).run ([], 0) >>= usersTail scheme keys

theorem forgeryGame_eq_users [DecidableEq M] [DecidableEq Sig] {n : ℕ}
    (adversary : Adversary n PK M Sig) :
    forgeryGame scheme adversary = Prod.fst <$> usersGame scheme adversary := by
  simp only [usersGame, usersTail, map_bind, map_pure]
  rfl

end leanSphincs.Transfer

end
