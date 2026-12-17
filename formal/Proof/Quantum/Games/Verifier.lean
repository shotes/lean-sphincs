module

public import Proof.Quantum.Games.Public
public import Proof.Spec.VerifyAccept

@[expose] public section

/-! The verifier's permutation footprint at *any* purported forgery. The reference permutation
and the public key need not be independent of the output. -/

namespace leanSphincs.QuantumGame

open Model Spec Signing OracleComp OracleSpec

abbrev BasisQuery := PermutationQuery KeccakState

def basisAnswer (π : Equiv.Perm KeccakState) : BasisQuery → KeccakState
  | .forward x => π x
  | .inverse y => π.symm y

private def answer (π : Equiv.Perm KeccakState) : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr q => basisAnswer π q

variable {α : Type} (π : Equiv.Perm KeccakState)

private theorem deterministic_query (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → Perm α) :
    deterministic π (liftM (RandomPermutationOracles.query t) >>= k) =
      deterministic π (k (answer π t)) := by
  rw [deterministic, simulateQ_bind, evalWithAnswerFn_bind, simulateQ_liftM_query]
  cases t with
  | inl n => rfl
  | inr q => cases q <;> rfl

/-- One concrete run suffices: if every answer on this run agrees, the other computation
follows exactly the same branches. No bound on an inconsistent answer history is needed. -/
theorem basis_footprint (x : Perm α) :
    ∃ L : List BasisQuery, L.length = (deterministic π (withQueryCost permutationCallCost x)).2 ∧
      ∀ τ : Equiv.Perm KeccakState, (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) →
        deterministic π x = deterministic τ x := by
  induction x using OracleComp.inductionOn with
  | pure a => exact ⟨[], rfl, fun _ _ ↦ rfl⟩
  | query_bind t k ih =>
    obtain ⟨L, hL, h⟩ := ih (answer π t)
    have hcost : (deterministic π (withQueryCost permutationCallCost
        (liftM (RandomPermutationOracles.query t) >>= k))).2 = permutationCallCost t + L.length := by
      rw [withQueryCost_query_bind, deterministic_query, hL]
      simp only [deterministic, simulateQ_bind, evalWithAnswerFn_bind, simulateQ_pure,
        evalWithAnswerFn_pure]
    cases t with
    | inl n =>
      refine ⟨L, by rw [hcost, permutationCallCost, zero_add], fun τ hτ ↦ ?_⟩
      rw [deterministic_query, deterministic_query]
      exact h τ hτ
    | inr q =>
      refine ⟨q :: L, by rw [hcost, permutationCallCost, List.length_cons, Nat.add_comm],
        fun τ hτ ↦ ?_⟩
      have eq : answer π (.inr q) = answer τ (.inr q) := hτ q List.mem_cons_self
      rw [deterministic_query, deterministic_query, ← eq]
      exact h τ fun t ht ↦ hτ t (List.mem_cons_of_mem _ ht)

theorem verifier_footprint (pk : PK) (f : F) :
    ∃ L : List BasisQuery, L.length ≤ 920 ∧
      ∀ τ : Equiv.Perm KeccakState, (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) →
        (Gen.verify (hashesOf π) pk f.1.toList f.2).run =
        (Gen.verify (hashesOf τ) pk f.1.toList f.2).run := by
  obtain ⟨L, hL, h⟩ := basis_footprint π (verify pk f.1.toList f.2)
  refine ⟨L, ?_, fun τ hτ ↦ ?_⟩
  · rw [hL, deterministic, simulateQ_verify_cost, evalWithAnswerFn_pure, ← verifyCalls_eq]
    exact verify_calls_le _ (hashesOf_sized π) _ _ _
  · simpa only [deterministic, simulateQ_verify, evalWithAnswerFn_pure] using h τ hτ

end leanSphincs.QuantumGame
