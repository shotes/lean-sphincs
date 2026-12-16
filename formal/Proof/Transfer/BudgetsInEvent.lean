module

public import Proof.Transfer.BudgetsOnPaths
public import Proof.Transfer.CountingModes

@[expose] public section

/-!
# From bounds on every path to budgets in the event: correctness and the signing bound

`Model.Correct` and `Model.SignsWithin` bound the probability of a failure with the adversary's
counts within the budgets; `CorrectOnPaths` and `SignsWithinOnPaths`
(`Proof/Transfer/BudgetsOnPaths.lean`) bound adversaries within the budgets on every path. The
adversary is cut to the budgets: a query beyond a budget is not asked (`truncateCalls`, and
`truncate` of `Proof/Transfer/CountingModes.lean`). Under every fixed permutation, a run of the
counted game that fails within the budgets is a run of the game without counts that fails for the
cut adversary.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Transfer

open Model Signing

/-! ## Cutting an adversary without a signing oracle to a budget -/

/-- The answer of a call that is not asked. -/
def idleCall : (t : RandomPermutationOracles.Domain) → RandomPermutationOracles.Range t
  | .inl _ => (0 : Fin _)
  | .inr _ => (Vector.replicate 25 0 : KeccakState)

/-- A computation cut to `b` calls of `π` and `π⁻¹`: a call beyond the budget is not asked, and the
computation goes on with `idleCall`. -/
def truncateCalls {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ℕ → OracleComp RandomPermutationOracles α :=
  OracleComp.construct (fun a _ ↦ pure a)
    (fun t _ next b ↦
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦ next u (b - permutationCallCost t)
      else next (idleCall t) b) oa

theorem truncateCalls_pure {α : Type} (a : α) (b : ℕ) :
    truncateCalls (pure a : OracleComp RandomPermutationOracles α) b = pure a := rfl

theorem truncateCalls_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α) (b : ℕ) :
    truncateCalls (liftM (RandomPermutationOracles.query t) >>= k) b =
      if permutationCallCost t ≤ b then
        liftM (RandomPermutationOracles.query t) >>= fun u ↦
          truncateCalls (k u) (b - permutationCallCost t)
      else truncateCalls (k (idleCall t)) b := by
  rw [truncateCalls, OracleComp.construct_query_bind]
  rfl

/-- The cut computation makes at most `b` calls of `π` and `π⁻¹` on every path. -/
theorem truncateCalls_cost {α : Type} (oa : OracleComp RandomPermutationOracles α) (b : ℕ) :
    QueryCostAtMost (truncateCalls oa b) permutationCallCost b := by
  induction oa using OracleComp.inductionOn generalizing b with
  | pure a => trivial
  | query_bind t k ih =>
    rw [truncateCalls_query_bind]
    split
    · rename_i h
      rw [isWeightBound_query_bind_iff]
      exact ⟨h, fun u ↦ ih u _⟩
    · exact ih _ _

variable (σ : Equiv.Perm KeccakState)

/-- A failure after nothing but failures beyond the budget is beyond the budget. -/
theorem prEvent_bind_eq_zero {α β : Type} (X : OracleComp RandomPermutationOracles α)
    (F : α → OracleComp RandomPermutationOracles β) (P : β → Prop)
    (h : ∀ x, Pr{let y ← simulateQ (permutationImpl σ) (F x)}[P y] = 0) :
    Pr{let y ← simulateQ (permutationImpl σ) (X >>= F)}[P y] = 0 := by
  rw [simulateQ_bind]
  refine le_antisymm ?_ bot_le
  exact prEvent_bind_le_of_forall_le_of_support (simulateQ (permutationImpl σ) X) _ _
    fun x _ ↦ (h x).le

/-- An event after a continuation that is null whenever `Q` fails is at most the event `Q`. -/
theorem prEvent_bind_le_of_null {α β : Type} (X : ProbComp α) (F : α → ProbComp β) (P : β → Prop)
    (Q : α → Prop) (h : ∀ a, ¬Q a → Pr{let y ← F a}[P y] = 0) :
    Pr{let y ← X >>= F}[P y] ≤ Pr{let a ← X}[Q a] := by
  calc Pr{let y ← X >>= F}[P y] ≤ Pr{let a ← X >>= fun a ↦ (pure a : ProbComp α)}[Q a] :=
        prEvent_bind_mono_of_forall_le X F _ P Q fun a ↦ by
          by_cases ha : Q a
          · exact (prEvent_le_one _).trans (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _
              fun b hb ↦ by simp only [support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ ha).symm)
          · rw [h a ha]
            exact bot_le
    _ = Pr{let a ← X}[Q a] := by rw [bind_pure]

/-- The counted run of a computation within the budget `b`, against the plain run of the
computation cut to `b`. -/
theorem prEvent_withQueryCost_le_truncateCalls {α β γ : Type}
    (oa : OracleComp RandomPermutationOracles α) (b : ℕ)
    (F : α × ℕ → OracleComp RandomPermutationOracles β)
    (G : α → OracleComp RandomPermutationOracles γ) (P : β → Prop) (Q : γ → Prop)
    (hF : ∀ x n, b < n → Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] = 0)
    (hFG : ∀ x n, n ≤ b → Pr{let y ← simulateQ (permutationImpl σ) (F (x, n))}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (G x)}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ) (withQueryCost permutationCallCost oa >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ) (truncateCalls oa b >>= G)}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing b F with
  | pure a =>
    rw [withQueryCost_pure, pure_bind, truncateCalls_pure, pure_bind]
    exact hFG a 0 (Nat.zero_le _)
  | query_bind t k ih =>
    rw [withQueryCost_query_bind, truncateCalls_query_bind]
    simp only [bind_assoc, pure_bind]
    split
    · rename_i hc
      rw [bind_assoc, simulateQ_bind, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
      exact ih u (b - permutationCallCost t) (fun r ↦ F (r.1, permutationCallCost t + r.2))
        (fun x n hn ↦ hF x _ (by omega)) (fun x n hn ↦ hFG x _ (by omega))
    · rename_i hc
      refine le_trans (le_of_eq (prEvent_bind_eq_zero σ _ _ _ fun u ↦
        prEvent_bind_eq_zero σ _ _ _ fun r ↦ hF r.1 _ (by omega))) bot_le

/-! ## Correctness -/

variable {Seed PublicKey SecretKey Message Signature : Type}
  (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)

/-- The correctness game after the adversary. -/
def correctnessTail (x : Seed × Message) : OracleComp RandomPermutationOracles Bool := do
  let (publicKey, secretKey) ← scheme.generateKeys x.1
  let response ← scheme.sign secretKey x.2
  match response with
  | some signature => scheme.verify publicKey x.2 signature
  | none => pure false

theorem plainCorrectnessGame_eq (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    plainCorrectnessGame scheme adversary = adversary >>= correctnessTail scheme := rfl

theorem correctnessGame_eq (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    correctnessGame scheme adversary =
      withQueryCost permutationCallCost adversary >>= fun r ↦
        correctnessTail scheme r.1 >>= fun accepted ↦ pure (accepted, r.2) := by
  unfold correctnessGame correctnessTail
  refine bind_congr fun r ↦ ?_
  simp only [bind_assoc]
  refine bind_congr fun keys ↦ bind_congr fun response ↦ ?_
  cases response <;> simp

/-- Correctness for adversaries within the budget on every path is correctness. -/
theorem correct_of_onPaths {failure : ℕ → ℝ≥0∞} (h : CorrectOnPaths scheme failure) :
    Correct scheme failure := by
  intro q hq adversary
  refine le_trans ?_ (h q hq (truncateCalls adversary q) (truncateCalls_cost adversary q))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [correctnessGame_eq, plainCorrectnessGame_eq]
  refine prEvent_withQueryCost_le_truncateCalls σ adversary q _ _ _ _ (fun x n hn ↦ ?_)
    (fun x n hn ↦ ?_)
  · refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [simulateQ_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hr
    obtain ⟨a, -, rfl⟩ := hr
    exact fun h ↦ by simp only at h; omega
  · rw [simulateQ_bind]
    refine prEvent_bind_le_of_null _ _ _ _ fun a ha ↦ ?_
    rw [simulateQ_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fun h ↦ ha h.1

/-! ## The signing bound -/

/-- The signing oracle of the signing-cost game. -/
noncomputable def signingImpl (secretKey : SecretKey) :
    QueryImpl (RandomPermutationOracles + (Message →ₒ Option Signature))
      (OracleComp RandomPermutationOracles) :=
  QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
    (scheme.sign secretKey : QueryImpl (Message →ₒ Option Signature) _)

theorem countedSigning_query_bind {α : Type} (secretKey : SecretKey)
    (t : (RandomPermutationOracles + (Message →ₒ Option Signature)).Domain)
    (k : (RandomPermutationOracles + (Message →ₒ Option Signature)).Range t →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α) :
    simulateQ (signingImpl scheme secretKey) (withQueryCost signingRequests (withQueryCost ownCalls
        (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query t) >>= k))) =
      signingImpl scheme secretKey t >>= fun u ↦
        (fun r ↦ ((r.1.1, ownCalls t + r.1.2), signingRequests t + r.2)) <$>
          simulateQ (signingImpl scheme secretKey)
            (withQueryCost signingRequests (withQueryCost ownCalls (k u))) := by
  rw [withQueryCost_query_bind, withQueryCost_query_bind]
  simp only [bind_pure_comp, withQueryCost_map, simulateQ_bind, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, Functor.map_map]

theorem truncatedSigning_query_bind {α : Type} (secretKey : SecretKey)
    (t : (RandomPermutationOracles + (Message →ₒ Option Signature)).Domain)
    (k : (RandomPermutationOracles + (Message →ₒ Option Signature)).Range t →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α) (b₁ b₂ : ℕ)
    (h : ownCalls t ≤ b₁ ∧ signingRequests t ≤ b₂) :
    simulateQ (signingImpl scheme secretKey)
        (truncate (liftM ((RandomPermutationOracles + (Message →ₒ Option Signature)).query t) >>= k)
          b₁ b₂) =
      signingImpl scheme secretKey t >>= fun u ↦
        simulateQ (signingImpl scheme secretKey)
          (truncate (k u) (b₁ - ownCalls t) (b₂ - signingRequests t)) := by
  rw [truncate_query_bind, ite_eq_left h]
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]

/-- The counted run of an adversary with the signing oracle within the budgets `b₁` and `b₂`,
against the plain run of the adversary cut to `b₁` and `b₂`. -/
theorem prEvent_countedSigning_le_truncate {α β γ : Type} (secretKey : SecretKey)
    (oa : OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α) (b₁ b₂ : ℕ)
    (F : (α × ℕ) × ℕ → OracleComp RandomPermutationOracles β)
    (G : α → OracleComp RandomPermutationOracles γ) (P : β → Prop) (Q : γ → Prop)
    (hF : ∀ x n₁ n₂, ¬(n₁ ≤ b₁ ∧ n₂ ≤ b₂) →
      Pr{let y ← simulateQ (permutationImpl σ) (F ((x, n₁), n₂))}[P y] = 0)
    (hFG : ∀ x n₁ n₂, n₁ ≤ b₁ → n₂ ≤ b₂ →
      Pr{let y ← simulateQ (permutationImpl σ) (F ((x, n₁), n₂))}[P y] ≤
        Pr{let y ← simulateQ (permutationImpl σ) (G x)}[Q y]) :
    Pr{let y ← simulateQ (permutationImpl σ)
        (simulateQ (signingImpl scheme secretKey)
          (withQueryCost signingRequests (withQueryCost ownCalls oa)) >>= F)}[P y] ≤
      Pr{let y ← simulateQ (permutationImpl σ)
          (simulateQ (signingImpl scheme secretKey) (truncate oa b₁ b₂) >>= G)}[Q y] := by
  induction oa using OracleComp.inductionOn generalizing b₁ b₂ F with
  | pure a =>
    simp only [withQueryCost_pure, truncate_pure, simulateQ_pure, pure_bind]
    exact hFG a 0 0 (Nat.zero_le _) (Nat.zero_le _)
  | query_bind t k ih =>
    rw [countedSigning_query_bind, bind_assoc, simulateQ_bind]
    by_cases hc : ownCalls t ≤ b₁ ∧ signingRequests t ≤ b₂
    · rw [truncatedSigning_query_bind scheme secretKey t k b₁ b₂ hc, bind_assoc, simulateQ_bind]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ?_
      rw [bind_map_left]
      exact ih u (b₁ - ownCalls t) (b₂ - signingRequests t)
        (fun r ↦ F ((r.1.1, ownCalls t + r.1.2), signingRequests t + r.2))
        (fun x n₁ n₂ hn ↦ hF x (ownCalls t + n₁) (signingRequests t + n₂) (by omega))
        (fun x n₁ n₂ h₁ h₂ ↦ hFG x (ownCalls t + n₁) (signingRequests t + n₂) (by omega) (by omega))
    · refine le_trans ?_ (bot_le : (⊥ : ℝ≥0∞) ≤ _)
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ ↦ ?_
      rw [bind_map_left]
      exact (prEvent_bind_eq_zero σ _ _ _ fun r ↦ hF _ _ _ (by omega)).le

/-- The signing bound for adversaries within the budgets on every path is the signing bound. -/
theorem signsWithin_of_onPaths {maxSignings calls : ℕ} {failure : ℕ → ℝ≥0∞}
    (h : SignsWithinOnPaths scheme maxSignings calls failure) :
    SignsWithin scheme maxSignings calls failure := by
  intro q adversary
  refine le_trans ?_ (h q (fun pk ↦ truncate (adversary pk) q maxSignings)
    (fun pk ↦ truncate_permutationCost _ _ _) (fun pk ↦ truncate_signingCost _ _ _))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  unfold signingCostGame plainSigningCostGame
  rw [simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun seed ↦ ?_
  rw [simulateQ_bind, simulateQ_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun keys ↦ ?_
  obtain ⟨publicKey, secretKey⟩ := keys
  dsimp only
  refine prEvent_countedSigning_le_truncate σ scheme secretKey (adversary publicKey) q maxSignings _ _
    (fun out : Option Signature × ℕ × ℕ × ℕ ↦
      (out.1 = none ∨ calls < out.2.1) ∧ out.2.2.1 ≤ q ∧ out.2.2.2 ≤ maxSignings)
    (fun out : Option Signature × ℕ ↦ out.1 = none ∨ calls < out.2) (fun x n₁ n₂ hn ↦ ?_) (fun x n₁ n₂ h₁ h₂ ↦ ?_)
  · refine prEvent_bind_eq_zero σ _ _ _ fun y ↦ ?_
    obtain ⟨answer, c⟩ := y
    rw [simulateQ_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fun h ↦ hn ⟨h.2.1, h.2.2⟩
  · rw [simulateQ_bind]
    refine prEvent_bind_le_of_null _ _ _ _ fun y hy ↦ ?_
    obtain ⟨answer, c⟩ := y
    rw [simulateQ_pure]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fun h ↦ hy h.1

end leanSphincs.Transfer

end
