module

public import Proof.Transfer.BudgetsOnPaths
public import Proof.Adaptive.Interface
public import Proof.Spec.SigningCost
public import Proof.Spec.Main
public import Proof.Rpm.Keys

@[expose] public section

/-! From the random-oracle bound of the game of `adaptiveScheme` to `SignsWithinOnPaths` for the scheme of
`Scheme/Spec.lean`: under every fixed permutation the game of the spec's signer is that of the proofs'
signer, a slow signature of the spec being a slow or failed one of the proofs (`slow_of_counted`); then
the transfer to the two random oracles at the adversary's own count, with `Q² / 2^509`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

variable {Req Resp : Type}

/-- The signing oracle without a log is the signing phase without its log. -/
theorem simulateQ_eq_fst_phase {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    simulateQ (QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
      (sign : QueryImpl (Req →ₒ Resp) (OracleComp RandomPermutationOracles))) oa =
      Prod.fst <$> phase sign oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [phase_pure]
  | query_bind t k ih =>
    rcases t with t | r
    · rw [phase_query_bind_inl, map_bind, simulateQ_bind, simulateQ_spec_query]
      simp only [ih]
      rfl
    · rw [phase_query_bind_inr, map_bind, simulateQ_bind, simulateQ_spec_query]
      simp only [ih, Functor.map_map]
      rfl

end leanSphincs.Model

namespace leanSphincs.Spec

open Model Transfer Rpm Rpm.Cost

/-- The honest calls of the game: key generation and `limit + 1` signatures of the proofs' scheme. -/
def honestCalls (p : Profile) : ℕ := @keygenCost p.params + (p.limit + 1) * @signCost p.params

/-- The adversary of the proofs' game that runs one of the spec's: on the encoded public key, its
requests decoded and the answers encoded, its message decoded. -/
noncomputable def costAdversary (p : Profile)
    (adversary : Bytes →
      OracleComp (RandomPermutationOracles + (Vector UInt8 MSG_LEN →ₒ Option Bytes))
        (Vector UInt8 MSG_LEN)) :
    letI := p.params
    PublicKey × Seeded.SecretKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message :=
  fun keys ↦ (encoding p).request <$>
    simulateQ (translate (encoding p).request (encoding p).response)
      (adversary ((encoding p).publicKey keys.1))

/-- Under a fixed permutation, a slow or failed signature in the spec's game is a won game of
`adaptiveScheme T` against `costAdversary`. -/
theorem signingCostGame_le (p : Profile) (T : ℕ)
    (adversary : Bytes →
      OracleComp (RandomPermutationOracles + (Vector UInt8 MSG_LEN →ₒ Option Bytes))
        (Vector UInt8 MSG_LEN)) (σ : Equiv.Perm KeccakState) :
    letI := p.params
    Pr{let out ← simulateQ (permutationImpl σ) (plainSigningCostGame (scheme p) adversary)}[
        out.1 = none ∨ signFixed + T < out.2] ≤
      Pr{let b ← simulateQ (permutationImpl σ) (forgeryGameWithWin
        ((Signing.adaptiveScheme T).overPermutation keccakReading ShakeRead.bytes
          (fun _ ↦ shakeReading)) (costAdversary p adversary))}[b = true] := by
  let _ : Params := p.params
  set e := encoding p
  let A : Vector UInt8 32 → ProbComp (Option Bytes × ℕ) := fun s ↦
    (fun z ↦ (Gen.sign (counted (hashesOf σ)) (e.keysNew σ s).2 z.1.toList).run) <$>
      simulateQ (permutationImpl σ)
        (phase ((scheme p).sign (e.keysNew σ s).2) (adversary (e.keysNew σ s).1))
  let B : MasterSeed → ProbComp Bool := fun s ↦
    (fun z ↦ Signing.slowFlag T (oldSearches (keccakOf σ) (shakeOf σ) (e.keysOld σ s).2 z.1)) <$>
      simulateQ (permutationImpl σ) (phase (fun r ↦ simulateQ Signing.overPi
        (Seeded.sign (e.keysOld σ s).2 r : OracleComp TwoHash (Option Signature)))
        (costAdversary p adversary (e.keysOld σ s)))
  have hN : simulateQ (permutationImpl σ) (plainSigningCostGame (scheme p) adversary) =
      (scheme p).sampleSeed >>= A := by
    have hsc : ∀ sk (m : Vector UInt8 MSG_LEN), simulateQ (permutationImpl σ)
        (withQueryCost permutationCallCost ((scheme p).sign sk m)) =
        pure (Gen.sign (counted (hashesOf σ)) sk m.toList).run :=
      fun sk m ↦ simulateQ_sign_cost σ sk m.toList
    simp only [plainSigningCostGame, simulateQ_bind, simulateQ_permutationImpl_liftM, e.keysNew_eq,
      pure_bind, simulateQ_eq_fst_phase, bind_map_left, hsc, bind_pure_comp]
    rfl
  have hk : ∀ seed, simulateQ (permutationImpl σ) (simulateQ Signing.overPi
      (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))) =
      pure (e.keysOld σ seed) := fun seed ↦ by
    have h := e.keysOld_eq σ seed
    rw [rpmScheme_generateKeys] at h
    exact h
  have hs : ∀ sk m, simulateQ (permutationImpl σ) (simulateQ Signing.overPi
      (Seeded.sign sk m : OracleComp TwoHash (Option Signature))) = pure (e.signOld σ sk m) :=
    fun sk m ↦ by
      have h := e.signOld_eq σ sk m
      rw [rpmScheme_sign] at h
      exact h
  have hO : simulateQ (permutationImpl σ) (forgeryGameWithWin
      ((Signing.adaptiveScheme T).overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (costAdversary p adversary)) = rpmScheme.sampleSeed >>= B := by
    have hv : ∀ sk m, simulateQ (permutationImpl σ) (simulateQ Signing.overPi
        (withQueryCost Signing.searchWeight
          (Seeded.sign sk m : OracleComp TwoHash (Option Signature)))) =
        pure (oldSearches (keccakOf σ) (shakeOf σ) sk m) :=
      fun sk m ↦ simulateQ_permutationImpl_twoHash σ _
    simp only [forgeryGameWithWin, SchemeWithTwoHashes.overPermutation, Signing.adaptiveScheme,
      simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM, hk, hv, map_pure, pure_bind,
      simulateQ_pure, Bool.true_and, bind_pure_comp]
    rfl
  rw [hN, hO]
  have hstep : ∀ s, Pr{let out ← A s}[out.1 = none ∨ signFixed + T < out.2] ≤
      Pr{let b ← B (e.seed s)}[b = true] := by
    intro s
    dsimp only [A, B]
    rw [prEvent_map, prEvent_map, costAdversary, phase_map, simulateQ_map, prEvent_map,
      e.publicKey_eq]
    exact prEvent_phase_translate_le σ e.request e.response _ _
      (e.signOld σ (e.keysOld σ (e.seed s)).2) (fun m ↦ hs _ m)
      (fun m ↦ by rw [e.signNew_eq, e.sign_eq]) _
      (fun (a : Vector UInt8 MSG_LEN) _ ↦
        (Gen.sign (counted (hashesOf σ)) (e.keysNew σ s).2 a.toList).run.1 = none ∨
          signFixed + T < (Gen.sign (counted (hashesOf σ)) (e.keysNew σ s).2 a.toList).run.2)
      (fun (a : Vector UInt8 MSG_LEN) _ ↦ Signing.slowFlag T
        (oldSearches (keccakOf σ) (shakeOf σ) (e.keysOld σ (e.seed s)).2 (e.request a)) = true)
      fun a _ h ↦ (Signing.slowFlag_eq_true _ _).mpr (slow_of_counted p σ T s a h)
  calc Pr{let out ← (scheme p).sampleSeed >>= A}[out.1 = none ∨ signFixed + T < out.2]
      ≤ Pr{let b ← (scheme p).sampleSeed >>= fun s ↦ B (e.seed s)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← rpmScheme.sampleSeed >>= B}[b = true] := by
        rw [← (e.seed_uniform.bind_left _).prEvent_eq, bind_map_left]

/-- A random-oracle bound `f q` of the game of `adaptiveScheme T` at the adversary's own count `q` is
`SignsWithinOnPaths` for the scheme of a profile, with `T` search queries over the fixed part of a signature
and `(q + honestCalls p)² / 2^509` more. -/
theorem signsWithin_of_rom (p : Profile) (T : ℕ) (f : ℕ → ℝ≥0∞) :
    letI := p.params
    (∀ (q : ℕ) (main : PublicKey × Seeded.SecretKey →
        OracleComp (World HashOutput ShakeOutput + (Message →ₒ Option Signature)) Message),
      (∀ pk, QueryCostAtMost (main pk) advHashCalls q) →
      (∀ pk, QueryCostAtMost (main pk) requestCalls p.limit) →
        Pr{let r ← romExperiment shakeXofReading.cut (Signing.adaptiveScheme T) main}[
          r.1 = true] ≤ f q) →
    SignsWithinOnPaths (scheme p) p.limit (signFixed + T)
      fun q ↦ f q + ((q + honestCalls p : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  let _ : Params := p.params
  intro hrom q adversary hq hn
  have hq' : ∀ keys, QueryCostAtMost (costAdversary p adversary keys) ownCalls q := fun _ ↦
    isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_ownCalls _ _) (hq _))
  have hn' : ∀ keys, QueryCostAtMost (costAdversary p adversary keys) signingRequests p.limit :=
    fun _ ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_signingRequests _ _) (hn _))
  have hQ := forgeryGameWithWin_cost ((Signing.adaptiveScheme T).overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)) (costAdversary p adversary)
    (K := keygenCost) (s := signCost) (V := signCost)
    (fun seed ↦ simulateQ_twoHashOverPermutation_cost _ _ _
      (isWeightBound_map _ (CostAtMost.keygenFromSeed seed)))
    (fun sk r ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (CostAtMost.sign sk r))
    (fun pk m ↦ simulateQ_twoHashOverPermutation_cost _ _ _ (isWeightBound_map _
      (Signing.queryCostAtMost_withQueryCost Signing.searchWeight Signing.weight
        (CostAtMost.sign pk.2 m))))
    hq' hn'
  obtain ⟨h1, -⟩ := forgeryGame_le_rom keccakReading shakeXofReading (Signing.adaptiveScheme T)
    (costAdversary p adversary) _ hQ
  have hrom' := hrom q (romAdvOf keccakReading shakeXofReading (costAdversary p adversary))
    (fun pk ↦ romAdvOf_advHashCalls _ _ _ q pk (hq' pk))
    (fun pk ↦ romAdvOf_requestCalls _ _ _ p.limit pk (hn' pk))
  have hle : keygenCost + (q + signCost * p.limit) + signCost ≤ q + honestCalls p := by
    have : (p.limit + 1) * signCost = signCost * p.limit + signCost := by ring
    unfold honestCalls
    omega
  refine (prEvent_runWithRandomPermutation_le _ _ _ _ (signingCostGame_le p T adversary)).trans ?_
  refine h1.trans (add_le_add hrom' ?_)
  gcongr

end leanSphincs.Spec

end
