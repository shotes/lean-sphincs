module

public import Proof.Transfer.BudgetsOnPaths
public import Model.Correctness
public import Proof.Correctness.Signer
public import Proof.Signing.Transfer
public import Proof.Spec.Eager
public import Proof.Spec.LiftRpm
public import Proof.Transfer.StatementGame

@[expose] public section

/-! The signer fails after an adversary's queries with small probability: with the two random
oracles (`prEvent_fail_rom`), over the random permutation (`prEvent_failGame_le`), and in the
correctness game of the proofs' scheme (`rpmScheme_correct`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Correctness

open Model Transfer Rpm Rpm.Cost Signing Spec

section Generic

variable {R₁ R₂ : Type} [SampleableType R₁] [SampleableType R₂] {α : Type}

omit [SampleableType R₁] [SampleableType R₂] in
theorem hashWeight_eq :
    (fun t : (World R₁ R₂).Domain ↦ if IsHash (hs := RoSpec R₁ R₂) t then 1 else (0 : ℕ)) =
      (fun | .inl _ => (0 : ℕ) | .inr _ => 1) := by
  funext t
  rcases t with n | s <;> simp [IsHash]

/-- The counted run of the transfer is the counted run of the potential argument. -/
theorem countedImpl_run_eq (X : OracleComp (World R₁ R₂) α) (c : (RoSpec R₁ R₂).QueryCache) :
    (simulateQ (countedImpl R₁ R₂) X).run.run c = crun X c := by
  unfold crun
  rw [QueryCap.simulate_withCost, hashWeight_eq]
  rfl

/-- A counted run without its count is the run. -/
theorem crun_fst (X : OracleComp (World R₁ R₂) α) (c : (RoSpec R₁ R₂).QueryCache) :
    (fun o : (α × ℕ) × (RoSpec R₁ R₂).QueryCache ↦ (o.1.1, o.2)) <$> crun X c =
      (simulateQ (RoSpec R₁ R₂).romImpl X).run c := by
  rw [← countedImpl_run_eq]
  have h : Prod.fst <$> (simulateQ (countedImpl R₁ R₂) X).run =
      simulateQ (RoSpec R₁ R₂).romImpl X := fst_map_run_withAddCost _ _ _
  rw [← h, StateT.run_map]
  rfl

theorem mem_support_run_of_crun (X : OracleComp (World R₁ R₂) α) (c : (RoSpec R₁ R₂).QueryCache)
    (o : (α × ℕ) × (RoSpec R₁ R₂).QueryCache) (ho : o ∈ support (crun X c)) :
    (o.1.1, o.2) ∈ support ((simulateQ (RoSpec R₁ R₂).romImpl X).run c) := by
  rw [← crun_fst, support_map]
  exact ⟨o, ho, rfl⟩

end Generic

variable [Params]

/-- Key generation from a seed and one signature of a message: whether the signer returns nothing. -/
noncomputable def signFails (f : MasterSeed × Message) : OracleComp TwoHash Bool := do
  let keys ← (Seeded.keygenFromSeed f.1 : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
  let r ← (Seeded.sign keys.2 f.2 : OracleComp TwoHash (Option Signature))
  pure r.isNone

/-- A two-hash scheme whose forgery is a seed and a message: its verifier runs key generation from
the seed and one signature of the message, and accepts when the signer returns nothing. -/
noncomputable def failScheme :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead Unit Unit Unit Unit Unit
      (MasterSeed × Message) where
  sample := pure ()
  keygen _ := pure ((), ())
  sign := fun _ _ ↦ pure ()
  verify _ f := signFails f
  win := fun _ _ ↦ true

/-- A won game of `failScheme` with the random oracles ends with a full cell in the cache. -/
theorem hasFullCell_of_romGame
    (main : Unit → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) (MasterSeed × Message))
    (z : Bool × Cache)
    (hz : z ∈ support ((simulateQ (RoSpec HashOutput ShakeOutput).romImpl
      (romGame shakeXofReading.cut failScheme main)).run ∅))
    (hwin : z.1 = true) : HasFullCell z.2 := by
  have hG : romGame shakeXofReading.cut failScheme main =
      ((simulateQ (QueryImpl.ofLift (World HashOutput ShakeOutput)
        (WriterT (QueryLog (Unit →ₒ Unit)) (OracleComp (World HashOutput ShakeOutput))) +
        signingOracle shakeXofReading.cut failScheme ()) (main ())).run >>= fun x ↦
        simulateQ (hashW shakeXofReading.cut)
          (Seeded.keygenFromSeed x.1.1 : OracleComp TwoHash (PublicKey × Seeded.SecretKey)) >>=
        fun keys ↦ simulateQ (hashW shakeXofReading.cut)
          (Seeded.sign keys.2 x.1.2 : OracleComp TwoHash (Option Signature)) >>=
        fun r ↦ pure r.isNone) := by
    simp [romGame, failScheme, signFails]
  rw [hG] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨x, -, keys, -, r, hr, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have hnone : r.1 = none := by
    rcases hr1 : r.1 with _ | s
    · rfl
    · rw [show (r.1.isNone, r.2).1 = r.1.isNone from rfl, hr1] at hwin
      cases hwin
  exact failsFull_sign keys.1.2 x.1.1.2 keys.2 r hr hnone

/-- With the two random oracles, after `q` hash queries in all, the signer fails on a seed and a
message of the adversary's choice with probability at most `q * δ`. -/
theorem prEvent_fail_rom (δ : ℝ≥0∞) (hland : landFail ^ 2 ^ 31 ≤ δ) (henc : encodeFail ^ 2 ^ 32 ≤ δ)
    (q : ℕ)
    (main : Unit → OracleComp (World HashOutput ShakeOutput + (Unit →ₒ Unit)) (MasterSeed × Message))
    (hq : ∀ r ∈ support (romExperiment shakeXofReading.cut failScheme main), r.2 ≤ q) :
    Pr{let r ← romExperiment shakeXofReading.cut failScheme main}[r.1 = true] ≤ q * δ := by
  have hexp : romExperiment shakeXofReading.cut failScheme main =
      Prod.fst <$> crun (romGame shakeXofReading.cut failScheme main) ∅ := by
    have h := countedImpl_run_eq (romGame shakeXofReading.cut failScheme main) (∅ : Cache)
    exact congrArg (fun x ↦ Prod.fst <$> x) h
  have hq' : ∀ o ∈ support (crun (romGame shakeXofReading.cut failScheme main)
      (∅ : Cache)), o.1.2 ≤ q := by
    intro o ho
    refine hq o.1 ?_
    rw [hexp, support_map]
    exact ⟨o, ho, rfl⟩
  have hbase : ∀ k : Cell, 0 < cellSize k → cellGain k none ^ cellSize k ≤ δ := by
    intro k hk
    rcases k with ⟨P, root, m, hi⟩ | ⟨P, lay, tree, leaf, msg⟩
    · rw [cellSize_digest P root m (digest_lt_of_lt_cellSize hk).1]
      exact hland
    · rw [cellSize_encoding P lay tree leaf (encoding_lt_of_lt_cellSize hk).1]
      exact henc
  have key := prEvent_full_le (R₂ := ShakeOutput) cellPoint cellSize cellGain δ
    (fun k k' j j' hj hj' h ↦ cellPoint_inj k k' j j' hj hj' h) cellGain_mean hbase
    (romGame shakeXofReading.cut failScheme main) q hq'
  rw [hexp, prEvent_map]
  refine le_trans (prEvent_mono_of_support _ _ _ fun o ho hwin ↦ ?_) key
  exact hasFullCell_of_romGame main (o.1.1, o.2) (mem_support_run_of_crun _ _ o ho) hwin

/-- Over the random permutation: the game of `failScheme` is won with probability at most
`Q * δ + Q² / 2^509`, for an adversary whose game makes at most `Q` calls of `π` and `π⁻¹`. -/
theorem prEvent_failGame_le (δ : ℝ≥0∞) (hland : landFail ^ 2 ^ 31 ≤ δ)
    (henc : encodeFail ^ 2 ^ 32 ≤ δ)
    (main : Unit → OracleComp (RandomPermutationOracles + (Unit →ₒ Unit)) (MasterSeed × Message))
    (Q : ℕ)
    (hQ : QueryCostAtMost (forgeryGameWithWin (failScheme.overPermutation keccakReading
      ShakeRead.bytes (fun _ ↦ shakeReading)) main) permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin (failScheme.overPermutation
      keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) main)}[b = true] ≤
      Q * δ + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  rpm_bound keccakReading shakeXofReading failScheme (fun q ↦ q * δ)
    (fun q main hq ↦ prEvent_fail_rom δ hland henc q main hq) main Q hQ

/-! ### The correctness game -/

/-- An adversary without a signing oracle as one that does not use it. -/
def embedImpl : QueryImpl RandomPermutationOracles
    (OracleComp (RandomPermutationOracles + (Unit →ₒ Unit))) :=
  fun t ↦ liftM ((RandomPermutationOracles + (Unit →ₒ Unit)).query (.inl t))

theorem phase_embed {α : Type} (sign : Unit → OracleComp RandomPermutationOracles Unit)
    (A : OracleComp RandomPermutationOracles α) :
    phase sign (simulateQ embedImpl A) = (fun a ↦ (a, [])) <$> A := by
  induction A using OracleComp.inductionOn with
  | pure a => simp [phase]
  | query_bind t k ih =>
    have hR : simulateQ embedImpl (liftM (RandomPermutationOracles.query t) >>= k) =
        liftM ((RandomPermutationOracles + (Unit →ₒ Unit)).query (.inl t)) >>= fun u ↦
          simulateQ embedImpl (k u) := by
      rw [simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [hR, phase_query_bind_inl]
    simp only [ih, map_bind]

/-- The game of `failScheme` against an adversary without a signing oracle. -/
theorem forgeryGame_failScheme (A : OracleComp RandomPermutationOracles (MasterSeed × Message)) :
    forgeryGameWithWin (failScheme.overPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (fun _ ↦ simulateQ embedImpl A) =
      A >>= fun f ↦ simulateQ overPi (signFails f) := by
  have h := phase_embed (fun _ : Unit ↦ (pure () : OracleComp RandomPermutationOracles Unit)) A
  simp only [phase] at h
  simp [forgeryGameWithWin, SchemeWithTwoHashes.overPermutation, failScheme, overPi, h]

/-- The game of `failScheme` makes the adversary's calls and those of key generation and one
signature. -/
theorem forgeryGame_failScheme_cost (A : OracleComp RandomPermutationOracles (MasterSeed × Message))
    (q : ℕ) (hA : QueryCostAtMost A permutationCallCost q) :
    QueryCostAtMost (forgeryGameWithWin (failScheme.overPermutation keccakReading ShakeRead.bytes
      (fun _ ↦ shakeReading)) (fun _ ↦ simulateQ embedImpl A)) permutationCallCost
      (q + (keygenCost + signCost)) := by
  rw [forgeryGame_failScheme]
  refine hA.bind fun f ↦ simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  exact QueryCostAtMost.bind (CostAtMost.keygenFromSeed f.1) fun keys ↦
    (QueryCostAtMost.bind (CostAtMost.sign keys.2 f.2) fun _ ↦ isWeightBound_pure _ _ 0).mono
      (by omega)

/-- The proofs' scheme is correct against an adversary that chooses the seed and the message: the
game rejects with probability at most `n * δ + n² / 2^509`, `n` the adversary's calls and those of key
generation and one signature. -/
theorem rpmScheme_correct (δ : ℝ≥0∞) (hland : landFail ^ 2 ^ 31 ≤ δ)
    (henc : encodeFail ^ 2 ^ 32 ≤ δ) :
    CorrectOnPaths rpmScheme fun q ↦ ((q + (keygenCost + signCost) : ℕ) : ℝ≥0∞) * δ +
      (((q + (keygenCost + signCost) : ℕ) : ℝ≥0∞) ^ 2) / 2 ^ 509 := by
  intro q _ A hA
  refine le_trans ?_ (prEvent_failGame_le δ hland henc (fun _ ↦ simulateQ embedImpl A) _
    (forgeryGame_failScheme_cost A q hA))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  rw [forgeryGame_failScheme]
  have hR : ∀ f : MasterSeed × Message, simulateQ (permutationImpl σ) (simulateQ overPi (signFails f)) =
      pure (@Seeded.sign _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ))
        (@Seeded.keygenFromSeed _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ)) f.1).2
        f.2).isNone := by
    intro f
    have h1 := simulateQ_rpm_keygen σ f.1
    have h2 := fun sk ↦ simulateQ_rpm_sign σ sk f.2
    rw [rpmScheme_generateKeys] at h1
    simp only [rpmScheme_sign] at h2
    simp only [signFails, simulateQ_bind, simulateQ_pure]
    erw [h1]
    rw [pure_bind]
    erw [h2]
    rw [pure_bind]
  simp only [plainCorrectnessGame, simulateQ_bind, simulateQ_rpm_keygen, simulateQ_rpm_sign, pure_bind,
    hR]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun f ↦ ?_
  rcases hs : @Seeded.sign _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ))
      (@Seeded.keygenFromSeed _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ)) f.1).2 f.2
    with _ | signature
  · simp
  · have hv := verify_of_sign_fixed (keccakOf σ) (shakeOf σ) f.1 f.2 signature hs
    simp [simulateQ_rpm_verify, hv]

end leanSphincs.Correctness
