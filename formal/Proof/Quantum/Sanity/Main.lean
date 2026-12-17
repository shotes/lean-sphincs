module

public import Proof.Quantum.Sanity.Game
public import Proof.Spec.Eager

/-! # The quantum game on a classical adversary

An adversary of the classical game (`Model/SufCma.lean`) is embedded as an adversary of the
quantum game (`Model/Quantum/SufCma.lean`) by `ofClassical`: each permutation call becomes one
round of the superposition port on a basis input, and each signing request a classical request.
The embedded adversary has the advantage of the classical one, with the quantum kinds of work
read as the classical kinds of the same names (`advantage_ofClassical`). So quantum strong
unforgeability bounds the advantage of every classical adversary
(`StronglyUnforgeable.classical_advantage_le`). -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp OracleSpec Model.Quantum ENNReal MeasureTheory

variable {width : ℕ} {α : Type} {σ : Equiv.Perm Model.KeccakState}

/-- A program that runs as a classical sampler at `σ` gives each event the sampler's probability. -/
theorem Agrees.evalDist₂_apply {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : ProbComp α} (h : Agrees σ x p) (E : Set α) :
    letI : MeasurableSpace α := ⊤
    (permutationRuntime width σ).evalDist₂ .instruments x (SubState.basis ()) E =
      Pr{let a ← p}[a ∈ E] := by
  let : MeasurableSpace α := ⊤
  change ((permutationRuntime width σ).run₂ .instruments x).outcomeMeasure _ E = _
  rw [h]
  erw [outcomeMeasure_run₂_toQuantumAt_coinImpl]
  have htrace : ((SubState.basis ()).prod (permutationRuntime width σ).init).matrix.trace.re = 1 := by
    rw [SubState.trace_re_prod]
    simp [permutationRuntime, Matrix.trace]
    rfl
  rw [smul_apply, htrace, ENNReal.ofReal_one, one_smul]
  exact (prEvent_eq_evalDist p (· ∈ E) measurable_from_top).symm

/-- A program that runs as the classical sampler `p σ` at every permutation `σ` gives each event,
over a uniform random permutation, the probability of the samplers over a uniform permutation. -/
theorem runWithRandomPermutation_eq_of_agrees
    {x : QuantumOracleComp (QuantumRandomPermutationOracles width) α}
    {p : Equiv.Perm Model.KeccakState → ProbComp α} (h : ∀ σ, Agrees σ x (p σ)) (E : Set α) :
    runWithRandomPermutation width x E =
      Pr{let a ← Model.uniformPermutation >>= p}[a ∈ E] := by
  let := SampleableType.ofFintype (Equiv.Perm Model.KeccakState)
  rw [runWithRandomPermutation, prEvent_bind_eq_sum_fintype, Model.uniformPermutation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, (h τ).evalDist₂_apply]

/-- The quantum kinds of work as the classical kinds of the same names. -/
def classicalKind : QueryKind ↪ Model.QueryKind where
  toFun
    | .sign => .sign
    | .signTarget => .signTarget
    | .direct => .direct
  inj' a b h := by cases a <;> cases b <;> first | rfl | cases h

@[simp] theorem classicalKind_sign : classicalKind .sign = .sign := rfl
@[simp] theorem classicalKind_signTarget : classicalKind .signTarget = .signTarget := rfl
@[simp] theorem classicalKind_direct : classicalKind .direct = .direct := rfl

section game

variable {numUsers : ℕ} {Seed PublicKey SecretKey Message Signature : Type}
  [DecidableEq Message] [DecidableEq Signature]
  (scheme : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)

/-- On a run whose adversary's phase counted every signing request as `sign` and none as
`signTarget`, the quantum and the classical reading agree on the win and on each quantum kind. -/
theorem quantumResult_eq_classicalResult
    (run : (Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
      ((Fin numUsers × Message × Signature) ×
        QueryLog (Model.SigningOracle numUsers Message Signature) × Model.QueryCounts) ×
      (Bool × ℕ))
    (hsign : run.2.1.2.2 .sign = run.2.1.2.1.length) (htarget : run.2.1.2.2 .signTarget = 0) :
    (quantumResult (adversaryView run.2.1) run.2.2.1).won = (classicalResult run).won ∧
      ∀ kind, (quantumResult (adversaryView run.2.1) run.2.2.1).counts kind =
        (classicalResult run).counts (classicalKind kind) := by
  obtain ⟨keys, ⟨forgery, log, counts⟩, verified, calls⟩ := run
  refine ⟨?_, fun kind ↦ ?_⟩
  · simp [quantumResult, classicalResult, adversaryView, toSigningLog, Prod.ext_iff]
  · cases kind <;>
      simp_all [quantumResult, classicalResult, adversaryView, toSigningLog,
        Model.QueryCounts.single, List.countP_map, Function.comp_def]
    -- `signTarget`: the same count, through the two shapes of a log entry
    rfl

omit [DecidableEq Message] [DecidableEq Signature] in
/-- Every run of the classical game counts every signing request as `sign` and none as
`signTarget` in the adversary's phase. -/
theorem counts_of_mem_support_classicalRun
    (adversary : Model.Adversary numUsers PublicKey Message Signature)
    {run} (hrun : run ∈ support (classicalRun scheme adversary)) :
    run.2.1.2.2 .sign = run.2.1.2.1.length ∧ run.2.1.2.2 .signTarget = 0 := by
  simp only [classicalRun, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrun
  obtain ⟨keys, -, z, hz, v, -, rfl⟩ := hrun
  exact ⟨Transfer.sign_eq_length_of_mem_support scheme _ _ [] 0 rfl z hz,
    signTarget_eq_zero_of_mem_support scheme _ _ [] 0 rfl z hz⟩

/-- **The quantum game on an embedded classical adversary.** For `width ≥ 1`, the classical
adversary `adversary`, run as the quantum adversary `ofClassical hw adversary`, has in the quantum
game the advantage it has in the classical game, with the counting mode read as the classical
kinds of the same names. -/
theorem advantage_ofClassical {width : ℕ} (hw : 0 < width) (maxSignings : ℕ)
    (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    advantage scheme width maxSignings countingMode q (ofClassical hw adversary) =
      Model.advantage scheme maxSignings (countingMode.map classicalKind) q adversary := by
  rw [advantage, runWithRandomPermutation_eq_of_agrees
      (fun σ ↦ agrees_forgeryGame scheme hw adversary),
    Model.advantage, (Model.runWithRandomPermutation_evalDistEq _).prEvent_eq,
    forgeryGame_eq_map_classicalRun]
  simp only [simulateQ_map, ← map_bind, prEvent_map]
  refine prEvent_congr_of_support _ _ _ fun run hrun ↦ ?_
  simp only [mem_support_bind_iff] at hrun
  obtain ⟨σ, -, hrun⟩ := hrun
  obtain ⟨hsign, htarget⟩ := counts_of_mem_support_classicalRun scheme adversary
    (support_simulateQ_subset _ _ hrun)
  obtain ⟨hwon, hcounts⟩ := quantumResult_eq_classicalResult run hsign htarget
  simp only [Set.mem_ofPred_eq, hwon, QueryCounts.work, Model.QueryCounts.work,
    Finset.sum_map, hcounts, classicalKind_signTarget]

/-- **Quantum strong unforgeability bounds every classical adversary.** For `width ≥ 1`, if the
scheme is strongly unforgeable in the quantum game, then for every number of users from `1` to
`maxUsers`, every classical adversary has advantage at most `bound` in the classical game with
work at most `q` in any counting mode that contains the classical kinds of `countingMode`. -/
theorem StronglyUnforgeable.classical_advantage_le {maxUsers width maxSignings : ℕ}
    {countingMode : Finset QueryKind} {q : ℕ} {bound : ℝ≥0∞} (hw : 0 < width)
    (h : StronglyUnforgeable scheme maxUsers width maxSignings countingMode q bound)
    (h₁ : 1 ≤ numUsers) (h₂ : numUsers ≤ maxUsers)
    {classicalMode : Finset Model.QueryKind} (hmode : countingMode.map classicalKind ⊆ classicalMode)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Model.advantage scheme maxSignings classicalMode q adversary ≤ bound := by
  refine le_trans ?_ ((advantage_ofClassical scheme hw maxSignings countingMode q adversary).symm ▸
    h numUsers h₁ h₂ (ofClassical hw adversary))
  refine prEvent_mono _ _ _ fun result ⟨hwon, hwork, htarget⟩ ↦ ⟨hwon, le_trans ?_ hwork, htarget⟩
  exact Finset.sum_le_sum_of_subset hmode

end game

end leanSphincs.QuantumSanity
