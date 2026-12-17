module

public import Proof.Quantum.Sanity.Simulation
public import Proof.Transfer.Users
public import Proof.MultiUser.Plain
public import Proof.Spec.Transport

/-! # The two forgery games on an embedded classical adversary

The classical game (`Model/SufCma.lean`) is a result read from a run of key generation, the
adversary's phase and the verification (`classicalRun`, `forgeryGame_eq_map_classicalRun`). At a
fixed permutation, the quantum game (`Model/Quantum/SufCma.lean`) on `ofClassical hw adversary`
runs as the same run, read the way the quantum game reads its result (`agrees_forgeryGame`). -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp OracleSpec Model.Quantum

variable {numUsers width : ℕ} {Seed PublicKey SecretKey Message Signature : Type}
  (scheme : Model.SignatureScheme Seed PublicKey SecretKey Message Signature)

/-- The run of the classical game before its result: the keys with the calls of key generation,
the adversary's phase from the empty transcript and zero counts, and the verification with its
calls. -/
noncomputable def classicalRun (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    OracleComp Model.RandomPermutationOracles
      ((Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
        ((Fin numUsers × Message × Signature) ×
          QueryLog (Model.SigningOracle numUsers Message Signature) × Model.QueryCounts) ×
        (Bool × ℕ)) := do
  let keys ← Fin.mOfFn numUsers fun _ ↦ do
    let seed ← liftM scheme.sampleSeed
    Model.withQueryCost Model.permutationCallCost (scheme.generateKeys seed)
  let z ← (simulateQ (Model.countedOracles scheme fun user ↦ (keys user).1.2)
    (adversary fun user ↦ (keys user).1.1)).run ([], 0)
  let v ← Model.withQueryCost Model.permutationCallCost
    (scheme.verify (keys z.1.1).1.1 z.1.2.1 z.1.2.2)
  return (keys, z, v)

variable [DecidableEq Message] [DecidableEq Signature]

/-- The result of the classical game, read from its run. -/
def classicalResult
    (run : (Fin numUsers → (PublicKey × SecretKey) × ℕ) ×
      ((Fin numUsers × Message × Signature) ×
        QueryLog (Model.SigningOracle numUsers Message Signature) × Model.QueryCounts) ×
      (Bool × ℕ)) : Model.GameResult :=
  { won := run.2.2.1 &&
      decide (¬∃ entry ∈ run.2.1.2.1, entry.1 = (run.2.1.1.1, run.2.1.1.2.1) ∧
        entry.2 = some run.2.1.1.2.2)
    counts := run.2.1.2.2 + Model.QueryCounts.single .keygen (∑ user, (run.1 user).2) +
      Model.QueryCounts.single .signTarget
        (run.2.1.2.1.countP fun entry ↦ entry.1.1 = run.2.1.1.1) +
      Model.QueryCounts.single .verifier run.2.2.2 }

/-- The classical game is its result read from its run. -/
theorem forgeryGame_eq_map_classicalRun
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Model.forgeryGame scheme adversary = classicalResult <$> classicalRun scheme adversary := by
  simp only [Model.forgeryGame, classicalRun, map_bind, map_pure]
  rfl

/-- The adversary's phase as the quantum game sees it: the forgery, the signing log and the
rounds, here the count `direct`. -/
def adversaryView
    (z : (Fin numUsers × Message × Signature) ×
      QueryLog (Model.SigningOracle numUsers Message Signature) × Model.QueryCounts) :
    (Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ :=
  (z.1, toSigningLog z.2.1, z.2.2 .direct)

/-- The result of the quantum game, from the adversary's phase and the verification. -/
def quantumResult
    (w : (Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ)
    (verified : Bool) : GameResult :=
  { won := verified && decide (((w.1.1, w.1.2.1), some w.1.2.2) ∉ w.2.1)
    counts := fun kind ↦ match kind with
      | .direct => w.2.2
      | .sign => w.2.1.length
      | .signTarget => w.2.1.countP fun entry ↦ entry.1.1 = w.1.1 }

variable {σ : Equiv.Perm Model.KeccakState}

omit [DecidableEq Message] [DecidableEq Signature] in
theorem agrees_runProb {B : QReg} {α : Type} (p : ProbComp α) :
    Agrees (width := width) (B := B) σ (runProb p) p :=
  rfl

/-- **The quantum game on an embedded classical adversary, at a fixed permutation**: it runs as
key generation, the classical adversary's phase and the verification, with `π` and `π⁻¹`
answered by `σ`, its result read from them. -/
theorem agrees_forgeryGame_aux (hw : 0 < width)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Agrees σ (forgeryGame scheme width (ofClassical hw adversary))
      (Fin.mOfFn numUsers (fun _ ↦ scheme.sampleSeed >>= fun seed ↦
          simulateQ (Model.permutationImpl σ) (scheme.generateKeys seed)) >>= fun keys ↦
        simulateQ (Model.permutationImpl σ) (adversaryView <$>
          (simulateQ (Model.countedOracles scheme fun user ↦ (keys user).2)
            (adversary fun user ↦ (keys user).1)).run ([], 0)) >>= fun w ↦
        simulateQ (Model.permutationImpl σ) (scheme.verify (keys w.1.1).1 w.1.2.1 w.1.2.2) >>=
          fun verified ↦ pure (quantumResult w verified)) := by
  unfold forgeryGame
  refine (Agrees.pi fun _ ↦ (agrees_runProb _).bind fun seed ↦ agrees_runClassical _).bind
    fun keys ↦ ?_
  have hgo := agrees_go (σ := σ) hw scheme (fun user ↦ (keys user).2)
    (adversary fun user ↦ (keys user).1) [] 0
  simp only [List.nil_append, zero_add] at hgo
  refine (hgo.congr_right rfl).bind fun w ↦ ?_
  obtain ⟨⟨user, message, signature⟩, log, rounds⟩ := w
  exact (agrees_runClassical _).bind fun verified ↦ Agrees.pure _

/-- The classical run at a fixed permutation, read the way the quantum game reads its result. -/
theorem map_simulateQ_classicalRun (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    (fun run ↦ quantumResult (adversaryView run.2.1) run.2.2.1) <$>
        simulateQ (Model.permutationImpl σ) (classicalRun scheme adversary) =
      (Fin.mOfFn numUsers (fun _ ↦ scheme.sampleSeed >>= fun seed ↦
          simulateQ (Model.permutationImpl σ) (scheme.generateKeys seed)) >>= fun keys ↦
        simulateQ (Model.permutationImpl σ) (adversaryView <$>
          (simulateQ (Model.countedOracles scheme fun user ↦ (keys user).2)
            (adversary fun user ↦ (keys user).1)).run ([], 0)) >>= fun w ↦
        simulateQ (Model.permutationImpl σ) (scheme.verify (keys w.1.1).1 w.1.2.1 w.1.2.2) >>=
          fun verified ↦ pure (quantumResult w verified)) := by
  have hproj : (fun keys : Fin numUsers → (PublicKey × SecretKey) × ℕ ↦ fun user ↦ (keys user).1) <$>
      simulateQ (Model.permutationImpl σ) (Fin.mOfFn numUsers fun _ ↦ do
        let seed ← liftM scheme.sampleSeed
        Model.withQueryCost Model.permutationCallCost (scheme.generateKeys seed)) =
      Fin.mOfFn numUsers (fun _ ↦ scheme.sampleSeed >>= fun seed ↦
        simulateQ (Model.permutationImpl σ) (scheme.generateKeys seed)) := by
    rw [← simulateQ_map, ← MultiUser.mOfFn_map, Transfer.simulateQ_mOfFn]
    congr 1
    funext i
    rw [map_bind, simulateQ_bind, Model.simulateQ_permutationImpl_liftM]
    simp only [Signing.fst_map_withQueryCost]
  rw [← hproj, bind_map_left]
  simp only [classicalRun, simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  refine bind_congr fun keys ↦ ?_
  rw [simulateQ_map, bind_map_left]
  refine bind_congr fun z ↦ ?_
  conv_rhs => rw [← Signing.fst_map_withQueryCost Model.permutationCallCost
      (scheme.verify (keys (adversaryView z).1.1).1.1 (adversaryView z).1.2.1
        (adversaryView z).1.2.2), simulateQ_map, bind_map_left]
  rfl

/-- **The quantum game on an embedded classical adversary, at a fixed permutation**, runs as the
classical run read the way the quantum game reads its result. -/
theorem agrees_forgeryGame (hw : 0 < width)
    (adversary : Model.Adversary numUsers PublicKey Message Signature) :
    Agrees σ (forgeryGame scheme width (ofClassical hw adversary))
      ((fun run ↦ quantumResult (adversaryView run.2.1) run.2.2.1) <$>
        simulateQ (Model.permutationImpl σ) (classicalRun scheme adversary)) :=
  (agrees_forgeryGame_aux scheme hw adversary).congr_right (map_simulateQ_classicalRun scheme adversary).symm

end leanSphincs.QuantumSanity
