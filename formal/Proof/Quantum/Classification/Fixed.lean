module

public import Proof.Quantum.Classification.Event
public import Proof.Rpm.Correctness
public import Proof.Spec.Main

@[expose] public section

/-! # The classification for the real algorithms

`win_implies_event_fixed`: the classification of `Event` for key generation, the signer and the
verifier with the two hashes fixed functions (Keccak-256 `f`, SHAKE256 read from a table `T`), the
algorithms that `rpmScheme` runs once its oracles are fixed.

`win_implies_event_bytes`: the same for the byte-level scheme of `Scheme/Spec.lean` over a fixed
permutation `σ` (`Spec.hashesOf σ`). The forgery is accepted by the byte verifier under the byte key
of a seed, the transcript's byte responses are the byte signer's, and freshness is the game's: the
forgery bytes are not an exact replay of a request and its response. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.QuantumClassification

open Concrete Rpm

section Fixed

variable [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)

/-- Key generation with the two hashes fixed functions. -/
def fixedKeys (seed : MasterSeed) : PublicKey × Seeded.SecretKey :=
  @Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed

/-- The signer with the two hashes fixed functions. -/
def fixedSign (sk : Seeded.SecretKey) (message : Message) : Option Signature :=
  @Seeded.sign _ Id _ (idHash f) (idShake T) sk message

/-- The verifier with Keccak-256 a fixed function. -/
def fixedVerify (pk : PublicKey) (message : Message) (signature : Signature) : Bool :=
  @Concrete.verify _ Id _ (idHash f) pk message signature

/-- **Acceptance without replay gives the event, for the real algorithms at fixed functions.** -/
theorem win_implies_event_fixed (hb : 0 < keptHeight topLayer) (seed : MasterSeed)
    (transcript : Transcript)
    (hreal : ∀ entry ∈ transcript, entry.2 = fixedSign f T (fixedKeys f T seed).2 entry.1)
    (message : Message) (signature : Signature)
    (hverified : fixedVerify f (fixedKeys f T seed).1 message signature = true)
    (hfresh : ¬Replay transcript message signature) :
    letI : ShakeTable := ⟨T⟩
    Event f (fixedKeys f T seed).1 seed transcript message signature := by
  let _ : ShakeTable := ⟨T⟩
  have hk : evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) seed) = fixedKeys f T seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) seed
  have hs : ∀ sk message, evalWithAnswerFn f (@Seeded.sign _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) sk message) = fixedSign f T sk message :=
    fun sk message ↦ @Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) sk message
  have hv : ∀ pk, evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = fixedVerify f pk message signature :=
    fun pk ↦ @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) pk message signature
  exact win_implies_event f hb seed _ _ hk transcript
    (fun entry hentry ↦ (hreal entry hentry).trans (hs _ _).symm) message signature
    ((hv _).trans hverified) hfresh

end Fixed

section Bytes

open leanSphincs.Spec leanSphincs.Model

/-- The top layer of either profile keeps a subtree of positive height. -/
theorem keptHeight_top_pos (p : Profile) : 0 < @keptHeight p.params (@topLayer p.params) := by
  cases p <;> decide

/-- **Acceptance without replay gives the event, for the byte-level scheme over a permutation.**
The typed transcript is the typed signer's response to each decoded request; its byte encoding is the
byte response. -/
theorem win_implies_event_bytes (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (transcript : List (Vector UInt8 MSG_LEN × Option Bytes))
    (hreal : ∀ entry ∈ transcript, entry.2 =
      Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 entry.1.toList))
    (m : Vector UInt8 MSG_LEN) (sig : Bytes)
    (hverified : Id.run (Gen.verify (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1
      m.toList sig) = true)
    (hfresh : ¬∃ entry ∈ transcript, entry.1 = m ∧ entry.2 = some sig) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf σ⟩
    Event (keccakOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).1 (decSeed s)
      (transcript.map fun entry ↦ (decMessage entry.1,
        fixedSign (keccakOf σ) (shakeOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2
          (decMessage entry.1)))
      (decMessage m) (decSignature p sig) := by
  let _ := p.params
  obtain ⟨-, hsig⟩ := verify_lengths _ _ _ _ hverified
  have hv : Id.run (Gen.verify (hashesOf σ) (encPublicKey (fixedKeys (keccakOf σ) (shakeOf σ)
      (decSeed s)).1) (encMessage (decMessage m)) (encSignature (decSignature p sig))) = true := by
    have hkeys : (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1 =
        encPublicKey (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).1 := keys_fst p σ s
    rw [encMessage_decMessage, encSignature_decSignature p _ hsig, ← hkeys]
    exact hverified
  rw [verify_bridge p (hashesOf σ) (keccakOf σ) (shakeOf σ) (hashesAgree_of p σ)] at hv
  refine win_implies_event_fixed (keccakOf σ) (shakeOf σ) (keptHeight_top_pos p) (decSeed s) _
    (fun entry hentry ↦ ?_) (decMessage m) (decSignature p sig) hv ?_
  · obtain ⟨entry, -, rfl⟩ := List.mem_map.mp hentry
    rfl
  · rintro ⟨typed, htyped, h1, h2⟩
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp htyped
    refine hfresh ⟨entry, hentry, ?_, ?_⟩
    · have := congrArg encMessage h1
      rw [encMessage_decMessage, encMessage_decMessage] at this
      exact Vector.toList_inj.mp this
    · rw [hreal entry hentry, sign_value p σ s entry.1]
      change Option.map encSignature (fixedSign (keccakOf σ) (shakeOf σ)
        (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2 (decMessage entry.1)) = some sig
      rw [show fixedSign (keccakOf σ) (shakeOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2
        (decMessage entry.1) = some (decSignature p sig) from h2, Option.map_some,
        encSignature_decSignature p _ hsig]

end Bytes

end leanSphincs.Security.QuantumClassification
