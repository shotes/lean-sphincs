module

public import Proof.Quantum.Codec.Signature
public import Proof.Quantum.Codec.Rom
public import Proof.Spec.Main

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! # The honest byte game as the proofs' typed algorithms

For any hashes `H` that agree with two fixed functions `f`, `T` of the proofs
(`Spec.HashesAgree`), the honest party of the byte game, `honest p s H` (key generation, signer and
verifier of `Proof/Spec/Twin.lean`), is the proofs' typed algorithms under `f` and `T` in the byte
encoding: the public key is the encoding of the typed one (`honest_pk`), every signing answer is
the encoding of the typed signer's (`honest_sign`), and the verifier accepts exactly the byte strings
of `SIG` bytes whose decoding the typed verifier accepts (`honest_verify`). The verifier statement
is exact on every byte string: malformed lengths reject, and a string of `SIG` bytes is the
encoding of exactly one typed signature. No signatures are identified.

Freshness of the byte game is the typed `¬ SigningTranscript.Contains` on the encoded log
(`fresh_logOf_iff`), so the byte win of an encoded forgery is the typed one (`wins_enc_iff`), and
the byte win of any forgery is the typed one of its decoding (`wins_iff`).

Instances: the QROM hashes `romHashes enc H X` with `romKeccak`, `romShake` (`hashesAgree_rom`),
and the byte scheme over a permutation, `rpmHonest`, with `keccakOf`, `shakeOf`. -/

namespace leanSphincs.Quantum.Codec

open leanSphincs.Spec QuantumGame OracleComp OracleSpec Rpm Model

section Fixed

variable (p : Profile)

/-- Typed key generation from the 32 seed bytes, with the two hashes fixed functions. -/
def keysOf (f : QueryImpl HashSpec Id) (T : HashInput → @ShakeOutput p.params) (s : Seed) :
    @PublicKey p.params × @Seeded.SecretKey p.params :=
  @Seeded.keygenFromSeed p.params Id _ (idHash f) (@idShake p.params T) (decSeed s)

/-- The typed signer with the two hashes fixed functions. -/
def signOf (f : QueryImpl HashSpec Id) (T : HashInput → @ShakeOutput p.params)
    (sk : @Seeded.SecretKey p.params) (m : Message) : Option (@Signature p.params) :=
  @Seeded.sign p.params Id _ (idHash f) (@idShake p.params T) sk m

/-- The typed verifier with Keccak-256 a fixed function. -/
def verifyOf (f : QueryImpl HashSpec Id) (pk : @PublicKey p.params) (m : Message)
    (σ : @Signature p.params) : Bool :=
  @Concrete.verify p.params Id _ (idHash f) pk m σ

/-- A typed signing transcript as the byte log of the game. -/
def logOf (L : QueryLog (@SigningSpec p.params)) : Log :=
  L.map fun e ↦ (reqOf e.1, Option.map (@encSignature p.params) e.2)

variable {p} {H : Hashes Id} {f : QueryImpl HashSpec Id} {T : HashInput → @ShakeOutput p.params}

theorem keygen_seed (hH : @HashesAgree p.params H f T) (s : Seed) :
    Gen.keygen H s.toList p.b =
      (@encPublicKey p.params (keysOf p f T s).1, @encSecretKey p.params p.b (keysOf p f T s).2) := by
  have h := keygen_bridge p H f T hH (decSeed s)
  rw [encSeed_decSeed] at h
  exact h

theorem honest_pk (hH : @HashesAgree p.params H f T) (s : Seed) :
    (honest p s H).pk = @encPublicKey p.params (keysOf p f T s).1 := by
  show (Gen.keygen H s.toList p.b).run.1 = _
  rw [keygen_seed hH s]
  rfl

theorem honest_sign (hH : @HashesAgree p.params H f T) (s : Seed) (m : Req) :
    (honest p s H).sign m =
      Option.map (@encSignature p.params) (signOf p f T (keysOf p f T s).2 (decMessage m)) := by
  have hs := sign_bridge p H f T hH (decSeed s) (decMessage m)
  rw [encMessage_decMessage] at hs
  show (Gen.sign H (Gen.keygen H s.toList p.b).run.2 m.toList).run = _
  rw [keygen_seed hH s]
  simp only [Id.run, keysOf, signOf]
  exact hs

/-- The byte verifier, exactly: a forgery is accepted iff it has `SIG` bytes and the typed
verifier accepts its decoding. -/
theorem honest_verify (hH : @HashesAgree p.params H f T) (s : Seed) (F : QuantumGame.F) :
    (honest p s H).verify F =
      (decide (F.2.length = SIG) &&
        verifyOf p f (keysOf p f T s).1 (decMessage F.1) (decSignature p F.2)) := by
  show (Gen.verify H (Gen.keygen H s.toList p.b).run.1 F.1.toList F.2).run = _
  rw [keygen_seed hH s]
  by_cases hl : F.2.length = SIG
  · have hv := verify_bridge p H f T hH (keysOf p f T s).1 (decMessage F.1) (decSignature p F.2)
    rw [encMessage_decMessage, encSignature_decSignature p _ hl] at hv
    rw [decide_eq_true hl, Bool.true_and]
    simp only [Id.run, verifyOf]
    exact hv
  · rw [decide_eq_false hl, Bool.false_and]
    exact Bool.eq_false_iff.mpr fun h ↦ hl (verify_lengths H _ _ _ h).2

theorem honest_verify_enc (hH : @HashesAgree p.params H f T) (s : Seed) (m : Message)
    (σ : @Signature p.params) :
    (honest p s H).verify (reqOf m, @encSignature p.params σ) =
      verifyOf p f (keysOf p f T s).1 m σ := by
  rw [honest_verify hH, decide_eq_true (encSignature_length p σ), Bool.true_and,
    decMessage_reqOf, decSignature_encSignature]

theorem decPublicKey_honest_pk (hH : @HashesAgree p.params H f T) (s : Seed) :
    @decPublicKey p.params (honest p s H).pk = (keysOf p f T s).1 := by
  rw [honest_pk hH, @decPublicKey_encPublicKey p.params]

/-- Decoding a signing answer gives the typed signer's answer. -/
theorem decode_honest_sign (hH : @HashesAgree p.params H f T) (s : Seed) (m : Message) :
    Option.map (decSignature p) ((honest p s H).sign (reqOf m)) =
      signOf p f T (keysOf p f T s).2 m := by
  rw [honest_sign hH, decMessage_reqOf]
  cases signOf p f T (keysOf p f T s).2 m <;> simp [decSignature_encSignature]

/-- Every signing answer has `SIG` bytes. -/
theorem honest_sign_length (hH : @HashesAgree p.params H f T) (s : Seed) (m : Req) {sig : Bytes}
    (h : (honest p s H).sign m = some sig) : sig.length = SIG := by
  rw [honest_sign hH] at h
  obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact encSignature_length p σ

/-- Freshness of an encoded forgery on an encoded transcript is the typed freshness. -/
theorem fresh_logOf_iff (m : Message) (σ : @Signature p.params)
    (L : QueryLog (@SigningSpec p.params)) :
    fresh ((reqOf m, @encSignature p.params σ), logOf p L) ↔
      ¬ @SigningTranscript.Contains p.params L (@SignedMessage.mk p.params m σ) := by
  refine not_congr ⟨fun h ↦ ?_, fun ⟨e, he, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    obtain ⟨σ, hσ, hσ'⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨e, he, reqOf_injective h1, hσ.trans (congrArg some (encSignature_injective p hσ'))⟩
  · refine List.mem_map.mpr ⟨e, he, ?_⟩
    show (reqOf e.1, Option.map (@encSignature p.params) e.2) = _
    rw [h1, h2]
    rfl

/-- The byte win of an encoded forgery on an encoded transcript is the typed win. -/
theorem wins_enc_iff (hH : @HashesAgree p.params H f T) (s : Seed) (m : Message)
    (σ : @Signature p.params) (L : QueryLog (@SigningSpec p.params)) :
    wins (honest p s H) ((reqOf m, @encSignature p.params σ), logOf p L) ↔
      verifyOf p f (keysOf p f T s).1 m σ = true ∧
        ¬ @SigningTranscript.Contains p.params L (@SignedMessage.mk p.params m σ) := by
  rw [wins, honest_verify_enc hH, fresh_logOf_iff]

/-- The byte win of any forgery on an encoded transcript: it has `SIG` bytes and its decoding
wins the typed game. -/
theorem wins_iff (hH : @HashesAgree p.params H f T) (s : Seed) (r : Req) (sig : Bytes)
    (L : QueryLog (@SigningSpec p.params)) :
    wins (honest p s H) ((r, sig), logOf p L) ↔
      sig.length = SIG ∧ verifyOf p f (keysOf p f T s).1 (decMessage r) (decSignature p sig) = true ∧
        ¬ @SigningTranscript.Contains p.params L
          (@SignedMessage.mk p.params (decMessage r) (decSignature p sig)) := by
  by_cases hl : sig.length = SIG
  · have hr : ((r, sig) : QuantumGame.F) =
        (reqOf (decMessage r), @encSignature p.params (decSignature p sig)) := by
      rw [reqOf_decMessage, encSignature_decSignature p _ hl]
    rw [hr]
    exact (wins_enc_iff hH s (decMessage r) (decSignature p sig) L).trans
      ⟨fun h ↦ ⟨hl, h⟩, fun h ↦ h.2⟩
  · refine iff_of_false (fun h ↦ ?_) (fun h ↦ hl h.1)
    have h1 := h.1
    rw [honest_verify hH, decide_eq_false hl, Bool.false_and] at h1
    exact Bool.false_ne_true h1

/-- A forgery of the wrong length loses, whatever the log. -/
theorem not_wins_of_length (hH : @HashesAgree p.params H f T) (s : Seed) (o : Output)
    (hl : o.1.2.length ≠ SIG) : ¬ wins (honest p s H) o := fun h ↦ by
  have h1 := h.1
  rw [honest_verify hH, decide_eq_false hl, Bool.false_and] at h1
  exact Bool.false_ne_true h1

end Fixed

/-! ### The QROM -/

section Rom

variable (p : Profile) {D : Type} (enc : Bytes → D) (H : D → _root_.Quantum.Qrom.DigestResponse)
  (X : D → _root_.Quantum.Qrom.ExpansionResponse)

/-- Typed key generation under the two QROM functions. -/
abbrev romKeys (s : Seed) : @PublicKey p.params × @Seeded.SecretKey p.params :=
  keysOf p (romKeccak enc H) (romShake enc X p) s

theorem rom_pk (s : Seed) :
    (honest p s (romHashes enc H X)).pk = @encPublicKey p.params (romKeys p enc H X s).1 :=
  honest_pk (hashesAgree_rom enc H X p) s

theorem rom_sign (s : Seed) (m : Req) :
    (honest p s (romHashes enc H X)).sign m =
      Option.map (@encSignature p.params)
        (signOf p (romKeccak enc H) (romShake enc X p) (romKeys p enc H X s).2 (decMessage m)) :=
  honest_sign (hashesAgree_rom enc H X p) s m

theorem rom_verify (s : Seed) (F : QuantumGame.F) :
    (honest p s (romHashes enc H X)).verify F =
      (decide (F.2.length = SIG) &&
        verifyOf p (romKeccak enc H) (romKeys p enc H X s).1 (decMessage F.1) (decSignature p F.2)) :=
  honest_verify (hashesAgree_rom enc H X p) s F

theorem rom_wins_enc_iff (s : Seed) (m : Message) (σ : @Signature p.params)
    (L : QueryLog (@SigningSpec p.params)) :
    wins (honest p s (romHashes enc H X)) ((reqOf m, @encSignature p.params σ), logOf p L) ↔
      verifyOf p (romKeccak enc H) (romKeys p enc H X s).1 m σ = true ∧
        ¬ @SigningTranscript.Contains p.params L (@SignedMessage.mk p.params m σ) :=
  wins_enc_iff (hashesAgree_rom enc H X p) s m σ L

end Rom

/-! ### The byte scheme over a permutation -/

section Rpm

variable (p : Profile) (σ : Equiv.Perm KeccakState)

/-- Typed key generation over a fixed permutation. -/
noncomputable abbrev rpmKeys (s : Seed) : @PublicKey p.params × @Seeded.SecretKey p.params :=
  keysOf p (@keccakOf p.params σ) (@shakeOf p.params σ) s

theorem rpm_pk (s : Seed) : (rpmHonest p s σ).pk = @encPublicKey p.params (rpmKeys p σ s).1 :=
  honest_pk (hashesAgree_of p σ) s

theorem rpm_sign (s : Seed) (m : Req) :
    (rpmHonest p s σ).sign m =
      Option.map (@encSignature p.params)
        (signOf p (@keccakOf p.params σ) (@shakeOf p.params σ) (rpmKeys p σ s).2 (decMessage m)) :=
  honest_sign (hashesAgree_of p σ) s m

theorem rpm_verify (s : Seed) (F : QuantumGame.F) :
    (rpmHonest p s σ).verify F =
      (decide (F.2.length = SIG) &&
        verifyOf p (@keccakOf p.params σ) (rpmKeys p σ s).1 (decMessage F.1) (decSignature p F.2)) :=
  honest_verify (hashesAgree_of p σ) s F

end Rpm

end leanSphincs.Quantum.Codec

end
