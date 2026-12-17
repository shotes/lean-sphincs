module

public import Proof.Quantum.Truncation.Good
public import Proof.Quantum.Windows.Defs
public import Proof.Spec.Main

@[expose] public section

/-!
# The analysis signer and the byte-level signer

The randomizer cutoff of a profile (`scanCutoff`: `2^20` standard, `1` automated), the byte-level
window condition `Windows.WindowHit` as the proofs' `WindowsGood`, and agreement of the actual
signer of `Scheme/Spec.lean` (fixed hash functions, or a fixed permutation) with the encoded
analysis signer on good tables. The real signer and verifier are unchanged.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Truncation

open Model Spec Concrete Seeded Security Rpm Security.Natural

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- The analysis cutoff of the randomizer scan of a profile. -/
def scanCutoff : Profile → ℕ
  | .standard => 2 ^ 20
  | .automated => 1

theorem scanCutoff_le (p : Profile) : scanCutoff p ≤ digestAttemptLimit := by
  unfold digestAttemptLimit
  cases p
  · exact Nat.pow_le_pow_right (by decide) (by decide)
  · exact Nat.one_le_two_pow

/-- The automated profile keeps every instance, so its one-randomizer windows always land. -/
theorem windowsGood_automated :
    letI := Profile.automated.params
    ∀ (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (root : Digest),
      WindowsGood f parameter root (scanCutoff .automated) :=
  fun f parameter root => @windowsGood_one_of_full Profile.automated.params f (by decide) parameter root

/-! ### Windows over bytes -/

section Par

variable [Par] {H : Hashes Id} {f : QueryImpl HashSpec Id} {T : HashInput → ShakeOutput}

theorem randomness_ofNat_mod (start : Randomness) (k : ℕ) :
    BitVec.ofNat digestBits ((start.toNat + k) % 2 ^ (8 * N)) = start + BitVec.ofNat digestBits k := by
  have hN : 8 * N = digestBits := rfl
  rw [hN]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.mod_mod, Nat.add_mod_mod]

/-- The byte-level window condition is the proofs' window condition. -/
theorem windowsGood_of_windowHit (hH : HashesAgree H f T) (parameter : PublicParameter)
    (root : Digest) (L : ℕ)
    (hw : Windows.WindowHit H (bytesLE hashBytes parameter) (bytesLE hashBytes root) Par.b L) :
    WindowsGood f parameter root L := by
  let _ := idHash f
  let _ := idShake T
  have hA : Agree H T := ⟨hH.1, fun x l hl => hH.2 x l (sign_shakeBytes ▸ hl), fun _ => rfl⟩
  intro message start
  obtain ⟨k, hk, hland⟩ := hw (bytesLE 40 message) (sign_length_bytesLE 40 message) start.toNat
    start.isLt
  refine ⟨k, hk, ?_⟩
  have hbe : be N ((start.toNat + k) % 2 ^ (8 * N)) =
      bytesBE hashBytes (start + BitVec.ofNat digestBits k) := by
    rw [← randomness_ofNat_mod]
    exact sign_be_eq 20 _
  have hd := sign_digest_bridge hA parameter root message (start + BitVec.ofNat digestBits k)
  have hland' : (position (Gen.digest H (bytesBE hashBytes (start + BitVec.ofNat digestBits k))
      (bytesLE hashBytes parameter) (bytesLE hashBytes root) (bytesLE 40 message)).1 2).2 <
      2 ^ Par.b := by
    rw [← hbe]
    exact hland
  rw [hd] at hland'
  have hl := (sign_landed_iff _).mp hland'
  rwa [sign_messageDigest_eq, digestIndex_truncate] at hl

end Par

/-- The byte-level window condition of a profile is the proofs' window condition. -/
theorem windowsGood_of_windowHit_profile (p : Profile) :
    letI := p.params
    ∀ (H : Hashes Id) (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput),
      HashesAgree H f T → ∀ (parameter : PublicParameter) (root : Digest) (L : ℕ),
      Windows.WindowHit H (bytesLE hashBytes parameter) (bytesLE hashBytes root) p.b L →
      WindowsGood f parameter root L := by
  cases p
  · exact @windowsGood_of_windowHit (Profile.par .standard)
  · exact @windowsGood_of_windowHit (Profile.par .automated)

/-! ### The actual signer -/

/-- **Agreement with the actual signer** under fixed hash functions agreeing with the proofs'
functions `f` (Keccak-256) and `T` (SHAKE256): on a good table, the signer of `Scheme/Spec.lean`
under the key of a seed returns the encoding of what the analysis signer returns. -/
theorem sign_eq_analysisSign (p : Profile) :
    letI := p.params
    ∀ (H : Hashes Id) (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput),
      HashesAgree H f T → ∀ (seed : MasterSeed) (m : Message),
      letI : ShakeTable := ⟨T⟩
      GoodTable f (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).2 (scanCutoff p) →
      Gen.sign H (encSecretKey p.b (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).2)
          (encMessage m) =
        (evalWithAnswerFn f (analysisSign (scanCutoff p)
          (@Seeded.keygenFromSeed _ Id _ (idHash f) (idShake T) seed).2 m
            : OracleComp HashSpec (Option Signature))).map encSignature := by
  intro H f T hH seed m hgood
  let _ := p.params
  let _ : ShakeTable := ⟨T⟩
  rw [sign_bridge p H f T hH seed m, eval_analysisSign_eq_sign (scanCutoff_le p) hgood m]
  exact congrArg _ (@SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩) (idHash f) (idShake T)
    (tableEvalHom f T) _ m).symm

/-- **Agreement with the actual signer under a fixed permutation**: on a good table, the signer of
`Scheme/Spec.lean` over `σ` under the key of a seed returns the encoding of what the analysis
signer returns over the two functions of `σ`. -/
theorem sign_value_analysis (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf σ⟩
    GoodTable (keccakOf σ) (@Seeded.keygenFromSeed _ Id _ (idHash (keccakOf σ))
        (idShake (shakeOf σ)) (decSeed s)).2 (scanCutoff p) →
      Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList) =
        Option.map encSignature (evalWithAnswerFn (keccakOf σ) (analysisSign (scanCutoff p)
          (@Seeded.keygenFromSeed _ Id _ (idHash (keccakOf σ)) (idShake (shakeOf σ)) (decSeed s)).2
          (decMessage m) : OracleComp HashSpec (Option Signature))) := by
  intro hgood
  let _ := p.params
  let _ : ShakeTable := ⟨shakeOf σ⟩
  rw [sign_value p σ s m, eval_analysisSign_eq_sign (scanCutoff_le p) hgood (decMessage m)]
  exact congrArg _ (@SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨shakeOf σ⟩)
    (idHash (keccakOf σ)) (idShake (shakeOf σ)) (tableEvalHom (keccakOf σ) (shakeOf σ)) _
    (decMessage m)).symm

end leanSphincs.Quantum.Truncation
