module

public import Proof.Quantum.StaticWave.SuccessGraph
public import Proof.Quantum.StaticWave.Classified
public import Proof.Quantum.StaticWave.WotsTables
public import Proof.Quantum.Truncation.Agreement
public import Proof.Quantum.Truncation.Bytes

@[expose] public section

/-!
# A successful capped signature is the private signature

The analysis signer `Truncation.signWith wcut L` stops its searches early. When it signs, the real
signer returns the same signature, for every key and every table (`eval_signWith_sign`): the scan
of the real signer meets the same first landing randomizer (`eval_signDigestLoop_mono`) and every
WOTS+C key the same first counter (`firstEncoding_mono`). No good table, window condition or graph
invariant is assumed; other windows and keys may fail.

Hence a signature of the capped private signer `capped p G P T R` is the signature of the private
signer `detached p G P T R` (`capped_sign_detached`), for any public hash `G` with `32`-byte
outputs.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Concrete Seeded Security leanSphincs.Quantum leanSphincs.Quantum.Truncation

section truncation

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id)

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- A family succeeding everywhere succeeds with any family agreeing with it where it succeeds. -/
theorem allSome_of_isSome {n : ℕ} {α : Fin n → Type} {g g' : (i : Fin n) → Option (α i)}
    (hg : ∀ i, (g i).isSome → g' i = g i) {y : (i : Fin n) → α i}
    (h : Completeness.allSome g = some y) : Completeness.allSome g' = some y := by
  have hall : ∀ i, (g i).isSome := by
    unfold Completeness.allSome at h
    split at h
    · assumption
    · cases h
  rw [show g' = g from funext fun i ↦ hg i (hall i)]
  exact h

/-- A layer signed after `wcut` counters has a counter among its first `wcut`. -/
theorem firstEncoding_isSome_of_signLayerWith (wcut : ℕ) (secretKey : SecretKey) (index : Index)
    (lay : Layer)
    (h : (evalWithAnswerFn f (signLayerWith wcut secretKey index lay
      : OracleComp HashSpec (Option (LayerSignature lay)))).isSome) :
    (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        wcut 0).isSome := by
  have hm : evalWithAnswerFn f (layerMessage secretKey index lay : OracleComp HashSpec HashInput) =
      SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay := rfl
  cases hfe : Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) (SignatureWitness.canonicalMessage f secretKey.parameter
        secretKey.seed index lay) wcut 0 with
  | some _ => rfl
  | none =>
    simp [signLayerWith, evalWithAnswerFn_bind, hm, Prefix.otsSignFrom_eq_firstEncoding, hfe]
      at h

/-- A layer signed after `wcut` counters is the real layer signature. -/
theorem eval_signLayerWith_full (wcut : ℕ) (hw : wcut ≤ encodingAttemptLimit)
    (secretKey : SecretKey) (index : Index) (lay : Layer)
    (h : (evalWithAnswerFn f (signLayerWith wcut secretKey index lay
      : OracleComp HashSpec (Option (LayerSignature lay)))).isSome) :
    evalWithAnswerFn f (signLayerWith encodingAttemptLimit secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) =
      evalWithAnswerFn f (signLayerWith wcut secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) :=
  (eval_signLayerWith_eq f wcut hw secretKey index lay
    (firstEncoding_isSome_of_signLayerWith f wcut secretKey index lay h)).symm

/-- **A successful truncated signature is the real signature**, for every key and message. -/
theorem eval_signWith_sign {wcut L : ℕ} (hw : wcut ≤ encodingAttemptLimit)
    (hL : L ≤ digestAttemptLimit) (secretKey : SecretKey) (message : Message) {σ : Signature}
    (h : evalWithAnswerFn f (signWith wcut L secretKey message
      : OracleComp HashSpec (Option Signature)) = some σ) :
    evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) =
      some σ := by
  rw [sign_eq_signWith]
  rcases hloop : evalWithAnswerFn f (signDigestLoop secretKey message L
      (evalWithAnswerFn f (deriveRandomizer secretKey.prf secretKey.parameter message
        : OracleComp HashSpec Randomness)) : OracleComp HashSpec (Option (Randomness × Index)))
      with _ | ⟨r, i⟩
  · simp [signWith, evalWithAnswerFn_bind, hloop] at h
  · have hloop' := eval_signDigestLoop_mono f secretKey message hL _ hloop
    simp only [signWith, evalWithAnswerFn_bind, hloop, sequenceLayers,
      Completeness.eval_sequenceDep] at h
    simp only [signWith, evalWithAnswerFn_bind, hloop', sequenceLayers,
      Completeness.eval_sequenceDep]
    split at h
    · rename_i ls hls
      rw [allSome_of_isSome (fun lay ↦ eval_signLayerWith_full f wcut hw secretKey _ lay) hls]
      exact h
    · simp at h

end truncation

/-! ### The private signers -/

open Spec Private Stopped Wots

variable (p : Profile) {G : Hash} (len : ∀ x, (G x).length = 32) (P : Word) (T : Table)
  (R : Bases)
include len

/-- The private signer is the encoded real signer of the typed key under the private table. -/
theorem detached_sign_full (m : Req) :
    (detached p G P T R).sign m =
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      (evalWithAnswerFn (keccakTable (withBases G R)) (Seeded.sign (typedKey p G P T R)
        (decMessage m) : OracleComp HashSpec (Option Signature))).map encSignature := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  have hH := @hashesAgree p.params _ (length_withBases len R) P T
  have hs := sign_bridge p (hashes (withBases G R) P zeros T) _ _ hH privSeed (decMessage m)
  rw [encMessage_decMessage] at hs
  rw [detached_sign_run p len P T R m, key_eq p len P T R, run_eq]
  refine hs.trans ?_
  exact congrArg _ (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@leanSphincs.shakeTableCall _ ⟨shakeTable P T⟩)
    (Rpm.idHash (keccakTable (withBases G R))) (Rpm.idShake (shakeTable P T))
    (Rpm.tableEvalHom (keccakTable (withBases G R)) (shakeTable P T)) _ (decMessage m)).symm

/-- **A capped signature is the private signature**: whenever the capped private signer answers
`m` with a signature, the private signer answers `m` with the same signature. -/
theorem capped_sign_detached (m : Req) {s : Bytes} (h : (capped p G P T R).sign m = some s) :
    (detached p G P T R).sign m = some s := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  change (evalWithAnswerFn (keccakTable (withBases G R)) (Truncation.analysisSign
    (Truncation.scanCutoff p) (typedKey p G P T R) (decMessage m)
      : OracleComp HashSpec (Option Signature))).map encSignature = some s at h
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [detached_sign_full p len P T R m,
    eval_signWith_sign _ Selection.selectionCutoff_le (scanCutoff_le p) _ _ hσ]
  rfl

end leanSphincs.QuantumGame.StaticWave.GraphSigner
