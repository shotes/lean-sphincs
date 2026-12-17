module

public import Proof.Reduction.Natural
public import Proof.Quantum.Selection.Good

@[expose] public section

/-!
# The analysis signer: the honest signer with shorter searches

An analysis-only copy of `Seeded.sign` whose two searches stop early: the WOTS+C counter search of
every key after `wcut` counters and the randomizer scan after `L` randomizers. The searches are
really truncated (`otsSignFrom … wcut 0`, `signDigestLoop … L`), not full searches whose late
results are rejected. With the real attempt limits it is the real signer (`sign_eq_signWith`), and it
is natural in the hash oracles like the real signer. The analysis cutoffs are `Selection.selectionCutoff = 2^19`
and, for the randomizer, `L = 2^20` (standard) or `L = 1` (automated). Signing and verification
are unchanged.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Truncation

variable [Params]

open Concrete Seeded

-- the attempt limits are `2 ^ 32`; unfolding them unfolds the loops that many times
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

section Defs

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- `Seeded.signLayer` with the counter search stopped after `wcut` counters. -/
def signLayerWith (wcut : ℕ) (secretKey : SecretKey) (index : Index) (lay : Layer) :
    m (Option (LayerSignature lay)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let message ← layerMessage secretKey index lay
  let some (counter, values) ← otsSignFrom secretKey.parameter lay tree leaf secretKey.seed message wcut 0
    | return none
  let path ← layerPath secretKey lay tree leaf
  return some ⟨counter, values, path⟩

/-- `Seeded.sign` with the randomizer scan stopped after `L` randomizers and every counter search
after `wcut` counters. -/
def signWith (wcut L : ℕ) (secretKey : SecretKey) (message : Message) : m (Option Signature) := do
  let base ← deriveRandomizer secretKey.prf secretKey.parameter message
  let some (randomness, _) ← signDigestLoop secretKey message L base
    | return none
  let digest ← messageDigest secretKey.parameter secretKey.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen secretKey.parameter index (digestLeaves digest) secretKey.seed
  let some layers ← sequenceLayers (fun lay => signLayerWith wcut secretKey index lay) | return none
  return some ⟨randomness, opening, layers⟩

/-- The analysis signer with randomizer cutoff `L`: `2^19` counters per WOTS+C key. -/
def analysisSign (L : ℕ) (secretKey : SecretKey) (message : Message) : m (Option Signature) :=
  signWith Selection.selectionCutoff L secretKey message

/-- With the real limit, the truncated layer signer is the real one. -/
theorem signLayer_eq_signLayerWith (secretKey : SecretKey) (index : Index) (lay : Layer) :
    Seeded.signLayer (m := m) secretKey index lay =
      signLayerWith encodingAttemptLimit secretKey index lay := rfl

/-- With the real limits, the truncated signer is the real one. -/
theorem sign_eq_signWith (secretKey : SecretKey) (message : Message) :
    Seeded.sign (m := m) secretKey message =
      signWith encodingAttemptLimit digestAttemptLimit secretKey message := rfl

end Defs

/-! ### Naturality -/

namespace Natural

open Security.Natural

variable {m n : Type → Type} [Monad m] [Monad n]
  [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] [HasQuery HashSpec n] [HasQuery ShakeCallSpec n]
  (φ : SchemeHom m n)

theorem map_signLayerWith (wcut : ℕ) (secretKey : SecretKey) (index : Index) (lay : Layer) :
    φ.map (signLayerWith wcut secretKey index lay) = signLayerWith wcut secretKey index lay := by
  simp only [signLayerWith, φ.map_bind, φ.map_layerMessage, φ.map_otsSignFrom]
  congr 1
  funext message
  congr 1
  funext result
  cases result with
  | none => simp only [φ.map_pure]
  | some pair => simp only [φ.map_bind, φ.map_pure, φ.map_layerPath]

theorem map_signWith (wcut L : ℕ) (secretKey : SecretKey) (message : Message) :
    φ.map (signWith wcut L secretKey message) = signWith wcut L secretKey message := by
  simp only [signWith, φ.map_bind, φ.map_deriveRandomizer, φ.map_signDigestLoop]
  congr 1
  funext base
  congr 1
  funext landed
  cases landed with
  | none => simp only [φ.map_pure]
  | some pair =>
      simp only [φ.map_bind, φ.map_messageDigest, φ.map_forsOpen, φ.map_sequenceLayers,
        map_signLayerWith]
      congr 1
      funext digest
      congr 1
      funext opening
      congr 1
      funext layers
      cases layers <;> simp only [φ.map_pure]

end Natural

end leanSphincs.Quantum.Truncation
