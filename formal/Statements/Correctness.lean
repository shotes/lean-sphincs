module

public import Proof.Correctness.Spec

@[expose] public section

/-!
# leanSPHINCS: correctness

An adversary calls `π` and `π⁻¹` and then chooses a 32-byte seed and a 40-byte message. The signer of
`Scheme/Spec.lean`, under the keys of that seed, returns a signature of that message that the
verifier accepts, except with probability `q² / 2^436` over the random permutation, `q ≥ 1` the
adversary's calls. A signature that the signer returns always verifies; the signer returns none when
one of its searches reaches its limit of `2^32` attempts, and the bound is on that event.
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- Correctness: for a seed and a message that an adversary chooses after `q ≥ 1` calls of `π` and
`π⁻¹`, the signer returns a signature that verifies, except with probability `q² / 2^436`. -/
theorem correctness (profile : Spec.Profile) :
    Correct (Spec.scheme profile)
      (failure := fun q ↦ (q : ℝ≥0∞) ^ 2 / 2 ^ 436) :=
  Correctness.specScheme_correct profile

end leanSphincs
