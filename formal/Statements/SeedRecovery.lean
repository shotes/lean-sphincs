module

public import Proof.Spec.SeedRecovery

@[expose] public section

/-!
# leanSPHINCS: seed-recovery resistance under chosen-message attacks

The seed-recovery game (`Model/SeedRecovery.lean`) in the random permutation model
(`Model/RandomPermutationModel.lean`): key generation runs from a uniform 32-byte seed; the
adversary receives `pk` and may query coins, `π`, `π⁻¹`, and the deterministic signing oracle of
`Scheme/Spec.lean` for the one user, with no separate cap on signing requests, before outputting a
candidate 32-byte seed `seed'`. It wins if re-deriving a public key from `seed'` yields `pk`.

In the counting mode `{.direct, .signer, .verifier}` (charging the adversary's own calls of `π` and
`π⁻¹`, the signer's calls of `π`, and the re-derivation calls of `π`, while key generation is not
charged), for every adversary and every `q ≥ 1`, the probability that the adversary recovers a seed
re-deriving `pk` with charged work at most `q` is at most `q · 2^-236`. The same bound holds in
every larger mode (`SeedRecoveryResistant.mono_mode`).

The theorems are for one key and a classical adversary. The re-derivation is charged, so the
advantage is `0` for `q` below the cost of one key generation (`Spec.keygenCalls`: 628,748 calls
for the standard profile, 643,825,664 for the automated one), and the bound has content only above
it. The number 236 is not tight: the proof charges every signing request the largest cost of a
signature and bounds their number by the smallest, a loss of about 17.8 bits against the ceiling of
256 bits (`SECURITYMODEL.md`).
-/

namespace leanSphincs

open Model

/-- In the random permutation model, the standard profile has 236 bits of seed-recovery resistance
under chosen-message attacks in the mode `{.direct, .signer, .verifier}`, with no separate signing
limit. -/
theorem seedRecoveryStandardUsers :
    SeedRecoveryResistant (Spec.scheme .standard) {.direct, .signer, .verifier} 236 :=
  Spec.seedRecoveryResistant .standard

/-- In the random permutation model, the automated profile has 236 bits of seed-recovery resistance
under chosen-message attacks in the mode `{.direct, .signer, .verifier}`, with no separate signing
limit. -/
theorem seedRecoveryAutomatedUsers :
    SeedRecoveryResistant (Spec.scheme .automated) {.direct, .signer, .verifier} 236 :=
  Spec.seedRecoveryResistant .automated

end leanSphincs

end
