module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.OneUser
public import Proof.Transfer.VerifierMode
public import Proof.MultiUser.Main

@[expose] public section

/-!
# leanSPHINCS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) in the random permutation model, with up to `maxUsers` users:
the game counts the work of a run by kind, a counting mode says which kinds are charged to the
adversary, and `maxSignings` caps the signing requests for the user of the forgery.

The first two theorems are for one user, in the mode `{direct, verifier}`: the adversary's own calls of `π` and `π⁻¹`
and the calls of `π` of the final verification are charged; key generation and the signer are not.

The last two are for up to `2^10`, `2^20`, `2^30` and `2^40` users. The mode
`{direct, signingRequests, verifier}` charges the adversary's own calls, its signing requests
(one unit each) and the final verification. -/

namespace leanSphincs

open Model

/-- In the random permutation model, the standard profile has 159 bits of security for one user in
the counting mode `{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that
the adversary forges with at most 130,687 signing requests and with at most `q` calls of `π` and
`π⁻¹`, its own and those of the final verification, is at most `q · 2^-159`.

A verification that accepts makes exactly 920 calls of `π` (`Spec.verify_accept_calls_eq`), so the
event is empty for `q < 920`. In the mode `{direct}` the bound is `(q + 920) · 2^-159`
(`SECURITYMODEL.md`). -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (maxSignings := 130_687)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
      (Spec.verify_accept_calls .standard) le_rfl

/-- In the random permutation model, the automated profile has 159 bits of security for one user in
the counting mode `{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that
the adversary forges with at most 33,981,680 signing requests and with at most `q` calls of `π` and
`π⁻¹`, its own and those of the final verification, is at most `q · 2^-159`.

A verification that accepts makes exactly 920 calls of `π` (`Spec.verify_accept_calls_eq`), so the
event is empty for `q < 920`. In the mode `{direct}` the bound is `(q + 920) · 2^-159`
(`SECURITYMODEL.md`). -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
      (Spec.verify_accept_calls .automated) le_rfl

/-- In the random permutation model, the standard profile has 154, 148, 144 and 140 bits of security
for up to `2^10`, `2^20`, `2^30` and `2^40` users in the counting mode `{direct, signingRequests, verifier}`:
for every number of users up to the bound, every adversary and every `q ≥ 1`, the probability that
the adversary forges for a user to which it made at most 130,687 signing requests, with its own
calls of `π` and `π⁻¹`, its signing requests (for all users) and the calls of `π` of the final
verification at most `q` in all, is at most `q · 2^-bits`.

For one user, this gives 154 bits. `unforgeabilityStandardUsers` is stronger there: 159 bits, in the
mode `{direct, verifier}`, which does not charge the signing requests. -/
theorem multiUserUnforgeabilityStandardSignMode :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 10)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 154) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 20)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 148) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 30)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40)
      (maxSignings := 130_687)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 140) :=
  ⟨MultiUser.stronglyUnforgeable_standard_users10, MultiUser.stronglyUnforgeable_standard_users20,
    MultiUser.stronglyUnforgeable_standard_users30, MultiUser.stronglyUnforgeable_standard_users40⟩

/-- In the random permutation model, the automated profile has 155, 151, 147 and 144 bits of
security for up to `2^10`, `2^20`, `2^30` and `2^40` users in the counting mode
`{direct, signingRequests, verifier}`: for every number of users up to the bound, every adversary and every
`q ≥ 1`, the probability that the adversary forges for a user to which it made at most 33,981,680
signing requests, with its own calls of `π` and `π⁻¹`, its signing requests (for all users) and the
calls of `π` of the final verification at most `q` in all, is at most `q · 2^-bits`.

For one user, this gives 155 bits. `unforgeabilityAutomatedUsers` is stronger there: 159 bits, in
the mode `{direct, verifier}`, which does not charge the signing requests. -/
theorem multiUserUnforgeabilityAutomatedSignMode :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 10)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 155) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 20)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 151) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 30)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 147) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40)
      (maxSignings := 33_981_680)
      (countingMode := {.direct, .signingRequests, .verifier})
      (securityBits := 144) :=
  ⟨MultiUser.stronglyUnforgeable_automated_users10, MultiUser.stronglyUnforgeable_automated_users20,
    MultiUser.stronglyUnforgeable_automated_users30, MultiUser.stronglyUnforgeable_automated_users40⟩

end leanSphincs
