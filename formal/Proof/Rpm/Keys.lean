module

public import Proof.Rpm.Headline
public import Proof.Rom.Security

@[expose] public section

/-! The security of the two keys (`Proof/Scheme/Basic.lean`) over the permutation, in the proofs' form of the
scheme (`Proof/Generic/Definitions.lean`); `Proof/Spec/Main.lean` carries it to `Scheme/Spec.lean`. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The proofs' scheme with the standard users' key has 159 bits of security. The slack 920 is the
permutation calls of a verification; the proof needs 903. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 920 159 :=
  letI := standardUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom (by decide +kernel)) (by norm_num)

/-- The proofs' scheme with the automated users' key has 159 bits of security, with the same slack. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 920 159 :=
  letI := automatedUsersKey
  Rpm.stronglyUnforgeable_mono_slack
    (stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom (by decide +kernel)) (by norm_num)

end leanSphincs
