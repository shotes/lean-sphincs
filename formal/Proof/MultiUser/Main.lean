module

public import Proof.MultiUser.Reduction.LazyBound
public import Proof.MultiUser.Reduction.Bridge
public import Proof.MultiUser.Reduction.Bits

@[expose] public section

/-!
# Multi-user security of the scheme

`muRomBound`: in the random-oracle experiment of `n` users of `Rpm.scheme`, an adversary that itself
makes at most `q` hash calls on every path wins with probability at most
`forgeryBound n (q + verifierHashCalls) hashCount c`, for every bound `c` on the largest covered
fraction of FORS among `n` users with `signatureLimit` signatures per user. The steps:

* `romWin_le_average_seededGame`: the experiment is the game of the reduction with the hash budget
  `q + verifierHashCalls` and the request bound `signatureLimit`, on the average over the seeds;
* `average_seededGame_le_forgeryBound`: the game is won with probability at most
  `forgeryBound n (q + verifierHashCalls) hashCount (coverMax …)`;
* `forgeryBound_mono_cover`: `coverMax … ≤ c`.

With the transfer from the random oracles to the permutation
(`stronglyUnforgeable_signMode_of_muRom_accept`) and the numbers of `Reduction/Bits.lean`, this gives
multi-user strong unforgeability of the scheme of `Scheme/Spec.lean` in the counting mode
`{direct, sign, verifier}`, for both profiles at `2^10, 2^20, 2^30, 2^40` users:

| users  | standard (130687 signatures) | automated (33981680 signatures) |
|--------|------------------------------|---------------------------------|
| `2^10` | 154 bits                     | 155 bits                        |
| `2^20` | 148 bits                     | 151 bits                        |
| `2^30` | 144 bits                     | 147 bits                        |
| `2^40` | 140 bits                     | 144 bits                        |
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser

open Core Spec

/-- **The random-oracle bound of `n` users of `Rpm.scheme`.** For every bound `c` on the largest
covered fraction of FORS among `n` users with `signatureLimit` signatures per user, an adversary
that itself makes at most `q` hash calls on every path wins the random-oracle experiment of `n`
users with probability at most `forgeryBound n (q + verifierHashCalls) hashCount c`. -/
theorem muRomBound [Params] (hb : 0 < keptHeight topLayer) (n : ℕ) {c : ℝ≥0∞}
    (hc : Cover.coverMax (Fors.Covers (k := forsTrees) (a := forsHeight)) totalHeight
      subtreeHeight n signatureLimit ≤ c) :
    MuRomBound shakePrefix Rpm.scheme n
      (fun q => forgeryBound n (q + Security.verifierHashCalls) hashCount c) := by
  intro q main hq
  exact (romWin_le_average_seededGame q main hq).trans
    ((average_seededGame_le_forgeryBound hb _ signatureLimit (uMain main)).trans
      (forgeryBound_mono_cover _ _ _ hc))

/-- The top layer of the standard profile keeps a subtree of positive height. -/
theorem keptHeight_pos_standard : 0 < @keptHeight Profile.standard.params
    (@topLayer Profile.standard.params) := by
  decide

/-- The top layer of the automated profile keeps a subtree of positive height. -/
theorem keptHeight_pos_automated : 0 < @keptHeight Profile.automated.params
    (@topLayer Profile.automated.params) := by
  decide

/-! ## The standard profile -/

/-- **Multi-user strong unforgeability, standard profile, `2^10` users: 154 bits.** -/
theorem stronglyUnforgeable_standard_users10 :
    Model.StronglyUnforgeable (Spec.scheme .standard) (2 ^ 10) 130687
      {.direct, .sign, .verifier} 154 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.standard _
    (fun n _ hn => @muRomBound Profile.standard.params keptHeight_pos_standard n _
      (coverMax_standard_users10 n hn))
    harith_standard_users10

/-- **Multi-user strong unforgeability, standard profile, `2^20` users: 148 bits.** -/
theorem stronglyUnforgeable_standard_users20 :
    Model.StronglyUnforgeable (Spec.scheme .standard) (2 ^ 20) 130687
      {.direct, .sign, .verifier} 148 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.standard _
    (fun n _ hn => @muRomBound Profile.standard.params keptHeight_pos_standard n _
      (coverMax_standard_users20 n hn))
    harith_standard_users20

/-- **Multi-user strong unforgeability, standard profile, `2^30` users: 144 bits.** -/
theorem stronglyUnforgeable_standard_users30 :
    Model.StronglyUnforgeable (Spec.scheme .standard) (2 ^ 30) 130687
      {.direct, .sign, .verifier} 144 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.standard _
    (fun n _ hn => @muRomBound Profile.standard.params keptHeight_pos_standard n _
      (coverMax_standard_users30 n hn))
    harith_standard_users30

/-- **Multi-user strong unforgeability, standard profile, `2^40` users: 140 bits.** -/
theorem stronglyUnforgeable_standard_users40 :
    Model.StronglyUnforgeable (Spec.scheme .standard) (2 ^ 40) 130687
      {.direct, .sign, .verifier} 140 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.standard _
    (fun n _ hn => @muRomBound Profile.standard.params keptHeight_pos_standard n _
      (coverMax_standard_users40 n hn))
    harith_standard_users40

/-! ## The automated profile -/

/-- **Multi-user strong unforgeability, automated profile, `2^10` users: 155 bits.** -/
theorem stronglyUnforgeable_automated_users10 :
    Model.StronglyUnforgeable (Spec.scheme .automated) (2 ^ 10) 33981680
      {.direct, .sign, .verifier} 155 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.automated _
    (fun n _ hn => @muRomBound Profile.automated.params keptHeight_pos_automated n _
      (coverMax_automated_users10 n hn))
    harith_automated_users10

/-- **Multi-user strong unforgeability, automated profile, `2^20` users: 151 bits.** -/
theorem stronglyUnforgeable_automated_users20 :
    Model.StronglyUnforgeable (Spec.scheme .automated) (2 ^ 20) 33981680
      {.direct, .sign, .verifier} 151 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.automated _
    (fun n _ hn => @muRomBound Profile.automated.params keptHeight_pos_automated n _
      (coverMax_automated_users20 n hn))
    harith_automated_users20

/-- **Multi-user strong unforgeability, automated profile, `2^30` users: 147 bits.** -/
theorem stronglyUnforgeable_automated_users30 :
    Model.StronglyUnforgeable (Spec.scheme .automated) (2 ^ 30) 33981680
      {.direct, .sign, .verifier} 147 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.automated _
    (fun n _ hn => @muRomBound Profile.automated.params keptHeight_pos_automated n _
      (coverMax_automated_users30 n hn))
    harith_automated_users30

/-- **Multi-user strong unforgeability, automated profile, `2^40` users: 144 bits.** -/
theorem stronglyUnforgeable_automated_users40 :
    Model.StronglyUnforgeable (Spec.scheme .automated) (2 ^ 40) 33981680
      {.direct, .sign, .verifier} 144 :=
  stronglyUnforgeable_signMode_of_muRom_accept Profile.automated _
    (fun n _ hn => @muRomBound Profile.automated.params keptHeight_pos_automated n _
      (coverMax_automated_users40 n hn))
    harith_automated_users40

end leanSphincs.MultiUser

end
