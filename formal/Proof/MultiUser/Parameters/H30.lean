module

public import Proof.MultiUser.Parameters.Fors17x10

@[expose] public section

/-!
# Height 30 with FORS 17 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 30` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 130687` for the standard profile and
`b = 30`, `r = 33981680` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is
checked by the kernel, with thresholds refined on a dyadic grid and eight moments for both terms.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`728 / 1000 / 2^154` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 10) (r := 130687)
      { θ := 5 / 2 ^ 128, σ := 427, L := 40 } (728 / 1000 / 2 ^ 154) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`680 / 1000 / 2^155` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 10) (r := 33981680)
      { θ := 7 / 2 ^ 129, σ := 428, L := 40 } (680 / 1000 / 2 ^ 155) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`622 / 1000 / 2^148` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 20) (r := 130687)
      { θ := 7 / 2 ^ 122, σ := 867, L := 40 } (622 / 1000 / 2 ^ 148) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`710 / 1000 / 2^151` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 20) (r := 33981680)
      { θ := 7 / 2 ^ 125, σ := 799, L := 40 } (710 / 1000 / 2 ^ 151) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`719 / 1000 / 2^144` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 30) (r := 130687)
      { θ := 5 / 2 ^ 118, σ := 1234, L := 40 } (719 / 1000 / 2 ^ 144) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`595 / 1000 / 2^147` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 30) (r := 33981680)
      { θ := 5 / 2 ^ 121, σ := 1200, L := 40 } (595 / 1000 / 2 ^ 147) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`564 / 1000 / 2^140` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_17_10 (h := 30) (b := 20) (ν := 40) (r := 130687)
      { θ := 7 / 2 ^ 114, σ := 1706, L := 40 } (564 / 1000 / 2 ^ 140) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`807 / 1000 / 2^144` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_17_10 (h := 30) (b := 30) (ν := 40) (r := 33981680)
      { θ := 7 / 2 ^ 118, σ := 1650, L := 40 } (807 / 1000 / 2 ^ 144) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
