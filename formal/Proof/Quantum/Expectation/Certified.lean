module

public import Proof.Quantum.Expectation.Stream
public import Proof.Quantum.Certificate.Bound

@[expose] public section

/-! The certified single-user expected FORS price of the two keys.

For the `17 × 10` FORS shape the load expectation `coverLoad` is the certificate's `coverBinom`. With
`streamPrice_toReal` and the kernel-checked bounds of `Proof.Quantum.Certificate.Bound`, the expected
price of a full independent kept-view stream of `Spec.Profile.limit` views is, in units `u = 2^-160`,

* automated (`2^30` kept instances, `33,981,680` views): within `[1.5667, 1.5668] · u`;
* standard (`2^20` kept instances, `130,687` views): within `[0.4241, 0.4242] · u`.

By monotonicity the upper bounds `ρ u` (`ρ = 0.4242` standard, `1.5668` automated) hold for every
shorter stream. -/

open ENNReal

namespace leanSphincs.Quantum.Expectation

open leanSphincs.Quantum.Certificate

theorem coverLoad_eq_coverBinom [Params] (hk : forsTrees = 17) (ha : forsHeight = 10) (B n : ℕ) :
    coverLoad B n = coverBinom B n := by
  unfold coverLoad coverBinom Security.H0.leavesR
  rw [hk, ha]

theorem streamPrice_automated :
    (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal =
      coverBinom (2 ^ 30) 33981680 := by
  rw [@streamPrice_toReal automatedUsersKey, @coverLoad_eq_coverBinom automatedUsersKey rfl rfl]
  change (2 : ℝ) ^ 30 / 2 ^ 30 * coverBinom (2 ^ 30) 33981680 = _
  rw [div_self (by positivity), one_mul]

theorem streamPrice_standard :
    (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal =
      (2 ^ 20 / 2 ^ 30 : ℝ) * coverBinom (2 ^ 20) 130687 := by
  rw [@streamPrice_toReal standardUsersKey, @coverLoad_eq_coverBinom standardUsersKey rfl rfl]
  rfl

theorem streamPrice_automated_le :
    (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal ≤ 15668 / 10000 / 2 ^ 160 :=
  streamPrice_automated ▸ automated_le

theorem streamPrice_automated_ge :
    15667 / 10000 / 2 ^ 160 ≤ (@streamPrice automatedUsersKey (Spec.Profile.limit .automated)).toReal :=
  streamPrice_automated ▸ automated_ge

theorem streamPrice_standard_le :
    (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal ≤ 4242 / 10000 / 2 ^ 160 :=
  streamPrice_standard ▸ standard_le

theorem streamPrice_standard_ge :
    4241 / 10000 / 2 ^ 160 ≤ (@streamPrice standardUsersKey (Spec.Profile.limit .standard)).toReal :=
  streamPrice_standard ▸ standard_ge

/-- Automated key: every stream of at most `Spec.Profile.limit .automated` independent uniform kept views
has expected price at most `1.5668 · 2^-160`. -/
theorem streamPrice_automated_le_of_le {n : ℕ} (hn : n ≤ Spec.Profile.limit .automated) :
    @streamPrice automatedUsersKey n ≤ ENNReal.ofReal (15668 / 10000 / 2 ^ 160) :=
  (@streamPrice_mono automatedUsersKey _ _ hn).trans <| by
    rw [← ENNReal.ofReal_toReal (@streamPrice_ne_top automatedUsersKey _)]
    exact ENNReal.ofReal_le_ofReal streamPrice_automated_le

/-- Standard key: every stream of at most `Spec.Profile.limit .standard` independent uniform kept views
has expected price at most `0.4242 · 2^-160`. -/
theorem streamPrice_standard_le_of_le {n : ℕ} (hn : n ≤ Spec.Profile.limit .standard) :
    @streamPrice standardUsersKey n ≤ ENNReal.ofReal (4242 / 10000 / 2 ^ 160) :=
  (@streamPrice_mono standardUsersKey _ _ hn).trans <| by
    rw [← ENNReal.ofReal_toReal (@streamPrice_ne_top standardUsersKey _)]
    exact ENNReal.ofReal_le_ofReal streamPrice_standard_le

end leanSphincs.Quantum.Expectation
