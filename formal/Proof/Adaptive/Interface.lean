module

public import Proof.Signing.Sign
public import Proof.Signing.Transfer
public import Proof.Signing.Numbers
public import Proof.Transfer.AdvBudget

@[expose] public section

/-! The signing cost against an adversary that sees the key and asks for signatures: the scheme of the
game in the random-oracle model (`adaptiveScheme`), the bound of one fresh signature (`freshBound`),
and the numeric certificate (`CertificateN`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Signing

open Model Transfer Rpm Rpm.Cost

variable [Params]

/-- The game's scheme: the adversary gets the whole key (public and secret); its forgery is a message,
which wins when its signature fails or makes more than `T` search queries. -/
noncomputable def adaptiveScheme (T : ℕ) :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed (PublicKey × Seeded.SecretKey)
      Seeded.SecretKey Message (Option Signature) Message where
  sample := sampleMasterSeed
  keygen seed := (fun keys ↦ (keys, keys.2)) <$>
    (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
  sign sk m := (Seeded.sign sk m : OracleComp TwoHash (Option Signature))
  verify pk m := slowFlag T <$>
    withQueryCost searchWeight (Seeded.sign pk.2 m : OracleComp TwoHash (Option Signature))
  win := fun _ _ ↦ true

/-- The bound of one signature of a message outside `Members`, from a cache of key-generation entries
only (`signMean_le_of_not_mem`, `keyMean_le`), divided by `z^(T+1)`. -/
noncomputable def freshBound (z Mg Mc : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  (Mg + z ^ (T + 1) * (landFail * z) ^ digestAttemptLimit) * z ^ (digestCalls * digestCallCost) *
    (Mc + z ^ (T + 1) * (encodeFail * z) ^ encodingAttemptLimit) ^ numLayers / z ^ (T + 1)

omit [Params] in
/-- A certificate for `T` search queries over `N + 1` signatures, with room `2^-180` for the transfer. -/
def CertificateN (ρg ρc : ℝ≥0∞) (T N : ℕ) : Prop :=
  ∃ z Mg Mc : ℝ≥0∞, 1 ≤ z ∧ z ≠ ⊤ ∧
    (1 - ρg) * z + ρg * z * Mg ≤ Mg ∧ z ≤ Mg ∧
    (1 - ρc) * z + ρc * z * Mc ≤ Mc ∧ z ≤ Mc ∧
    ((N + 1 : ℕ) : ℝ≥0∞) * ((Mg + z ^ (T + 1) * (ρg * z) ^ 2 ^ 32) * z ^ 1 *
        (Mc + z ^ (T + 1) * (ρc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1)) + (2 : ℝ≥0∞)⁻¹ ^ 180 ≤
      (2 : ℝ≥0∞)⁻¹ ^ 160

end leanSphincs.Signing

end
