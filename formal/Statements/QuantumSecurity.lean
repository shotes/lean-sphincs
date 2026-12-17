module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary. Each quantum round queries `P` parallel slots with XOR responses;
the direction (forward or inverse) of each slot can be chosen in superposition, independently of
the other slots. Signing requests are classical.

For a single user, `q` counts only quantum rounds. For up to `2^40` users, `q` counts rounds
plus all signing requests, including repeats and failures. In both cases `maxSignings` limits
requests for the forged user. See `SECURITYMODEL.md` for the security model summary.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile: with at most 130,687
classical signing requests and `q` rounds of `P` parallel superposition `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^108`. -/
theorem qrpmUnforgeabilityStandard (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct}) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof P q

/-- Single-user QRPM strong unforgeability for the `automated` profile: with at most 33,981,680
classical signing requests and `q` rounds of `P` parallel superposition `π`/`π⁻¹` slots, gives a
general upper bound for all `(P, q)` and a `1/2` guarantee at `q ≤ 2^40`, `P * q ≤ 2^107`. -/
theorem qrpmUnforgeabilityAutomated (P q : ℕ) :
    -- General bound for all widths `P` and depths `q`
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct}) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56)
    ∧
    -- Concrete 1/2 guarantee at depth `q ≤ 2^40`
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct}) (q := q) (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof P q

/-- Multi-user QRPM strong unforgeability for the `standard` profile: up to `2^40` users,
at most 130,687 signing requests for the forged user, and at most `q` quantum rounds and
signing requests combined. Success is at most `1/2` if `q ≤ 2^40` and `P * q ≤ 2^91`. -/
theorem multiUserQrpmUnforgeabilityStandard (P q : ℕ) (hP : 1 ≤ P) :
    -- General bound for positive widths and all combined budgets
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct, .sign}) (q := q)
      (((3_994_101_571 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee for combined budgets up to 2^40
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct, .sign}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof P q hP

/-- Multi-user QRPM strong unforgeability for the `automated` profile: up to `2^40` users,
at most 33,981,680 signing requests for the forged user, and at most `q` quantum rounds and
signing requests combined. Success is at most `1/2` if `q ≤ 2^40` and `P * q ≤ 2^94`. -/
theorem multiUserQrpmUnforgeabilityAutomated (P q : ℕ) (hP : 1 ≤ P) :
    -- General bound for positive widths and all combined budgets
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct, .sign}) (q := q)
      (((69_235_372 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    -- Concrete 1/2 guarantee for combined budgets up to 2^40
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct, .sign}) (q := q) (1 / 2)) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof P q hP

end leanSphincs
