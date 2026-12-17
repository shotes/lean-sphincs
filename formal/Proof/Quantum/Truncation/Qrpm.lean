module

public import Proof.Quantum.Truncation.Generated
public import Proof.Quantum.Windows.Keccak
public import Proof.Quantum.Selection.Keccak

@[expose] public section

/-! Static cutoff losses in the comparison experiment: the SHAKE table is fixed before
sampling the public permutation. The WOTS term here charges every possible signed digest;
it needs no exposure or freshness assumption. The standard window term charges all roots. -/

open scoped ENNReal

namespace leanSphincs.Quantum.Truncation

open Model Spec Selection Windows

section Automated

attribute [local instance] automatedUsersKey

theorem prob_signerBad_keccak_automated [ShakeTable] (seed : MasterSeed) :
    Pr{let σ ← uniformPermutation}[SignerBad (keccakOf σ) (generatedKey seed (keccakOf σ))
      (scanCutoff .automated)] ≤ ((2 : ℝ≥0∞) ^ 177)⁻¹ :=
  prob_bad_automated uniformPermutation keccakOf seed
    ((prob_not_wotsGood_keccak (fixedParameter seed) seed).trans automated_messages_bound)

end Automated

section Standard

attribute [local instance] standardUsersKey

theorem prob_signerBad_keccak_standard [ShakeTable] (seed : MasterSeed) :
    Pr{let σ ← uniformPermutation}[SignerBad (keccakOf σ) (generatedKey seed (keccakOf σ))
      (scanCutoff .standard)] ≤ ((2 : ℝ≥0∞) ^ 187)⁻¹ + (2 ^ 800)⁻¹ := by
  refine prob_bad_standard uniformPermutation keccakOf seed
    ((prob_not_wotsGood_keccak (fixedParameter seed) seed).trans standard_messages_bound) ?_
  let rootOf := fun σ ↦ bytesLE hashBytes (generatedKey seed (keccakOf σ)).root
  have hr := qrpm_window_cutoff_rootOf (P := bytesLE hashBytes (fixedParameter seed))
    (by simp [bytesLE, N]) rootOf (fun σ ↦ by simp [rootOf, bytesLE, N])
  refine le_trans (prEvent_mono _ _ _ ?_) hr.le
  intro σ hbad hw
  exact hbad (windowsGood_of_windowHit_profile .standard _ _ _ (hashesAgree_of .standard σ) _ _ _ hw)

end Standard

end leanSphincs.Quantum.Truncation

end
