module

public import Proof.Quantum.Truncation.Generated
public import Proof.Quantum.Windows.Xor
public import Proof.Quantum.Selection.QromAddress

@[expose] public section

open OracleComp OracleSpec Quantum.Qrom
open scoped ENNReal

namespace leanSphincs.Quantum.Truncation

open Windows Selection QuantumBridge Spec

private theorem digest_read_eq (v : BitVec 256) :
    (Transfer.digestBytesEquivBitVec.symm v).toList = bytesLE 32 v := by
  obtain ⟨d, rfl⟩ := Transfer.digestBytesEquivBitVec.surjective v
  rw [Equiv.symm_apply_apply]
  refine (bytesLE_eq_of_toNat _ _ (Vector.length_toList ..) ?_).symm
  rw [Transfer.digestBytesEquivBitVec_apply, BitVec.toNat_ofNat]
  have h := Rpm.foldr_bytes_lt d.toList
  rw [Vector.length_toList] at h
  exact Nat.mod_eq_of_lt h

/-- The byte-level window experiment reads exactly the fixed functions of the signer. -/
theorem windowHashes_agree [Params] (T : HashInput → ShakeOutput) (H : DigestTable) :
    HashesAgree (windowHashes (fun x l ↦ (bytesLE shakeBytes (T x)).take l) H) (xorTable H) T := by
  refine ⟨fun x ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp only [windowHashes, funHashes, digestRead, Equiv.trans_apply, xorTable_apply]
  exact digest_read_eq ((bitsEquiv 256).symm (H (address x)))

section Automated

attribute [local instance] automatedUsersKey

theorem prob_signerBad_xor_automated [ShakeTable] [SampleableType DigestTable] (seed : MasterSeed) :
    Pr{let H ← $ᵗ DigestTable}[SignerBad (xorTable H) (generatedKey seed (xorTable H))
      (scanCutoff .automated)] ≤ ((2 : ℝ≥0∞) ^ 337)⁻¹ :=
  prob_bad_automated ($ᵗ DigestTable) xorTable seed
    ((prob_not_wotsGood_xor (fixedParameter seed) seed).trans automated_bound)

end Automated

section Standard

attribute [local instance] standardUsersKey

/-- Both truncations at the generated key, without conditioning on its table-dependent root. -/
theorem prob_signerBad_xor_standard [ShakeTable] [SampleableType DigestTable] (seed : MasterSeed) :
    Pr{let H ← $ᵗ DigestTable}[SignerBad (xorTable H) (generatedKey seed (xorTable H))
      (scanCutoff .standard)] ≤ ((2 : ℝ≥0∞) ^ 347)⁻¹ + (2 ^ 800)⁻¹ := by
  refine prob_bad_standard ($ᵗ DigestTable) xorTable seed
    ((prob_not_wotsGood_xor (fixedParameter seed) seed).trans standard_bound) ?_
  let rootOf := fun H ↦ bytesLE hashBytes (generatedKey seed (xorTable H)).root
  have hr := prob_miss_xor_rootOf (fun x l ↦ (bytesLE shakeBytes (ShakeTable.fn x)).take l)
    (P := bytesLE hashBytes (fixedParameter seed)) (by simp [bytesLE, N]) rootOf
    (fun H ↦ by simp [rootOf, bytesLE, N])
  refine le_trans (prEvent_mono _ _ _ ?_) hr.le
  intro H hbad hw
  exact hbad (windowsGood_of_windowHit_profile .standard _ _ _
    (windowHashes_agree ShakeTable.fn H) _ _ _ hw)

end Standard

end leanSphincs.Quantum.Truncation

end
