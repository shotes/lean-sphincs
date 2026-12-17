module

public import Proof.Quantum.StaticWave.Windows
public import Proof.Quantum.Windows.Xor
public import Proof.Qrom.Simulate
public import Proof.Spec.LiftRpm
public import Proof.Rpm.Bridge

@[expose] public section

/-!
# The standard window cutoff in the QROM private game

In `Qrom.privateWin` the honest `H_msg` is `Qrom.publicH H` for the uniform digest table `H`, the
private material `P, T` is independent of `H`, and the window condition is taken at the actual
root of the honest key, a function of `H, P, T`. For fixed `P, T` the root is a function of `H`,
covered by the union over all `2^160` roots (`Windows.prob_miss_xor_rootOf`): no independence
between the root and `H` is assumed. Hence `qromBad .standard < 2^-800` and `qromBad .automated = 0`.

`privateWin_le` bounds `Qrom.privateWin` by the flagged stopped scan of `Stopped.Digest.detached`
plus `qromBad`; the automated private win is the stopped scan exactly (`privateWin_automated`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private _root_.Quantum QuantumBridge

/-- The scheme's bytes of an XOR digest register. -/
theorem digestRead_toList (y : _root_.Quantum.Qrom.DigestResponse) :
    (leanSphincs.Quantum.Windows.digestRead y).toList = bytesLE 32 ((bitsEquiv 256).symm y) := by
  simp only [leanSphincs.Quantum.Windows.digestRead, Equiv.trans_apply]
  generalize (bitsEquiv 256).symm y = v
  obtain ⟨d, rfl⟩ := Transfer.digestBytesEquivBitVec.surjective v
  rw [Equiv.symm_apply_apply]
  refine (bytesLE_eq_of_toNat _ _ (Vector.length_toList ..) ?_).symm
  rw [Transfer.digestBytesEquivBitVec_apply, BitVec.toNat_ofNat]
  have h := Rpm.foldr_bytes_lt d.toList
  rw [Vector.length_toList] at h
  exact Nat.mod_eq_of_lt h

/-- The window experiment of `Windows.Xor` reads the game's `H_msg`. -/
theorem keccak256_windowHashes (H : Qrom.Digests) (P : Word) (T : Table) (x : Bytes) :
    (hashes (Qrom.publicH H) P zeros T).keccak256 x =
      (leanSphincs.Quantum.Windows.windowHashes (fun _ _ ↦ []) H).keccak256 x := by
  simp only [leanSphincs.Quantum.Windows.windowHashes, leanSphincs.Quantum.Windows.funHashes,
    digestRead_toList]
  rfl

/-- The window failure of the QROM private material. -/
noncomputable def qromBad (p : Profile) : ℝ≥0∞ :=
  avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
    flag (¬ Good p (Qrom.publicH H) P T)

/-- **Standard QROM window cutoff**, at the honest key's root computed from `H`. -/
theorem qromBad_standard_lt : qromBad .standard < (2 ^ 800)⁻¹ := by
  let := SampleableType.ofFintype Qrom.Digests
  unfold qromBad
  rw [avg_comm (fun (H : Qrom.Digests) (P : Word) ↦ avg fun T : Table ↦
    flag (¬ Good .standard (Qrom.publicH H) P T))]
  refine avg_lt fun P ↦ ?_
  rw [avg_comm (fun (H : Qrom.Digests) (T : Table) ↦ flag (¬ Good .standard (Qrom.publicH H) P T))]
  refine avg_lt fun T ↦ ?_
  rw [avg_flag_eq]
  have hr := leanSphincs.Quantum.Windows.prob_miss_xor_rootOf (fun _ _ ↦ []) (P := P.toList)
    (by simp [N]) (fun H ↦ Stopped.root .standard (Qrom.publicH H) P T)
    (fun H ↦ length_root .standard (Qrom.publicH_length H) P T)
  refine lt_of_le_of_lt ?_ hr
  refine prEvent_mono _ _ _ fun H hH hw ↦ hH ?_
  exact (windowHit_congr (keccak256_windowHashes H P T)).mpr hw

theorem qromBad_automated : qromBad .automated = 0 := by
  unfold qromBad
  simp only [flag_false (not_not.mpr (good_automated _ _ _))]
  rw [avg_const, avg_const, avg_const]

theorem qromBad_le (p : Profile) : qromBad p ≤ windowLoss p := by
  cases p
  · exact qromBad_standard_lt.le
  · exact qromBad_automated.le

/-- **The QROM private win** is at most the flagged stopped scan of `Stopped.Digest.detached` plus
the window failure. -/
theorem qrom_privateWin_le (p : Profile) (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin p b ≤
      (avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
        flag (Good p (Qrom.publicH H) P T) *
          scanWin p (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b) + qromBad p := by
  unfold Qrom.privateWin qromBad
  rw [← avg_add]
  refine avg_mono fun H ↦ ?_
  rw [← avg_add]
  refine avg_mono fun P ↦ ?_
  rw [← avg_add]
  exact avg_mono fun T ↦ avg_win_le p (Qrom.publicH_length H) P T (Qrom.hAct H) b

/-- The same without the flag. -/
theorem qrom_privateWin_le_scan (p : Profile) (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin p b ≤
      (avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
        scanWin p (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b) + windowLoss p := by
  refine (qrom_privateWin_le p b).trans (add_le_add (avg_mono fun H ↦ avg_mono fun P ↦
    avg_mono fun T ↦ ?_) (qromBad_le p))
  calc flag (Good p (Qrom.publicH H) P T) *
        scanWin p (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b
      ≤ 1 * scanWin p (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b :=
        mul_le_mul_left (flag_mono (fun _ ↦ trivial : _ → True) |>.trans_eq (flag_true trivial)) _
    _ = _ := one_mul _

/-- Any bound on the stopped scan at the good material bounds the private win, plus the window loss. -/
theorem qrom_privateWin_le_of (p : Profile) (b : Adversary Qrom.OnlyH)
    {g : Qrom.Digests → Word → Table → ℝ≥0∞}
    (hg : ∀ H P T, Good p (Qrom.publicH H) P T →
      scanWin p (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b ≤ g H P T) :
    Qrom.privateWin p b ≤
      (avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦ g H P T) +
        windowLoss p := by
  refine (qrom_privateWin_le p b).trans (add_le_add (avg_mono fun H ↦ avg_mono fun P ↦
    avg_mono fun T ↦ ?_) (qromBad_le p))
  by_cases h : Good p (Qrom.publicH H) P T
  · rw [flag_true h, one_mul]; exact hg H P T h
  · rw [flag_false h, zero_mul]; exact zero_le

/-- **Automated QROM**: the private win is the stopped scan, with no window loss. -/
theorem qrom_privateWin_automated (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin .automated b =
      avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
        scanWin .automated (Qrom.publicH H) P T (unitaryOracle (Qrom.hAct H)) b :=
  avg_congr fun H ↦ avg_congr fun P ↦ avg_congr fun T ↦
    avg_win_automated (Qrom.publicH_length H) P T (Qrom.hAct H) b

end leanSphincs.QuantumGame.StaticWave
