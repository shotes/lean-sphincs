module

public import Proof.Quantum.StaticWave.Windows
public import Proof.Quantum.Windows.Keccak
public import Proof.Qrpm.Material

@[expose] public section

/-!
# The standard window cutoff in the QRPM private game

In `Qrpm.privateWin` the honest `H_msg` is `Qrpm.publicH π = (hashesOf π).keccak256` for the one
uniform permutation `π`, the private material `P, T` is independent of `π`, and the window
condition is taken at the actual root of the honest key, a function of `π, P, T`. A 120-byte
`H_msg` input is one block absorbed into the zero state; for fixed `P, T` the root is a function
of `π`, covered by the union over all `2^160` roots with sampling without replacement
(`Windows.qrpm_window_cutoff_rootOf`): no independence between the root and `π` and no sampling
approximation is assumed. Hence `qrpmBad .standard < 2^-800` and `qrpmBad .automated = 0`.

`qrpm_privateWin_le` bounds `Qrpm.privateWin` by the flagged stopped scan of
`Stopped.Digest.detached` plus `qrpmBad`; the automated private win is the stopped scan exactly
(`qrpm_privateWin_automated`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private _root_.Quantum

/-- The window failure of the QRPM private material. -/
noncomputable def qrpmBad (p : Profile) : ℝ≥0∞ :=
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
    flag (¬ Good p (Qrpm.publicH π) P T)

/-- **Standard QRPM window cutoff**, at the honest key's root computed from `π`. -/
theorem qrpmBad_standard_lt : qrpmBad .standard < (2 ^ 800)⁻¹ := by
  let := SampleableType.ofFintype Qrpm.Permutation
  unfold qrpmBad
  refine avg_lt fun P ↦ avg_lt fun T ↦ ?_
  rw [avg_flag_eq]
  have hr := leanSphincs.Quantum.Windows.qrpm_window_cutoff_rootOf (P := P.toList) (by simp [N])
    (fun π ↦ Stopped.root .standard (Qrpm.publicH π) P T)
    (fun π ↦ length_root .standard (Qrpm.publicH_length π) P T)
  refine lt_of_le_of_lt ?_ hr
  exact prEvent_mono _ _ _ fun π hπ hw ↦ hπ ((windowHit_congr fun _ ↦ rfl).mpr hw)

theorem qrpmBad_automated : qrpmBad .automated = 0 := by
  unfold qrpmBad
  simp only [flag_false (not_not.mpr (good_automated _ _ _))]
  rw [avg_const, avg_const, avg_const]

theorem qrpmBad_le (p : Profile) : qrpmBad p ≤ windowLoss p := by
  cases p
  · exact qrpmBad_standard_lt.le
  · exact qrpmBad_automated.le

/-- **The QRPM private win** is at most the flagged stopped scan of `Stopped.Digest.detached` plus
the window failure. -/
theorem qrpm_privateWin_le (p : Profile) (a : Adversary Qrpm.Ports) :
    Qrpm.privateWin p a ≤
      (avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
        flag (Good p (Qrpm.publicH π) P T) *
          scanWin p (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a) + qrpmBad p := by
  unfold Qrpm.privateWin qrpmBad
  rw [← avg_add]
  refine avg_mono fun P ↦ ?_
  rw [← avg_add]
  refine avg_mono fun T ↦ ?_
  rw [avg_comm, ← avg_add]
  exact avg_mono fun π ↦ avg_win_le p (Qrpm.publicH_length π) P T (rpmAction π) a

/-- The same without the flag. -/
theorem qrpm_privateWin_le_scan (p : Profile) (a : Adversary Qrpm.Ports) :
    Qrpm.privateWin p a ≤
      (avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
        scanWin p (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a) + windowLoss p := by
  refine (qrpm_privateWin_le p a).trans (add_le_add (avg_mono fun P ↦ avg_mono fun T ↦
    avg_mono fun π ↦ ?_) (qrpmBad_le p))
  calc flag (Good p (Qrpm.publicH π) P T) *
        scanWin p (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a
      ≤ 1 * scanWin p (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a :=
        mul_le_mul_left (flag_mono (fun _ ↦ trivial : _ → True) |>.trans_eq (flag_true trivial)) _
    _ = _ := one_mul _

/-- Any bound on the stopped scan at the good material bounds the private win, plus the window loss. -/
theorem qrpm_privateWin_le_of (p : Profile) (a : Adversary Qrpm.Ports)
    {g : Word → Table → Qrpm.Permutation → ℝ≥0∞}
    (hg : ∀ P T π, Good p (Qrpm.publicH π) P T →
      scanWin p (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a ≤ g P T π) :
    Qrpm.privateWin p a ≤
      (avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦ g P T π) +
        windowLoss p := by
  refine (qrpm_privateWin_le p a).trans (add_le_add (avg_mono fun P ↦ avg_mono fun T ↦
    avg_mono fun π ↦ ?_) (qrpmBad_le p))
  by_cases h : Good p (Qrpm.publicH π) P T
  · rw [flag_true h, one_mul]; exact hg P T π h
  · rw [flag_false h, zero_mul]; exact zero_le

/-- **Automated QRPM**: the private win is the stopped scan, with no window loss. -/
theorem qrpm_privateWin_automated (a : Adversary Qrpm.Ports) :
    Qrpm.privateWin .automated a =
      avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
        scanWin .automated (Qrpm.publicH π) P T (unitaryOracle (rpmAction π)) a := by
  unfold Qrpm.privateWin
  refine avg_congr fun P ↦ avg_congr fun T ↦ ?_
  rw [avg_comm]
  exact avg_congr fun π ↦ avg_win_automated (Qrpm.publicH_length π) P T (rpmAction π) a

end leanSphincs.QuantumGame.StaticWave
