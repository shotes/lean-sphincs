module

public import Proof.Quantum.StaticWave.Classified
public import Proof.Quantum.StaticWave.WindowsQrom
public import Proof.Quantum.StaticWave.WindowsQrpm
public import Proof.Quantum.StaticWave.WotsExposed

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Wots
open scoped ENNReal

variable (p : Profile)

noncomputable def qromEvents (b : Adversary Qrom.OnlyH) : ℝ≥0∞ :=
  avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦ avg fun R : Bases ↦
    classifiedMass p P T R (unitaryOracle (Qrom.hAct H)) b (Qrom.publicH H)

noncomputable def qrpmEvents (a : Adversary Qrpm.Ports) : ℝ≥0∞ :=
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦ avg fun R : Bases ↦
    classifiedMass p P T R (unitaryOracle (rpmAction π)) a (Qrpm.publicH π)

/-- The classifier need only be bounded against an `H`-only adversary. The
adversary sees the surrogate targets even when the log is empty. -/
theorem qrom_private_le_events (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin p b ≤ qromEvents p (Surrogates.forget p b) + qromWotsLoss p + windowLoss p := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (qromWotsBad_le p)) le_rfl)
  unfold qromEvents qromWotsBad
  simp only [← avg_add]
  exact qrom_privateWin_le_of p b fun H P T hg ↦
    scan_le_classified p P T (Qrom.publicH_length H) b (Qrom.hAct H) hg

/-- Charge both bad tables before making any change of variables on the
permutation. Neither a fixed-root nor a fixed-WOTS-message assumption is used. -/
theorem qrpm_private_le_events (a : Adversary Qrpm.Ports) :
    Qrpm.privateWin p a ≤ qrpmEvents p (Surrogates.forget p a) + qrpmWotsLoss p + windowLoss p := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (qrpmWotsBad_le_exposed p)) le_rfl)
  unfold qrpmEvents qrpmWotsBad
  simp only [← avg_add]
  exact qrpm_privateWin_le_of p a fun P T π hg ↦
    scan_le_classified p P T (Qrpm.publicH_length π) a (rpmAction π) hg

end leanSphincs.QuantumGame.StaticWave
