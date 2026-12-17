module

public import Proof.Quantum.StaticWave.GraphPublic
public import Proof.Quantum.StaticWave.Prices

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Wots Stopped _root_.Quantum Security Security.Graph Security.PrunedGraph
open scoped ENNReal

variable (p : Profile) (P : Word) (T : Table) {I : Type} {Rg : I → QReg}
  (A : Action Rg) (a : Adversary Rg) (G : Hash)

/-- Keep the exact win predicate through both static cutoffs. In particular, the proof may
use acceptance at the WOTS layer it reaches, not an encoding collision at an arbitrary key. -/
noncomputable def verified : ℝ≥0∞ :=
  flag (Good p G P T ∧ ¬Bad p G P T) * avg fun R : Bases ↦
    win A (Surrogates.reveal p T (capped p G P T R)) a

noncomputable def onLabels (Y : @CanonicalGraphLabels p.params) : ℝ≥0∞ :=
  flag (Good p G P T ∧ ¬Bad p G P T) * avg fun R : Bases ↦
    win A (Surrogates.reveal p T
      { detached p G P T R with sign := GraphSigner.fromLabels p P T R G Y }) a

theorem verified_eq (Y : @CanonicalGraphLabels p.params)
    (h : ∀ R, (capped p G P T R).sign = GraphSigner.fromLabels p P T R G Y) :
    verified p P T A a G = onLabels p P T A a G Y := by
  refine congrArg (_ * ·) (avg_congr fun R ↦ ?_)
  rw [← h R]
  rfl

theorem verified_le : verified p P T A a G ≤ 1 := by
  unfold verified
  by_cases h : Good p G P T ∧ ¬Bad p G P T
  · rw [flag_true h, one_mul]
    exact avg_le fun R ↦ Compare.win_le_one ..
  · rw [flag_false h, zero_mul]; exact zero_le

theorem scan_le_verified (len : ∀ x, (G x).length = 32) (hg : Good p G P T) :
    scanWin p G P T (unitaryOracle A) a ≤ verified p P T A (Surrogates.forget p a) G +
      flag (Bad p G P T) := by
  rw [← announced_forget]
  by_cases hb : Bad p G P T
  · rw [flag_true hb]
    exact (announced_le ..).trans le_add_self
  · rw [flag_false hb, add_zero, verified, flag_true (And.intro hg hb), one_mul]
    refine le_of_eq (avg_congr fun R ↦ ?_)
    rw [bounded_eq_detached p P T R len hg, capped_eq_detached p P T R len hg hb]
    rfl

theorem qrom_private_le_verified (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin p b ≤
      (avg fun H ↦ avg fun P ↦ avg fun T ↦ verified p P T (Qrom.hAct H) (Surrogates.forget p b)
        (Qrom.publicH H)) + qromWotsLoss p + windowLoss p := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (qromWotsBad_le p)) le_rfl)
  unfold qromWotsBad
  simp only [← avg_add]
  exact qrom_privateWin_le_of p b fun H P T hg ↦ scan_le_verified p P T _ b _ (Qrom.publicH_length H) hg

theorem qrpm_private_le_verified (b : Adversary Qrpm.Ports) :
    Qrpm.privateWin p b ≤
      (avg fun P ↦ avg fun T ↦ avg fun π ↦ verified p P T (rpmAction π) (Surrogates.forget p b)
        (Qrpm.publicH π)) + qrpmWotsLoss p + windowLoss p := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (qrpmWotsBad_le_exposed p)) le_rfl)
  unfold qrpmWotsBad
  simp only [← avg_add]
  exact qrpm_privateWin_le_of p b fun P T π hg ↦ scan_le_verified p P T _ b _ (Qrpm.publicH_length π) hg

end leanSphincs.QuantumGame.StaticWave
