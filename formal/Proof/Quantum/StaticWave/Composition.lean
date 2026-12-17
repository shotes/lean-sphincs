module

public import Proof.Quantum.Curves.Static
public import Proof.Qrom.Assembly.Reduction
public import Proof.Qrpm.Assembly.Reduction
public import Proof.Quantum.Budget.Game

@[expose] public section

/-! Public reductions. The two `*EventBound` hypotheses concern only the law of
classified outputs under the capped private signer; they are not certificates
for that law. The bad-table probabilities and both decouplings are discharged here. -/

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Compare QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile)

def RomEventBound : Prop :=
  ∀ q ≤ 2 ^ 65, ∀ b : Adversary Qrom.OnlyH, Bounded b q p.limit →
    qromEvents p b ≤ Curves.beforeStatic (Curves.Qrom.budget p q) ((2 ^ 71)⁻¹)

def RpmEventBound : Prop :=
  ∀ q ≤ 2 ^ 65, ∀ b : Adversary Qrpm.Ports, Bounded b q p.limit →
    qrpmEvents p b ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2 ^ 48)⁻¹)

section ROM

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842}) (he : RomEventBound p)
include he

theorem qrom_private_of_events {q : ℕ} (hq : q ≤ 2 ^ 65) (b : Adversary Qrom.OnlyH)
    (hb : Bounded b q p.limit) : Qrom.privateWin p b ≤ (Curves.Qrom.budget p q).total :=
  (qrom_private_le_events p b).trans <|
    (add_le_add (add_le_add (he q hq _ (Surrogates.bounded_forget p hb)) le_rfl) le_rfl).trans
      (Curves.qrom_static p q)

include hinj in
theorem romAt_of_events {q : ℕ} {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    romAt enc p a ≤ Curves.Qrom.curve p q := by
  by_cases hq : q ≤ 2 ^ 65
  · rw [Curves.Qrom.curve_eq p hq]
    exact Qrom.decouple_at p enc hinj (qrom_private_of_events p he hq) ha
  · rw [Curves.Qrom.curve, ite_eq_right hq]
    exact avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ win_le_one ..

theorem romWin_of_events {q : ℕ} {a : Adversary Qrom.Ports} (ha : Bounded a q p.limit) :
    romWin p a ≤ Curves.Qrom.curve p q :=
  romAt_of_events p address (fun _ hx _ hy ↦ address_inj hx hy) he ha

include hinj

theorem secure_qrom_of_events :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc p) p.limit (Curves.Qrom.curve p) := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  rw [sampledWin_qrom]
  exact romAt_of_events p enc hinj he ha

theorem romChoiceAt_of_events {q : ℕ} {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) : Choice.romChoiceAt enc p a ≤ Curves.Qrom.curve p (2*q) := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_of_events p enc hinj he (Choice.bounded_compile _ _ ha)

end ROM

section RPM

variable (he : RpmEventBound p)
include he

theorem qrpm_private_of_events {q : ℕ} (hq : q ≤ 2 ^ 65) (a : Adversary Qrpm.Ports)
    (ha : Bounded a q p.limit) : Qrpm.privateWin p a ≤ (Curves.Qrpm.budget p q).total :=
  (qrpm_private_le_events p a).trans <|
    (add_le_add (add_le_add (he q hq _ (Surrogates.bounded_forget p ha)) le_rfl) le_rfl).trans
      (Curves.qrpm_static p q)

theorem rpmWin_of_events {q : ℕ} {a : Adversary Qrpm.Ports} (ha : Bounded a q p.limit) :
    rpmWin p a ≤ Curves.Qrpm.curve p q := by
  by_cases hq : q ≤ 2 ^ 65
  · rw [Curves.Qrpm.curve_eq p hq, ← permutationWin_eq]
    exact Curves.Qrpm.win_le_raw p (qrpm_private_of_events p he hq a ha)
      (Stopped.CostLedger.le_refl' _) (Qrpm.decouple p ha) (Qrpm.loss_le p q)
  · rw [Curves.Qrpm.curve, ite_eq_right hq]
    exact avg_le fun _ ↦ avg_le fun _ ↦ win_le_one ..

theorem secure_qrpm_of_events :
    Secure (uniform PermWorld) quantumPermutation (permHonest p) p.limit (Curves.Qrpm.curve p) := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  rw [sampledWin_qrpm, permutationWin_eq]
  exact rpmWin_of_events p he ha

theorem rpmChoiceWin_of_events {q : ℕ}
    {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))} (ha : Bounded a q p.limit) :
    Choice.rpmChoiceWin p a ≤ Curves.Qrpm.curve p (2*q) := by
  rw [Choice.rpmChoiceWin_eq]
  exact rpmWin_of_events p he (Choice.bounded_compile _ _ ha)

end RPM

end leanSphincs.QuantumGame.StaticWave
