module

public import Proof.Qrom.Assembly.Verified
public import Proof.Qrpm.Assembly.Verified

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Compare QuantumBridge Wots _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {q : ℕ}

/-- Only the win probability against the assembled graph signer remains inside this
reduction. The accepting output must be fresh, and the final verifier is retained. -/
noncomputable def romReduction (q : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  ((v + qromWotsLoss p + windowLoss p) ^ (2⁻¹ : ℝ) + 4 * q / 2^128) ^ 2

noncomputable def rpmReduction (q : ℕ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  ((v + (2^358)⁻¹ + (2^79)⁻¹ + (2^240)⁻¹ + qrpmWotsLoss p + windowLoss p) ^ (2⁻¹ : ℝ) +
    (8*q + 2^34) / 2^128) ^ 2

theorem romWin_to_rankedWin {a : Adversary Qrom.Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Qrom.OnlyH, Bounded b q p.limit ∧
      romWin p a ≤ romReduction p q (Qrom.Graph.rankedWin p b) := by
  obtain ⟨x, hx⟩ := Finite.exists_max fun x ↦ Qrom.privateWin p ((Qrom.hideX x).compile a)
  refine ⟨_, Surrogates.bounded_forget p (Qrom.bounded_hideX x ha), ?_⟩
  have h := (Qrom.decouple p ha).trans (add_le_add (root_mono
    ((avg_le hx).trans (Qrom.Graph.private_le_rankedWin p _))) le_rfl)
  exact Curves.le_sq_of_root_le h

section width

open Width

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

theorem romAt_to_rankedWin {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Qrom.OnlyH, Bounded b q p.limit ∧
      romAt enc p a ≤ romReduction p q (Qrom.Graph.rankedWin p b) := by
  obtain ⟨r, hr⟩ := exists_route enc hinj
  rw [romAt_eq_widen enc r hr]
  obtain ⟨h, hh⟩ := Finite.exists_max fun h ↦ avg fun x ↦ romWin p (widen r h x a)
  obtain ⟨x, hx⟩ := Finite.exists_max fun x ↦ romWin p (widen r h x a)
  obtain ⟨b, hb, hw⟩ := romWin_to_rankedWin p (bounded_widen r h x ha)
  exact ⟨b, hb, (avg_le hh).trans ((avg_le hx).trans hw)⟩

theorem romChoiceAt_to_rankedWin {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary Qrom.OnlyH, Bounded b (2*q) p.limit ∧
      Choice.romChoiceAt enc p a ≤ romReduction p (2*q) (Qrom.Graph.rankedWin p b) := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_to_rankedWin p enc hinj (Choice.bounded_compile _ _ ha)

end width

theorem rpmWin_to_frozenWin {a : Adversary Qrpm.Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Qrpm.Ports, Bounded b q p.limit ∧
      rpmWin p a ≤ rpmReduction p q (avg (Qrpm.Load.frozenWin p b)) := by
  refine ⟨_, Surrogates.bounded_forget p ha, ?_⟩
  rw [← permutationWin_eq]
  have h := (Qrpm.decouple p ha).trans (add_le_add (root_mono
    (Qrpm.Load.private_le_frozenWin p a)) (Qrpm.loss_le p q))
  exact Curves.le_sq_of_root_le h

theorem rpmChoiceWin_to_frozenWin {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary Qrpm.Ports, Bounded b (2*q) p.limit ∧
      Choice.rpmChoiceWin p a ≤ rpmReduction p (2*q) (avg (Qrpm.Load.frozenWin p b)) := by
  rw [Choice.rpmChoiceWin_eq]
  exact rpmWin_to_frozenWin p (Choice.bounded_compile _ _ ha)

end leanSphincs.QuantumGame.StaticWave
