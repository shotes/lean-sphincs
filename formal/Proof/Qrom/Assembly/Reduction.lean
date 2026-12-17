module

public import Proof.Qrom.Decouple
public import Proof.Quantum.StaticWave.Experiment
public import Proof.Quantum.StaticWave.WindowsQrom
public import Proof.Quantum.Games.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open Spec Private StaticWave Compare QuantumBridge _root_.Quantum.Qrom Width
open scoped ENNReal

/-- This game has one public XOR port. All private starts are shared across
repetitions, and the public key includes the standard surrogate targets. -/
noncomputable def stoppedWin (p : Profile) (b : Adversary OnlyH) : ℝ≥0∞ :=
  avg fun H : Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
    announced p (publicH H) P T (unitaryOracle (hAct H)) b

variable (p : Profile) {q : ℕ}

theorem private_le_stopped (b : Adversary OnlyH) :
    privateWin p b ≤ stoppedWin p (Surrogates.forget p b) + windowLoss p := by
  unfold stoppedWin
  simp only [announced_forget]
  exact qrom_privateWin_le_scan p b

private theorem witness {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) :
    ∃ x, avg f ≤ f x := by
  obtain ⟨x, h⟩ := Finite.exists_max f
  exact ⟨x, avg_le h⟩

/-- Extract a single bounded adversary without a query split between `H` and `X`.
The values frozen here are the auxiliary tables, never the public `H` table. -/
theorem romWin_to_stopped {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romWin p a ≤
      ((stoppedWin p b + windowLoss p) ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128) ^ 2 := by
  obtain ⟨x, hx⟩ := witness fun x ↦ privateWin p ((hideX x).compile a)
  refine ⟨_, Surrogates.bounded_forget p (bounded_hideX x ha), ?_⟩
  have h := (decouple p ha).trans (add_le_add (root_mono
    (hx.trans (private_le_stopped p _))) le_rfl)
  exact square_of_root.symm.le.trans (pow_le_pow_left' h 2)

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})
include hinj

theorem romAt_to_stopped {a : Adversary (romReg D)} (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b q p.limit ∧ romAt enc p a ≤
      ((stoppedWin p b + windowLoss p) ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128) ^ 2 := by
  obtain ⟨r, hr⟩ := exists_route enc hinj
  rw [romAt_eq_widen enc r hr]
  obtain ⟨h, hh⟩ := witness fun h ↦ avg fun x ↦ romWin p (widen r h x a)
  obtain ⟨x, hx⟩ := witness fun x ↦ romWin p (widen r h x a)
  obtain ⟨b, hb, hw⟩ := romWin_to_stopped p (bounded_widen r h x ha)
  exact ⟨b, hb, hh.trans (hx.trans hw)⟩

theorem romChoiceAt_to_stopped {a : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary OnlyH, Bounded b (2*q) p.limit ∧ Choice.romChoiceAt enc p a ≤
      ((stoppedWin p b + windowLoss p) ^ (2⁻¹ : ℝ) + 4 * ((2*q : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ 2 := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact romAt_to_stopped p enc hinj ((Choice.compiler _ _).bounded ha)

end leanSphincs.QuantumGame.Qrom
