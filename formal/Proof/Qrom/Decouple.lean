module

public import Proof.Qrom.Material
public import Proof.Quantum.Private.Agreement
public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Wide

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom

open Spec Private Compare QuantumBridge _root_.Quantum.Qrom
open scoped ENNReal

variable (p : Profile) {q s : ℕ} {a : Adversary Ports}

/-- The decoded PRF key remains an input to the honest signer, not to the adversary. -/
theorem shake (ha : Bounded a q s) :
    romWin p a ^ (2⁻¹ : ℝ) ≤ middleWin p a ^ (2⁻¹ : ℝ) + hop q := by
  rw [middleWin_eq]
  simp only [romWin, romAt, hashScheme_eq]
  refine avg_shift _ _ _ fun H ↦ ?_
  exact hidden (romAct H) (fun k X ↦ honest p k (romHashes address H X))
    (fun v _ ↦ extracted p v H) (fillX p) ha (avg_fillX p)
    (fun k v X ↦ (matchX p k v H X).honest_eq) (fun v X ↦ avg_changed_fillX p v H X)

/-- H_msg and all other hash calls outside PRF_msg still use the public H. -/
theorem prf (ha : Bounded a q s) :
    middleWin p a ^ (2⁻¹ : ℝ) ≤ idealWin p a ^ (2⁻¹ : ℝ) + hop q := by
  refine avg_shift _ _ _ fun X ↦ avg_shift _ _ _ fun P ↦ avg_shift _ _ _ fun T ↦ ?_
  let W := fun H R ↦ win (romAct H X) (detached p (publicH H) P T R) a
  have e : (avg fun H ↦ avg fun w ↦ W H (Rof w)) = avg fun H ↦ avg (W H) :=
    avg_congr fun H ↦ avg_bases (W H)
  refine le_trans ?_ (le_of_eq (congrArg (fun z ↦ z ^ (2⁻¹ : ℝ) + hop q) e))
  exact hidden (fun H ↦ romAct H X) (fun k H ↦ middle p (publicH H) P k T)
    (fun w H ↦ detached p (publicH H) P T (Rof w)) (fillH P) ha (avg_fillH P)
    (fun k w H ↦ (middle_masked p P k w H T).trans (matchH p P k w H T).honest_eq)
    (fun w H ↦ avg_changed_fillH P w H X)

theorem decouple (ha : Bounded a q s) :
    romWin p a ^ (2⁻¹ : ℝ) ≤
      (avg fun X ↦ privateWin p ((hideX X).compile a)) ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128 := by
  rw [← idealWin_eq]
  refine (shake p ha).trans ((add_le_add_left (prf p ha) _).trans_eq ?_)
  rw [hop_eq, add_assoc, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← add_mul]
  norm_num

variable {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
  (hinj : Set.InjOn enc {m | m.length ≤ 842})

include hinj in
theorem decouple_at {ε : ℝ≥0∞} (inner : ∀ b, Bounded b q s → privateWin p b ≤ ε)
    {b : Adversary (romReg D)} (hb : Bounded b q s) :
    romAt enc p b ≤ (ε ^ (2⁻¹ : ℝ) + 4 * q / 2 ^ 128) ^ 2 := by
  refine romAt_le enc hinj (fun c hc ↦ ?_) hb
  have h := (decouple p hc).trans (add_le_add (root_mono
    (avg_le fun X ↦ inner _ (bounded_hideX X hc))) le_rfl)
  exact square_of_root.symm.le.trans (pow_le_pow_left' h 2)

include hinj in
theorem decouple_choice {ε : ℝ≥0∞} (inner : ∀ b, Bounded b (2*q) s → privateWin p b ≤ ε)
    {b : Adversary (fun _ : Unit ↦ Choice.romChoiceReg D)} (hb : Bounded b q s) :
    Choice.romChoiceAt enc p b ≤ (ε ^ (2⁻¹ : ℝ) + 4 * ((2*q : ℕ) : ℝ≥0∞) / 2 ^ 128) ^ 2 := by
  rw [Choice.romChoiceAt_eq enc (enc [])]
  exact decouple_at p enc hinj inner ((Choice.compiler _ _).bounded hb)

end leanSphincs.QuantumGame.Qrom
