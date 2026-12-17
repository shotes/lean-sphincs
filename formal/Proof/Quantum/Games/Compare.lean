module

public import Proof.Quantum.Games.Average
public import Proof.Quantum.Hybrid.Graded

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

noncomputable def flag (P : Prop) : ℝ≥0∞ := by
  classical
  exact if P then 1 else 0

@[simp] theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
@[simp] theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hp : P
  · rw [flag_true hp, flag_true (h hp)]
  · rw [flag_false hp]; exact zero_le

namespace Compare

variable {I : Type} {R : I → QReg}

def cls : Port I → Bool | .direct _ => false | .sign _ => true

abbrev Weight (R : I → QReg) := ∀ i : Port I,
  Matrix ((spec R).In i × U) ((spec R).In i × U) ℂ → ℝ≥0∞

noncomputable def changed (A B : Action R) : Weight R
  | .direct i => diagMass {p | A i p.1 ≠ B i p.1}
  | .sign _ => fun _ ↦ 0

noncomputable def differing (R : I → QReg) (h g : Honest) : Weight R
  | .direct _ => fun _ ↦ 0
  | .sign m => fun σ ↦ flag (h.sign m ≠ g.sign m) * ENNReal.ofReal σ.trace.re

noncomputable def total (A : Action R) (h : Honest) (a : Adversary R) (w : Weight R) : ℝ≥0∞ :=
  (runtime A h.sign).totalWeight .instruments w (logged (a h.pk))
    ((SubState.basis (A := U) ()).matrix ⊗ₖ (runtime A h.sign).init.matrix)

noncomputable def event (A : Action R) (h : Honest) (a : Adversary R) (g : Honest) : ℝ≥0∞ :=
  law A h a {o | wins g o}

end Compare
end leanSphincs.QuantumGame
