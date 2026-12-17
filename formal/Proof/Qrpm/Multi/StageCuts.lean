module

public import Proof.Qrpm.Multi.Stages
public import Proof.Qrpm.Assembly.FixedSplitBound

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm FixedSplit Paths Spec Private StaticWave StaticWave.Triple QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable [Params] {n : ℕ} (M : Fin n → Mat) (y : Fin n → Round → X)
  (π : Equiv.Perm (X × Z)) {S : Type} [Fintype S] [DecidableEq S] {C : QReg}
  (V : SubState (C × HwReg X Z S) → ℝ≥0∞) (ρ : SubState (C × HwReg X Z S))

private theorem ecut_same {E E' : Set (HwReg X Z S)} [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ E')] (h : E = E') :
    Sector.ecut E ρ = Sector.ecut E' ρ := by
  subst h
  congr 1

/-- Sector sums at each stage have only one nonempty table. The values chosen outside
its registry are invisible even for the contact residual. -/
theorem stage_sum_one :
    (∑' t : RegTab (stageB1 M y),
      V (Sector.ecut (secSet3 S (stageB1 M y) (extend3 (stageB1 M y) t)) ρ)) =
    ∑' a, V (Sector.ecut (secSet3 S (stageB1 M y) (stageTri1 M y a)) ρ) := by
  rw [tsum_regTab_k]
  refine tsum_congr fun a ↦ ?_
  have he := secSet3_congr S (B := stageB1 M y)
    (t := extend3 (stageB1 M y) (nilFn,a,nilFn)) (t' := stageTri1 M y a)
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ _ ↦ rfl)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  exact congrArg V (ecut_same ρ he)

theorem stage_sum_two (a : ↥(stageR₁ M y) → Z) :
    (∑' t : RegTab (stageB2 M y π a),
      V (Sector.ecut (secSet3 S (stageB2 M y π a) (extend3 (stageB2 M y π a) t)) ρ)) =
    ∑' b, V (Sector.ecut (secSet3 S (stageB2 M y π a) (stageTri2 M y π a b)) ρ) := by
  rw [tsum_regTab_k']
  refine tsum_congr fun b ↦ ?_
  have he := secSet3_congr S (B := stageB2 M y π a)
    (t := extend3 (stageB2 M y π a) (nilFn,nilFn,b)) (t' := stageTri2 M y π a b)
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ _ ↦ rfl)
  exact congrArg V (ecut_same ρ he)

theorem stage_sum_three (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) :
    (∑' t : RegTab (stageB3 M y π a b),
      V (Sector.ecut (secSet3 S (stageB3 M y π a b) (extend3 (stageB3 M y π a b) t)) ρ)) =
    ∑' c, V (Sector.ecut (secSet3 S (stageB3 M y π a b) (stageTri3 M y π a b c)) ρ) := by
  rw [tsum_regTab_h]
  refine tsum_congr fun c ↦ ?_
  have he := secSet3_congr S (B := stageB3 M y π a b)
    (t := extend3 (stageB3 M y π a b) (c,nilFn,nilFn)) (t' := stageTri3 M y π a b c)
    (fun _ _ ↦ rfl) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  exact congrArg V (ecut_same ρ he)

/-- The first two cuts are a *single* sector of the joint registry, without any `h` rows. -/
theorem cut_first_two (a : ↥(stageR₁ M y) → Z) (b : ↥(stageR₂ M y π a) → Z) :
    Sector.ecut (secSet3 S (stageB2 M y π a) (stageTri2 M y π a b))
      (Sector.ecut (secSet3 S (stageB1 M y) (stageTri1 M y a)) ρ) =
    Sector.ecut (secSet3 S (∅, stageR₁ M y, stageR₂ M y π a)
      (0, kOfJ M y a, kOf'J M y π a b)) ρ := by
  refine ecut_ecut _ _ _ ?_ ρ
  intro s
  simp only [secSet3, SecEvent3, stageTri1, stageTri2, Set.mem_ofPred_eq,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, and_true]
  exact and_comm

end leanSphincs.QuantumGame.Multi.Qrpm
