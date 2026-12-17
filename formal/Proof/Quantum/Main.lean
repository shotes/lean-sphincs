module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Multi.Padding
import Proof.Quantum.Results.ModelBridge
import Proof.Quantum.Results.ParallelQrpm
import Proof.Quantum.Results.MultiQrpm

/-!
# Coherent permutation bounds for the scheme

The model counts only successful runs within the specified budgets. Transport their mass to
one of the two coherent experiments before applying either the polynomial estimate or its
sharper work threshold. The one-key case uses the tighter single-key estimate.
-/

@[expose] public section

namespace leanSphincs.Proof.Quantum

open QuantumGame QuantumEstimates
open scoped ENNReal

private theorem single (p : Spec.Profile) (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Parallel.Adversary P Parallel.RpmC, Parallel.rpmChoiceWinWithin p q p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) 1 P p.limit {.direct} q b := by
  intro n hn hu
  obtain rfl := Nat.le_antisymm hu hn
  intro a
  rw [ModelBridge.advantage_one]
  exact h _

private theorem many (p : Spec.Profile) (P q : ℕ) {b : ℝ≥0∞}
    (h : ∀ a : Multi.Adversary (2^40) P Parallel.CoherentPermutationPorts,
      Multi.rpmChoiceWinWithin p q q p.limit a ≤ b) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme p) (2^40) P p.limit {.direct, .sign} q b := by
  intro n _ hu a
  refine (ModelBridge.advantage_le p p.limit q a).trans ?_
  obtain ⟨padded, he⟩ := Multi.rpmChoiceWinWithin_pad p q q p.limit hu (ModelBridge.translate a)
  exact he.le.trans (h padded)

theorem qrpmUnforgeabilityStandard_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct}) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct}) (q := q) (1 / 2)) := by
  constructor
  · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    exact single .standard P q (parallelRpmChoiceWin_standard_closed P q)
  · intro hq hw
    rw [one_div]
    exact single .standard P q (parallelRpmChoiceWin_depth40_half .standard P q hq hw)

theorem qrpmUnforgeabilityAutomated_proof (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct}) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct}) (q := q) (1 / 2)) := by
  constructor
  · push_cast
    exact single .automated P q (parallelRpmChoiceWin_automated_closed P q)
  · intro hq hw
    rw [one_div]
    exact single .automated P q (parallelRpmChoiceWin_depth40_half .automated P q hq hw)

theorem multiUserQrpmUnforgeabilityStandard_proof (P q : ℕ) (hP : 1 ≤ P) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
      (countingMode := {.direct, .sign}) (q := q)
      (((3_994_101_571 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (countingMode := {.direct, .sign}) (q := q) (1 / 2)) := by
  constructor
  · exact many .standard P q (countedCoherent .standard P q hP)
  · intro hq hw
    exact many .standard P q (countedCoherent_half .standard P q hq hw)

theorem multiUserQrpmUnforgeabilityAutomated_proof (P q : ℕ) (hP : 1 ≤ P) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
      (countingMode := {.direct, .sign}) (q := q)
      (((69_235_372 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12)
    ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (countingMode := {.direct, .sign}) (q := q) (1 / 2)) := by
  constructor
  · apply many .automated P q
    simpa only [Multi.Qrpm.countedBound, Multi.Qrpm.countedCoeff, Stopped.limit, mul_one] using
      countedCoherent .automated P q hP
  · intro hq hw
    exact many .automated P q (countedCoherent_half .automated P q hq hw)

end leanSphincs.Proof.Quantum
