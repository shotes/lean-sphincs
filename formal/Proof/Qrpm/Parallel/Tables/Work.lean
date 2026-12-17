module

public import Proof.Qrpm.Parallel.Tables.GridStandard
public import Proof.Qrpm.Parallel.Tables.GridAutomated
public import Proof.Qrpm.Parallel.Tables.Boundary

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

theorem slots_mul (m : Mode) (P q : ℕ) : slots m P * q = slots m (P*q) := by
  cases m
  · rfl
  · exact Nat.mul_assoc 2 P q

theorem slots_mono (m : Mode) {P P' : ℕ} (h : P ≤ P') : slots m P ≤ slots m P' := by
  cases m
  · exact h
  · exact Nat.mul_le_mul_left 2 h

theorem grid (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) :
    curve p (slots m (width j)) (depth i) ≤ upper p m i j := by
  have h : gridTest p m i j = true := by
    cases p
    · exact grid_valid_standard m i j
    · exact grid_valid_automated m i j
  simp only [gridTest, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold upper curve
  rcases h with h | h
  · rw [h]; simp [Certificate.dyad]
  · exact min_le_of_right_le (raw_le h)

/-- Monotonicity in work and depth turns the grid into rectangles. -/
theorem curve_grid (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ width j) (hq : q ≤ depth i) : curve p (slots m P) q ≤ upper p m i j :=
  (curve_mono p (Nat.mul_le_mul (slots_mono m hw) hq) hq).trans (grid p m i j)

/-- Work and depth suffice separately, also for widths beyond the listed last width. -/
theorem work_half (p : Profile) (m : Mode) (i : Fin 6) {P q : ℕ}
    (hq : q ≤ depth i) (hw : P*q ≤ work p m i) : curve p (slots m P) q ≤ 2⁻¹ := by
  have h : slots m P * q ≤ slots m (lastWidth p m i) * depth i := by
    rw [slots_mul, slots_mul]
    exact slots_mono m hw
  exact min_le_of_right_le ((raw_mono p h hq).trans (width_boundary p m i).1)

theorem depth40_half_direct (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P*q ≤ if p = .standard then 2^109 else 2^108) :
    curve p P q ≤ 2⁻¹ :=
  work_half p .direct 2 hq (hw.trans (by cases p <;> decide +kernel))

theorem depth40_half_coherent (p : Profile) {P q : ℕ}
    (hq : q ≤ 2^40) (hw : P*q ≤ if p = .standard then 2^108 else 2^107) :
    curve p (2*P) q ≤ 2⁻¹ :=
  work_half p .coherent 2 hq (hw.trans (by cases p <;> decide +kernel))

/-! ### The supplemental row at depth `depth72` -/

theorem grid72 (p : Profile) (m : Mode) (j : Fin 7) :
    curve p (slots m (width j)) depth72 ≤ upper72 p m j := by
  have h : gridTest72 p m j = true := by
    cases p
    · exact grid72_valid_standard m j
    · exact grid72_valid_automated m j
  simp only [gridTest72, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold upper72 curve
  rcases h with h | h
  · rw [h]; simp [Certificate.dyad]
  · exact min_le_of_right_le (raw_le h)

theorem curve_grid72 (p : Profile) (m : Mode) (j : Fin 7) {P q : ℕ}
    (hw : P ≤ width j) (hq : q ≤ depth72) : curve p (slots m P) q ≤ upper72 p m j :=
  (curve_mono p (Nat.mul_le_mul (slots_mono m hw) hq) hq).trans (grid72 p m j)

theorem work_half72 (p : Profile) (m : Mode) {P q : ℕ}
    (hq : q ≤ depth72) (hw : P*q ≤ work72 p m) : curve p (slots m P) q ≤ 2⁻¹ := by
  have h : slots m P * q ≤ slots m (lastWidth72 p m) * depth72 := by
    rw [slots_mul, slots_mul]
    exact slots_mono m hw
  exact min_le_of_right_le ((raw_mono p h hq).trans (width_boundary72 p m).1)

end leanSphincs.QuantumGame.Parallel.Qrpm
