module

public import Proof.Quantum.Stopped.RecordFresh
public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Stopped.Runtime

@[expose] public section

open Matrix
open scoped Kronecker ENNReal

namespace leanSphincs.QuantumGame.Stopped.Instrument

open _root_.Quantum _root_.Quantum.Sponge

variable {X Z M E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]

abbrev Reg (X Z M E : Type) := (Unit × HwReg X Z M) × E
abbrev Op (X Z M E : Type) := Matrix (Reg X Z M E) (Reg X Z M E) ℂ

def Free (z : Z) (ρ : Op X Z M E) : Prop :=
  (MatrixMap.conj ((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z)).amplify E ρ = ρ

/-- The port exposes `(result, old memory)` internally. Forget the old memory outcome,
not the database or the residual state. There is no measurement on the workspace. -/
noncomputable def read (z : Z) (upd : M → Option X → M) (x : Option X) (ρ : Op X Z M E) :
    Op X Z M E := ∑ m, (MatrixMap.conj (hwReadKraus (.readH z upd) (x,m))).amplify E ρ

theorem next {z z' : Z} (hne : z' ≠ z) (upd : M → Option X → M) (x : Option X)
    {ρ : Op X Z M E} (h : Free z' ρ) : Free z' (read z upd x ρ) := by
  unfold Free read
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ amplify_conj_readH_fresh_ne hne _ _ h

theorem trace_free {z : Z} {ρ : Op X Z M E} (h : Free z ρ) :
    ((((1 : Matrix Unit Unit ℂ) ⊗ₖ freshProj z) ⊗ₖ (1 : Matrix E E ℂ)) * ρ).trace = ρ.trace := by
  let P : Matrix (HwReg X Z M) (HwReg X Z M) ℂ := freshProj z
  have hp : P * P = P := by
    simp only [P, freshProj, diagonal_mul_diagonal]
    congr 1; funext a; split <;> simp
  let Q := ((1 : Matrix Unit Unit ℂ) ⊗ₖ P) ⊗ₖ (1 : Matrix E E ℂ)
  have hq : Q * Q = Q := by
    unfold Q
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hp, Matrix.one_mul, Matrix.one_mul]
  unfold Free at h
  rw [MatrixMap.amplify_conj, MatrixMap.conj_apply] at h
  change Q * ρ * Qᴴ = ρ at h
  change (Q * ρ).trace = ρ.trace
  conv_lhs => rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq, h]

theorem trace_read [Nonempty X] {z : Z} (upd : M → Option X → M) (x : X)
    {ρ : Op X Z M E} (h : Free z ρ) :
    (read z upd (some x) ρ).trace = (Fintype.card X : ℂ)⁻¹ * ρ.trace := by
  have hs : ∑ m : M, freshMemProj (X := X) z m = freshProj z := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [freshMemProj, freshProj, Matrix.sum_apply, ite_and]
    · simp [freshMemProj, freshProj, Matrix.sum_apply, diagonal_apply_ne _ hij]
  unfold read
  rw [trace_sum]
  simp_rw [trace_readH_fresh z upd x _ h]
  rw [← Finset.mul_sum, ← trace_sum, ← Matrix.sum_mul, sum_kronecker_left, sum_kronecker_right,
    hs, trace_free h]

theorem trace_bottom {z : Z} (upd : M → Option X → M) {ρ : Op X Z M E} (h : Free z ρ) :
    (read z upd none ρ).trace = 0 := by
  rw [read, trace_sum]
  exact Finset.sum_eq_zero fun _ _ ↦ trace_readH_none_fresh z upd _ h

noncomputable def weight (ρ : Op X Z M E) : ℝ≥0∞ := ENNReal.ofReal ρ.trace.re

theorem weight_read [Nonempty X] {z : Z} (upd : M → Option X → M) (x : X)
    {ρ : Op X Z M E} (h : Free z ρ) :
    weight (read z upd (some x) ρ) = (Fintype.card X : ℝ≥0∞)⁻¹ * weight ρ := by
  rw [weight, weight, trace_read upd x h, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]

/-- Evaluate a payoff on the stopped transcript using the actual `readH` Kraus maps.
`bottom` is paid on a bottom outcome. Exhaustion pays for the entire rejection log. -/
noncomputable def scan (upd : Z → M → Option X → M) (hit : X → Bool) (bottom : ℝ≥0∞) :
    List Z → Op X Z M E → (List (Z × X) → ℝ≥0∞) → ℝ≥0∞
  | [], ρ, k => weight ρ * k []
  | z :: zs, ρ, k => weight (read z (upd z) none ρ) * bottom + ∑ x,
      let σ := read z (upd z) (some x) ρ
      if hit x then weight σ * k [(z,x)] else scan upd hit bottom zs σ (fun tr ↦ k ((z,x)::tr))

/-- Exact off-record law for any entangled input supported off the whole window. -/
theorem scan_eq [Nonempty X] (upd : Z → M → Option X → M) (hit : X → Bool) (bottom : ℝ≥0∞)
    (ds : List Z) (hd : ds.Nodup) (ρ : Op X Z M E) (hρ : ∀ z ∈ ds, Free z ρ)
    (k : List (Z × X) → ℝ≥0∞) :
    scan upd hit bottom ds ρ k = weight ρ * avg fun f ↦ k (grindR hit f ds) := by
  rw [avg_grindR hit hd]
  induction ds generalizing ρ k with
  | nil => rfl
  | cons z zs ih =>
    have hz := hρ z List.mem_cons_self
    have hn : weight (read z (upd z) none ρ) = 0 := by simp [weight, trace_bottom _ hz]
    rw [scan, hn, zero_mul, zero_add, trLaw, avg, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    split
    · rw [weight_read _ _ hz, mul_comm (Fintype.card X : ℝ≥0∞)⁻¹]
    · have hh : ∀ a ∈ zs, Free a (read z (upd z) (some x) ρ) := fun a ha ↦
        next (by intro he; exact (List.nodup_cons.1 hd).1 (he ▸ ha)) _ _
          (hρ a (List.mem_cons_of_mem _ ha))
      rw [ih (List.nodup_cons.1 hd).2 _ hh, weight_read _ _ hz,
        mul_comm (Fintype.card X : ℝ≥0∞)⁻¹]

end leanSphincs.QuantumGame.Stopped.Instrument
