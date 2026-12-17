module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Runtime

@[expose] public section

/-!
# One layer of `P` framed scalar calls on a shared table register

The register of a layer is `Lane P A Y E × S`: `P` query wires `(a j, y j) : A × Y`, an arbitrary
spectator `E`, and one shared table register `S` (for the hardwired runtime, the three compressed
databases with the hardwired cells and the memory). A scalar port of the form

`portOp C read = (1 ⊗ C) · T_read · (1 ⊗ C)`

(`T_read` the table oracle `|a, y, s⟩ ↦ |a, y + read s a, s⟩`, `C` an involution of `S`; the
hardwired ports `hwPort` are of this form with `C = compressReg`) is applied on wire `j` with the
other wires and `E` in the frame (`wireOp j`, through `Equiv.piSplitAt`).

* `wireOp_portOp`: the framed call on wire `j` is `C̃ · S_j · C̃` with `C̃ = 1 ⊗ C` on the whole
  register and `S_j` the permutation adding `read s (a j)` to `y j` only.
* `serialOp_portOp`: the calls on wires `0, …, k-1`, in this order, are `C̃ · S_{<k} · C̃`; for
  `k = P` this is `layerOp C (allRead read)`, one translation of every wire by the lookup of its own
  address in the **same** table (`serialOp_portOp_full`). No assumption on the addresses: equal
  addresses read the same value into different response wires.

Diagonal projectors and the support relation `Keeps` are the tools of the later block arguments.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.Parallel

open Quantum

/-! ## Diagonal projectors and kept labels -/

section diag

open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The diagonal projector on the basis states satisfying `p`. -/
noncomputable def ind (p : Ω → Prop) : Matrix Ω Ω ℂ :=
  diagonal fun ω ↦ if p ω then 1 else 0

theorem ind_apply (p : Ω → Prop) (ω' ω : Ω) :
    ind p ω' ω = if ω' = ω ∧ p ω then 1 else 0 := by
  classical
  by_cases h : ω' = ω
  · subst h
    by_cases hp : p ω' <;> simp [ind, hp]
  · simp [ind, h]

theorem ind_mul_ind (p q : Ω → Prop) : ind p * ind q = ind fun ω ↦ p ω ∧ q ω := by
  classical
  simp only [ind, diagonal_mul_diagonal]
  congr 1
  funext ω
  by_cases hp : p ω <;> by_cases hq : q ω <;> simp [hp, hq]

theorem ind_mul_self (p : Ω → Prop) : ind p * ind p = ind p := by
  rw [ind_mul_ind]
  simp only [and_self]

theorem conjTranspose_ind (p : Ω → Prop) : (ind p)ᴴ = ind p := by
  classical
  rw [ind, diagonal_conjTranspose]
  congr 1
  funext ω
  by_cases hp : p ω <;> simp [hp]

theorem one_sub_ind (p : Ω → Prop) : 1 - ind p = ind fun ω ↦ ¬ p ω := by
  classical
  ext ω' ω
  by_cases h : ω' = ω
  · subst h
    by_cases hp : p ω' <;> simp [ind_apply, hp]
  · simp [ind_apply, h]

theorem ind_congr {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : ind p = ind q := by
  rw [show p = q from funext fun ω ↦ propext (h ω)]

theorem ind_true : ind (fun _ : Ω ↦ True) = 1 := by
  classical
  simp [ind]

theorem ind_false : ind (fun _ : Ω ↦ False) = 0 := by
  classical
  simp [ind]

/-- The entries of `M` that can be nonzero keep the value of `f`. -/
def Keeps {β : Type*} (M : Matrix Ω Ω ℂ) (f : Ω → β) : Prop :=
  ∀ ω ω', M ω' ω ≠ 0 → f ω' = f ω

theorem keeps_mul {β : Type*} {M N : Matrix Ω Ω ℂ} {f : Ω → β} (hM : Keeps M f)
    (hN : Keeps N f) : Keeps (M * N) f := by
  intro ω ω' h
  obtain ⟨ω'', -, h''⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hM ω'' ω' (left_ne_zero_of_mul h'')).trans (hN ω ω'' (right_ne_zero_of_mul h''))

theorem keeps_one {β : Type*} (f : Ω → β) : Keeps (1 : Matrix Ω Ω ℂ) f := by
  intro ω ω' h
  by_contra hne
  exact h (by rw [Matrix.one_apply, ite_eq_right]; rintro rfl; exact hne rfl)

theorem keeps_ind {β : Type*} (p : Ω → Prop) (f : Ω → β) : Keeps (ind p) f := by
  intro ω ω' h
  rw [ind_apply] at h
  split_ifs at h with hω
  · rw [hω.1]
  · exact absurd rfl h

theorem keeps_add {β : Type*} {M N : Matrix Ω Ω ℂ} {f : Ω → β} (hM : Keeps M f)
    (hN : Keeps N f) : Keeps (M + N) f := by
  intro ω ω' h
  rw [Matrix.add_apply] at h
  by_cases hm : M ω' ω = 0
  · rw [hm, zero_add] at h
    exact hN ω ω' h
  · exact hM ω ω' hm

theorem keeps_of_keeps {β γ : Type*} {M : Matrix Ω Ω ℂ} {f : Ω → β} (g : β → γ)
    (hM : Keeps M f) : Keeps M (g ∘ f) := fun ω ω' h ↦ congrArg g (hM ω ω' h)

/-- A projector on a kept predicate commutes with the matrix. -/
theorem commute_ind_of_keeps {M : Matrix Ω Ω ℂ} {p : Ω → Prop}
    (h : ∀ ω ω', M ω' ω ≠ 0 → (p ω' ↔ p ω)) : Commute (ind p) M := by
  classical
  ext ω' ω
  simp only [ind, diagonal_mul, mul_diagonal]
  by_cases hM : M ω' ω = 0
  · simp [hM]
  · by_cases hp : p ω
    · have hp' : p ω' := (h ω ω' hM).mpr hp
      simp [hp, hp']
    · have hp' : ¬ p ω' := fun h' ↦ hp ((h ω ω' hM).mp h')
      simp [hp, hp']

theorem commute_ind_ind (p q : Ω → Prop) : Commute (ind p) (ind q) := by
  rw [Commute, SemiconjBy, ind_mul_ind, ind_mul_ind]
  exact ind_congr fun _ ↦ and_comm

theorem re_diag_nonneg {X : Matrix Ω Ω ℂ} (hX : X.PosSemidef) (ω : Ω) : 0 ≤ (X ω ω).re :=
  (Complex.nonneg_iff.mp hX.diag_nonneg).1

/-- The real trace of a projector times an operator: the diagonal of the operator on the
projector. -/
theorem re_trace_ind_mul (p : Ω → Prop) (X : Matrix Ω Ω ℂ) :
    (ind p * X).trace.re = ∑ ω, if p ω then (X ω ω).re else 0 := by
  classical
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hp : p ω <;> simp [ind, diagonal_mul, hp]

theorem re_trace_ind_mul_le {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) {X : Matrix Ω Ω ℂ}
    (hX : X.PosSemidef) : (ind p * X).trace.re ≤ (ind q * X).trace.re := by
  rw [re_trace_ind_mul, re_trace_ind_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hp : p ω
  · simp [hp, h ω hp]
  · by_cases hq : q ω
    · simp only [hp, hq, ↓reduceIte]
      exact re_diag_nonneg hX ω
    · simp [hp, hq]

theorem re_trace_ind_mul_le_trace (p : Ω → Prop) {X : Matrix Ω Ω ℂ} (hX : X.PosSemidef) :
    (ind p * X).trace.re ≤ X.trace.re := by
  have h := re_trace_ind_mul_le (p := p) (q := fun _ ↦ True) (fun _ _ ↦ trivial) hX
  rwa [ind_true, Matrix.one_mul] at h

/-- **Union bound for diagonal projectors.** -/
theorem re_trace_ind_mul_le_sum {ι : Type} [Fintype ι] {p q : Ω → Prop} {r : ι → Ω → Prop}
    (h : ∀ ω, p ω → q ω ∨ ∃ i, r i ω) {X : Matrix Ω Ω ℂ} (hX : X.PosSemidef) :
    (ind p * X).trace.re ≤ (ind q * X).trace.re + ∑ i, (ind (r i) * X).trace.re := by
  classical
  simp only [re_trace_ind_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have h0 := re_diag_nonneg hX ω
  have hs : 0 ≤ ∑ i, (if r i ω then (X ω ω).re else 0) :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp [h0]
  by_cases hp : p ω
  · rcases h ω hp with hq | ⟨i, hi⟩
    · simp only [hp, hq, ↓reduceIte]
      linarith
    · have : (X ω ω).re ≤ ∑ i, (if r i ω then (X ω ω).re else 0) :=
        (show (X ω ω).re = if r i ω then (X ω ω).re else 0 by simp [hi]).le.trans
          (Finset.single_le_sum (f := fun i ↦ if r i ω then (X ω ω).re else 0)
            (fun i _ ↦ by split_ifs <;> simp [h0]) (Finset.mem_univ i))
      simp only [hp, ↓reduceIte]
      split_ifs <;> linarith
  · simp only [hp, ↓reduceIte]
    split_ifs <;> linarith

/-- The trace against a projector is unchanged by a unitary that commutes with it, applied after
the operator being traced. -/
theorem trace_mul_conj_mul_of_commute {D L W : Matrix Ω Ω ℂ} (hD : Commute D L)
    (hL : Lᴴ * L = 1) (τ : Matrix Ω Ω ℂ) :
    (D * MatrixMap.conj (L * W) τ).trace = (D * MatrixMap.conj W τ).trace := by
  simp only [MatrixMap.conj_apply, conjTranspose_mul]
  calc (D * (L * W * τ * (Wᴴ * Lᴴ))).trace
      = (D * L * (W * τ * Wᴴ) * Lᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (L * (D * (W * τ * Wᴴ)) * Lᴴ).trace := by rw [hD.eq, Matrix.mul_assoc L D]
    _ = (Lᴴ * L * (D * (W * τ * Wᴴ))).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (D * (W * τ * Wᴴ)).trace := by rw [hL, Matrix.one_mul]

/-- For a projector `B`, `tr (B X) = tr (conj B X)`. -/
theorem trace_ind_mul_eq_conj (p : Ω → Prop) (X : Matrix Ω Ω ℂ) :
    (ind p * X).trace = (MatrixMap.conj (ind p) X).trace := by
  rw [MatrixMap.conj_apply, conjTranspose_ind, Matrix.trace_mul_comm (ind p * X),
    ← Matrix.mul_assoc, ind_mul_self]

end diag

/-! ## The layer register -/

/-- The program side of a layer: `P` query wires and a spectator. -/
abbrev Lane (P : ℕ) (A Y E : Type) := (Fin P → A × Y) × E

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

/-- The addresses of the wires. -/
def addr (x : Lane P A Y E) : Fin P → A := fun k ↦ (x.1 k).1

/-! ## Translations of the responses -/

section shift

variable [AddCommGroup Y]

/-- Add `c (addresses) s k` to the response of wire `k`; addresses, spectator and table are
kept. -/
def shiftFun (c : (Fin P → A) → S → Fin P → Y) (ω : Lane P A Y E × S) : Lane P A Y E × S :=
  (((fun k ↦ ((ω.1.1 k).1, (ω.1.1 k).2 + c (addr ω.1) ω.2 k)), ω.1.2), ω.2)

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S] in
@[simp]
theorem addr_shiftFun (c : (Fin P → A) → S → Fin P → Y) (ω : Lane P A Y E × S) :
    addr (shiftFun c ω).1 = addr ω.1 :=
  rfl

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S] in
theorem shiftFun_shiftFun (c c' : (Fin P → A) → S → Fin P → Y) (ω : Lane P A Y E × S) :
    shiftFun c (shiftFun c' ω) = shiftFun (c' + c) ω := by
  simp only [shiftFun, Pi.add_apply, add_assoc]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S] in
theorem shiftFun_zero (ω : Lane P A Y E × S) : shiftFun (E := E) (0 : (Fin P → A) → S → Fin P → Y) ω = ω := by
  simp [shiftFun]

/-- The translation as a permutation. -/
def shift (c : (Fin P → A) → S → Fin P → Y) : Equiv.Perm (Lane P A Y E × S) where
  toFun := shiftFun c
  invFun := shiftFun (-c)
  left_inv ω := by rw [shiftFun_shiftFun, add_neg_cancel, shiftFun_zero]
  right_inv ω := by rw [shiftFun_shiftFun, neg_add_cancel, shiftFun_zero]

/-- The permutation matrix of a translation. -/
def shiftOp (c : (Fin P → A) → S → Fin P → Y) :
    Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  basisMatrix (shiftFun c)

theorem shiftOp_mul (c c' : (Fin P → A) → S → Fin P → Y) :
    shiftOp (E := E) c * shiftOp c' = shiftOp (c' + c) := by
  rw [shiftOp, shiftOp, ← basisMatrix_comp, shiftOp]
  congr 1
  funext ω
  exact shiftFun_shiftFun c c' ω

theorem shiftOp_zero : shiftOp (E := E) (0 : (Fin P → A) → S → Fin P → Y) = 1 := by
  rw [shiftOp, show shiftFun (E := E) (0 : (Fin P → A) → S → Fin P → Y) = id from
    funext shiftFun_zero, basisMatrix_id]

theorem conjTranspose_shiftOp (c : (Fin P → A) → S → Fin P → Y) :
    (shiftOp (E := E) c)ᴴ = shiftOp (-c) := by
  have h := conjTranspose_basisMatrix_equiv (shift (E := E) c)
  exact h

/-! ## The shared-table operator -/

/-- The involution of the table register, on the whole layer. -/
def liftC (C : Matrix S S ℂ) : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  (1 : Matrix (Lane P A Y E) (Lane P A Y E) ℂ) ⊗ₖ C

theorem liftC_mul_self {C : Matrix S S ℂ} (hC : C * C = 1) :
    liftC (P := P) (A := A) (Y := Y) (E := E) C * liftC C = 1 := by
  rw [liftC, ← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one]

theorem conjTranspose_liftC {C : Matrix S S ℂ} (hC : Cᴴ = C) :
    (liftC (P := P) (A := A) (Y := Y) (E := E) C)ᴴ = liftC C := by
  rw [liftC, conjTranspose_kronecker, conjTranspose_one, hC]

/-- Any function of the program side is kept by the table involution. -/
theorem keeps_liftC {β : Type*} (C : Matrix S S ℂ) (f : Lane P A Y E → β) :
    Keeps (liftC (P := P) (A := A) (Y := Y) (E := E) C) fun ω ↦ f ω.1 := by
  intro ω ω' h
  rw [liftC, kroneckerMap_apply, Matrix.one_apply] at h
  split_ifs at h with he
  · exact congrArg f he
  · exact absurd (zero_mul _) h

/-- **The layer operator** `C̃ · S_c · C̃`. -/
def layerOp (C : Matrix S S ℂ) (c : (Fin P → A) → S → Fin P → Y) :
    Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  liftC C * shiftOp c * liftC C

theorem layerOp_mul {C : Matrix S S ℂ} (hC : C * C = 1) (c c' : (Fin P → A) → S → Fin P → Y) :
    layerOp (E := E) C c * layerOp C c' = layerOp C (c' + c) := by
  rw [layerOp, layerOp, layerOp, ← shiftOp_mul]
  calc liftC C * shiftOp c * liftC C * (liftC C * shiftOp c' * liftC C)
      = liftC C * shiftOp c * (liftC C * liftC C) * shiftOp c' * liftC C := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [liftC_mul_self hC, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem layerOp_zero {C : Matrix S S ℂ} (hC : C * C = 1) :
    layerOp (E := E) C (0 : (Fin P → A) → S → Fin P → Y) = 1 := by
  rw [layerOp, shiftOp_zero, Matrix.mul_one, liftC_mul_self hC]

theorem layerOp_comm {C : Matrix S S ℂ} (hC : C * C = 1) (c c' : (Fin P → A) → S → Fin P → Y) :
    Commute (layerOp (E := E) C c) (layerOp C c') := by
  rw [Commute, SemiconjBy, layerOp_mul hC, layerOp_mul hC, add_comm]

theorem conjTranspose_layerOp {C : Matrix S S ℂ} (hCh : Cᴴ = C)
    (c : (Fin P → A) → S → Fin P → Y) :
    (layerOp (E := E) C c)ᴴ = layerOp C (-c) := by
  rw [layerOp, layerOp, conjTranspose_mul, conjTranspose_mul, conjTranspose_liftC hCh,
    conjTranspose_shiftOp, Matrix.mul_assoc]

theorem conjTranspose_layerOp_mul_self {C : Matrix S S ℂ} (hC : C * C = 1) (hCh : Cᴴ = C)
    (c : (Fin P → A) → S → Fin P → Y) :
    (layerOp (E := E) C c)ᴴ * layerOp C c = 1 := by
  rw [conjTranspose_layerOp hCh, layerOp_mul hC, add_neg_cancel, layerOp_zero hC]

theorem layerOp_mul_conjTranspose_self {C : Matrix S S ℂ} (hC : C * C = 1) (hCh : Cᴴ = C)
    (c : (Fin P → A) → S → Fin P → Y) :
    layerOp (E := E) C c * (layerOp C c)ᴴ = 1 := by
  rw [conjTranspose_layerOp hCh, layerOp_mul hC, neg_add_cancel, layerOp_zero hC]

end shift

/-! ## A call on one wire -/

/-- Wire `j` in the query position next to the table, the other wires and the spectator in the
frame (`Equiv.piSplitAt`). -/
def wireEquiv (j : Fin P) :
    Lane P A Y E × S ≃ ((A × Y) × S) × (({k : Fin P // k ≠ j} → A × Y) × E) :=
  (((Equiv.piSplitAt j fun _ ↦ A × Y).prodCongr (Equiv.refl E)).prodCongr (Equiv.refl S)).trans
    { toFun := fun x ↦ ((x.1.1.1, x.2), (x.1.1.2, x.1.2))
      invFun := fun t ↦ (((t.1.1, t.2.1), t.2.2), t.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  [Fintype S] [DecidableEq S] in
@[simp]
theorem wireEquiv_apply (j : Fin P) (ω : Lane P A Y E × S) :
    wireEquiv j ω = ((ω.1.1 j, ω.2), (fun k ↦ ω.1.1 k.1, ω.1.2)) :=
  rfl

/-- **A scalar call on wire `j`**, framed by the other wires and the spectator. -/
def wireOp (j : Fin P) (U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) :
    Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  (U ⊗ₖ (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)).submatrix (wireEquiv j)
    (wireEquiv j)

omit [Fintype A] [Fintype Y] [Fintype E] [Fintype S] in
theorem wireOp_apply (j : Fin P) (U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ)
    (ω' ω : Lane P A Y E × S) :
    wireOp j U ω' ω = if ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k then
      U (ω'.1.1 j, ω'.2) (ω.1.1 j, ω.2) else 0 := by
  simp only [wireOp, submatrix_apply, wireEquiv_apply, kroneckerMap_apply, Matrix.one_apply]
  have h : ((fun k : {k : Fin P // k ≠ j} ↦ ω'.1.1 k.1, ω'.1.2) =
      (fun k : {k : Fin P // k ≠ j} ↦ ω.1.1 k.1, ω.1.2)) ↔
      (ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k) := by
    rw [Prod.mk.injEq, funext_iff, and_comm]
    exact and_congr_right fun _ ↦ ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc, mul_one]
  · rw [ite_eq_right (mt h.mp hc), ite_eq_right hc, mul_zero]

theorem wireOp_mul (j : Fin P) (U U' : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) :
    wireOp (E := E) j (U * U') = wireOp j U * wireOp j U' := by
  rw [wireOp, wireOp, wireOp, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem wireOp_one (j : Fin P) :
    wireOp (E := E) j (1 : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) = 1 := by
  rw [wireOp, one_kronecker_one, submatrix_one_equiv]

theorem conjTranspose_wireOp (j : Fin P) (U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) :
    (wireOp (E := E) j U)ᴴ = wireOp j Uᴴ := by
  rw [wireOp, wireOp, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

/-- **Bridge to an arbitrary framing.** If an equivalence `e` brings wire `j` and the table to the
query position and its frame records exactly the other wires and the spectator, the framed call
through `e` is `wireOp j`. -/
theorem submatrix_kronecker_one_eq_wireOp {R : Type} [Fintype R] [DecidableEq R] (j : Fin P)
    (U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) (e : Lane P A Y E × S ≃ ((A × Y) × S) × R)
    (he₁ : ∀ ω, (e ω).1 = (ω.1.1 j, ω.2))
    (he₂ : ∀ ω ω', (e ω').2 = (e ω).2 ↔ (ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k)) :
    (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e = wireOp j U := by
  ext ω' ω
  rw [wireOp_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, he₁, he₁]
  by_cases hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k
  · rw [ite_eq_left ((he₂ ω ω').mpr hc), ite_eq_left hc, mul_one]
  · rw [ite_eq_right (mt (he₂ ω ω').mp hc), ite_eq_right hc, mul_zero]

/-! ## The ports `(1 ⊗ C) T (1 ⊗ C)` -/

section port

variable [AddCommGroup Y]

/-- A scalar port: the table oracle of `read` conjugated by the involution `C` of the table
register. `hwPort read = portOp compressReg read` by definition. -/
def portOp (C : Matrix S S ℂ) (read : S → A → Y) : Matrix ((A × Y) × S) ((A × Y) × S) ℂ :=
  ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ C) * tableOracle read *
    ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ C)

/-- The lookup of the address of wire `j` added to its response only. -/
def single (read : S → A → Y) (j : Fin P) : (Fin P → A) → S → Fin P → Y :=
  fun a s k ↦ if k = j then read s (a j) else 0

/-- Every wire reads its own address. -/
def allRead (read : S → A → Y) : (Fin P → A) → S → Fin P → Y :=
  fun a s k ↦ read s (a k)

theorem wireOp_one_kronecker (j : Fin P) (C : Matrix S S ℂ) :
    wireOp (E := E) j ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ C) = liftC C := by
  ext ω' ω
  rw [wireOp_apply, liftC, kroneckerMap_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.one_apply]
  by_cases he : ω'.1 = ω.1
  · have hj : ω'.1.1 j = ω.1.1 j := by rw [he]
    have hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k :=
      ⟨by rw [he], fun k _ ↦ by rw [he]⟩
    rw [ite_eq_left hc, ite_eq_left hj, ite_eq_left he]
  · rw [ite_eq_right he, zero_mul]
    split_ifs with hc hj
    · exfalso
      refine he (Prod.ext (funext fun k ↦ ?_) hc.1)
      by_cases hk : k = j
      · subst hk
        exact hj
      · exact hc.2 k hk
    · exact zero_mul _
    · rfl

theorem wireOp_tableOracle (j : Fin P) (read : S → A → Y) :
    wireOp (E := E) j (tableOracle read) = shiftOp (single read j) := by
  ext ω' ω
  rw [wireOp_apply, shiftOp, basisMatrix_apply, tableOracle_apply]
  simp only [tableOracleEquiv_apply, oracleEquiv_apply]
  have key : ω' = shiftFun (single read j) ω ↔ (ω'.1.2 = ω.1.2 ∧
      ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k) ∧
      ((ω'.1.1 j, ω'.2) = (((ω.1.1 j).1, (ω.1.1 j).2 + read ω.2 (ω.1.1 j).1), ω.2)) := by
    constructor
    · rintro rfl
      refine ⟨⟨rfl, fun k hk ↦ ?_⟩, ?_⟩
      · simp [shiftFun, single, hk]
      · simp [shiftFun, single, addr]
    · rintro ⟨⟨h2, hk⟩, hj⟩
      obtain ⟨hj1, hs⟩ := Prod.mk.inj hj
      refine Prod.ext (Prod.ext (funext fun k ↦ ?_) h2) hs
      by_cases hkj : k = j
      · subst hkj
        simp [shiftFun, single, addr, hj1]
      · simp [shiftFun, single, hkj, hk k hkj]
  by_cases h : ω' = shiftFun (single read j) ω
  · obtain ⟨hc, hj⟩ := key.mp h
    rw [ite_eq_left h, ite_eq_left hc]
    exact ite_eq_left hj
  · rw [ite_eq_right h]
    by_cases hc : ω'.1.2 = ω.1.2 ∧ ∀ k, k ≠ j → ω'.1.1 k = ω.1.1 k
    · rw [ite_eq_left hc]
      exact ite_eq_right fun hj ↦ h (key.mpr ⟨hc, hj⟩)
    · rw [ite_eq_right hc]

/-- **A framed scalar call is a layer operator**: `C̃ · S_j · C̃`. -/
theorem wireOp_portOp (j : Fin P) (C : Matrix S S ℂ) (read : S → A → Y) :
    wireOp (E := E) j (portOp C read) = layerOp C (single read j) := by
  rw [portOp, wireOp_mul, wireOp_mul, wireOp_one_kronecker, wireOp_tableOracle, layerOp]

/-- The calls on wires `0, …, k-1`, wire `0` first (the order of a serial macro that appends the
call on wire `k` after the first `k` calls). -/
def serialOp (U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ) :
    ℕ → Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ
  | 0 => 1
  | k + 1 => (if h : k < P then wireOp ⟨k, h⟩ U else 1) * serialOp U k

/-- The lookups of the first `k` wires. -/
def layerPrefixRead (read : S → A → Y) (k : ℕ) : (Fin P → A) → S → Fin P → Y :=
  fun a s j ↦ if j.val < k then read s (a j) else 0

/-- **The serial calls on a shared table are one layer operator**, at every prefix. -/
theorem serialOp_portOp {C : Matrix S S ℂ} (hC : C * C = 1) (read : S → A → Y) :
    ∀ k, k ≤ P → serialOp (P := P) (E := E) (portOp C read) k = layerOp C (layerPrefixRead read k)
  | 0, _ => by
    rw [serialOp, show layerPrefixRead read 0 = (0 : (Fin P → A) → S → Fin P → Y) from
      funext fun a ↦ funext fun s ↦ funext fun j ↦ by simp [layerPrefixRead], layerOp_zero hC]
  | k + 1, hk => by
    have hk' : k < P := hk
    rw [serialOp, dite_eq_left hk', serialOp_portOp hC read k hk'.le, wireOp_portOp, layerOp_mul hC]
    congr 1
    funext a s j
    simp only [layerPrefixRead, single, Pi.add_apply]
    by_cases hj : j = ⟨k, hk'⟩
    · subst hj
      simp
    · have hj' : j.val ≠ k := fun h ↦ hj (Fin.ext h)
      by_cases hlt : j.val < k
      · simp [hlt, hj, Nat.lt_succ_of_lt hlt]
      · simp [hlt, hj, show ¬ j.val < k + 1 by omega]

theorem prefixRead_self (read : S → A → Y) : layerPrefixRead (P := P) read P = allRead read := by
  funext a s j
  simp [layerPrefixRead, allRead, j.isLt]

/-- **The full serial layer**: `P` framed calls on a shared table are the one translation of every
wire by the lookup of its own address, conjugated by the table involution. -/
theorem serialOp_portOp_full {C : Matrix S S ℂ} (hC : C * C = 1) (read : S → A → Y) :
    serialOp (P := P) (E := E) (portOp C read) P = layerOp C (allRead read) := by
  rw [serialOp_portOp hC read P le_rfl, prefixRead_self]

end port

end Quantum.Parallel

end
