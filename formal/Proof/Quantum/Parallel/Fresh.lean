module

public import Proof.Quantum.Parallel.Duplicate
public import Proof.Quantum.Qrom.CellEvent
public import Proof.Quantum.Sponge.Oracle.Hardwired.Potential

@[expose] public section

/-!
# A fresh transition for a whole layer: the `6 P ε` good-to-bad bound

Let the event `B` of the table register be a union of *cell events*, `s ∈ B ↔ ∃ z, bad z s`,
where a scalar call at address `a` keeps `bad z` for every `z ≠ a` (`hloc`; for the hardwired
port this is `eraseCell_of_spongeHardwired_U_ne_zero` with frozen targets). Let one scalar call,
framed by anything, take a good input `τ` (`B τ = 0`) to a bad weight at most `r tr τ`
(`hscalar`; for the hardwired `h` port with frozen cell targets `r = 6 ε`, from
`rpow_inv_two_potential_spongeHardwired_le`).

**Theorem** (`rpow_inv_two_potential_serialOp_le`). For the `P` framed scalar calls of a layer,
in sequence on one shared table, and *any* positive semidefinite `ρ` on
`Lane P A Y E × S`,

`√mass_B(V ρ V†) ≤ √mass_B(ρ) + √(P r tr ρ)`.

No hypothesis on the addresses: they may repeat in any pattern, in superposition, `P` may exceed
the number of cells, the spectator may be entangled, and `P = 0` is included.

Proof.
1. `V = C̃ S_all C̃` (`serialOp_portOp_full`) and the response subtraction `F` (§ Duplicate)
   gives `F V F† = Ṽ = C̃ S_rep C̃`, one call per distinct address.
2. `Ṽ = ∏_j W_j` with `W_j = Π_j V_j + (1 - Π_j)`, `Π_j` the projector on "`j` is the
   representative of its address" and `V_j` the framed scalar call on wire `j` (`repLayer_single`).
3. Per-address union: `B ≤ N + Σ_j Q_j` with `Q_j = Π_j · bad(a j)` and `N` the bad cells off the
   queried addresses. `N` commutes with `Ṽ` and kills good inputs; `Q_j` commutes with every
   `W_k`, `k ≠ j`, since two representatives have different addresses. Hence for a good `τ`,
   `tr(B Ṽ τ Ṽ†) ≤ Σ_j tr(B V_j (Π_j τ Π_j) V_j†) ≤ r Σ_j tr(Π_j τ) ≤ P r tr τ`
   (`trace_bad_conj_repLayer_le`), the same good prestate for every group.
4. Split `B V = B V B + B V (1 - B)` keeping coherence, and apply the triangle inequality.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

namespace Quantum.Parallel

open Quantum

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

/-! ## Framing a scalar estimate by diagonal blocks -/

section frame

variable {n R : Type} [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R]

/-- The diagonal block of a spectator basis state. -/
def blk (ρ : Matrix (n × R) (n × R) ℂ) (r : R) : Matrix n n ℂ :=
  ρ.submatrix (fun x ↦ (x, r)) (fun x ↦ (x, r))

theorem blk_kronecker_mul (M N : Matrix n n ℂ) (ρ : Matrix (n × R) (n × R) ℂ) (r : R) :
    blk ((M ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (N ⊗ₖ (1 : Matrix R R ℂ))) r = M * blk ρ r * N := by
  ext x x'
  simp only [blk, submatrix_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'
      simp [Ne.symm hr']
    · simp
  · intro r' _ hr'
    simp [hr']
  · simp

theorem trace_eq_sum_blk (ρ : Matrix (n × R) (n × R) ℂ) : ρ.trace = ∑ r, (blk ρ r).trace := by
  simp only [Matrix.trace, Matrix.diag, blk, submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **A scalar good-to-bad estimate is framed by any spectator**: sum the diagonal blocks. -/
theorem trace_kronecker_conj_le {U B₀ : Matrix n n ℂ} {r : ℝ}
    (h : ∀ σ : Matrix n n ℂ, σ.PosSemidef → B₀ * σ = 0 →
      (B₀ * MatrixMap.conj U σ).trace.re ≤ r * σ.trace.re)
    {ρ : Matrix (n × R) (n × R) ℂ} (hρ : ρ.PosSemidef)
    (hB : (B₀ ⊗ₖ (1 : Matrix R R ℂ)) * ρ = 0) :
    ((B₀ ⊗ₖ (1 : Matrix R R ℂ)) * MatrixMap.conj (U ⊗ₖ (1 : Matrix R R ℂ)) ρ).trace.re ≤
      r * ρ.trace.re := by
  have heq : (B₀ ⊗ₖ (1 : Matrix R R ℂ)) * MatrixMap.conj (U ⊗ₖ (1 : Matrix R R ℂ)) ρ =
      ((B₀ * U) ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (Uᴴ ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [MatrixMap.conj_apply, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  rw [heq, trace_eq_sum_blk, trace_eq_sum_blk, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r' _ ↦ ?_
  rw [blk_kronecker_mul]
  have hb : B₀ * blk ρ r' = 0 := by
    have h1 := blk_kronecker_mul B₀ 1 ρ r'
    rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hB] at h1
    rw [← h1]
    rfl
  have h2 := h (blk ρ r') (hρ.submatrix _) hb
  rwa [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h2

end frame

omit [Fintype A] [Fintype Y] [Fintype E] in
theorem trace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (M : Matrix n n ℂ)
    (e : m ≃ n) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact e.sum_comp fun x ↦ M x x

/-! ## Events of cells -/

section core

variable [AddCommGroup Y] (C : Matrix S S ℂ) (read : S → A → Y) (bad : A → S → Prop)

/-- The event: some cell is bad. -/
def badEv (ω : Lane P A Y E × S) : Prop := ∃ z, bad z ω.2

/-- Wire `j` is the representative of its address. -/
def isRep (j : Fin P) (ω : Lane P A Y E × S) : Prop := rep (addr ω.1) j = j

/-- The representatives' translations of the wires in `K`. -/
def repSet (K : Finset (Fin P)) : (Fin P → A) → S → Fin P → Y :=
  fun a s k ↦ if k ∈ K ∧ rep a k = k then read s (a k) else 0

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] in
theorem repSet_empty : repSet (P := P) read ∅ = 0 := by
  funext a s k
  simp [repSet]

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] in
theorem repSet_insert {j : Fin P} {K : Finset (Fin P)} (hj : j ∉ K) :
    repSet read (insert j K) = repSet read K + repSet read {j} := by
  funext a s k
  simp only [repSet, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
  by_cases hk : k = j
  · subst hk
    simp [hj]
  · simp [hk]

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] in
theorem repSet_univ : repSet (P := P) read Finset.univ = repRead read := by
  funext a s k
  simp [repSet, repRead]

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] in
theorem repSet_singleton (j : Fin P) :
    repSet read {j} = fun a s k ↦ if rep a j = j then single read j a s k else 0 := by
  funext a s k
  simp only [repSet, Finset.mem_singleton, single]
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- A translation switched on by a predicate of the addresses. -/
theorem shiftOp_mask (m : (Fin P → A) → Prop) [DecidablePred m]
    (c : (Fin P → A) → S → Fin P → Y) :
    shiftOp (E := E) (fun a s k ↦ if m a then c a s k else 0) =
      ind (fun ω : Lane P A Y E × S ↦ m (addr ω.1)) * shiftOp c +
        ind (fun ω : Lane P A Y E × S ↦ ¬ m (addr ω.1)) := by
  classical
  ext ω' ω
  simp only [shiftOp, basisMatrix_apply, Matrix.add_apply, ind, diagonal_mul, diagonal_apply]
  by_cases hm : m (addr ω.1)
  · have hf : shiftFun (fun a s k ↦ if m a then c a s k else 0) ω = shiftFun c ω := by
      simp [shiftFun, hm]
    rw [hf]
    by_cases he : ω' = shiftFun c ω
    · have hm' : m (addr ω'.1) := by rw [he]; exact hm
      simp [he, hm]
    · have : ¬ (ω' = ω ∧ ¬ m (addr ω'.1)) := by
        rintro ⟨rfl, h⟩
        exact h hm
      by_cases hm' : m (addr ω'.1)
      · simp [he, hm']
      · have hne : ω' ≠ ω := fun h ↦ hm' (by rw [h]; exact hm)
        simp [he, hm', hne]
  · have hf : shiftFun (fun a s k ↦ if m a then c a s k else 0) ω = ω := by
      simp [shiftFun, hm]
    rw [hf]
    by_cases hm' : m (addr ω'.1)
    · have hne : ω' ≠ shiftFun c ω := fun he ↦ hm (by rw [he] at hm'; exact hm')
      have hne' : ω' ≠ ω := fun he ↦ hm (he ▸ hm')
      simp [hne, hne', hm']
    · by_cases he : ω' = ω
      · subst he
        simp [hm']
      · simp [he, hm']

/-! ## Locality of the framed calls -/

/-- A Kraus map preserves positivity. -/
theorem posSemidef_conj {n m : Type} [Fintype n] [Fintype m] (K : Matrix m n ℂ)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : (MatrixMap.conj K ρ).PosSemidef := by
  rw [MatrixMap.conj_apply]
  exact hρ.mul_mul_conjTranspose_same K

/-- The trace is kept by an isometry. -/
theorem trace_conj_of_isometry {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    {K : Matrix m n ℂ} (hK : Kᴴ * K = 1) (ρ : Matrix n n ℂ) :
    (MatrixMap.conj K ρ).trace = ρ.trace := by
  rw [MatrixMap.trace_conj_apply, hK, Matrix.one_mul]

/-- A port `(1 ⊗ C) T (1 ⊗ C)` keeps the queried address. -/
theorem keeps_portOp_addr : Keeps (portOp C read) fun x : (A × Y) × S ↦ x.1.1 := by
  have h1 : Keeps ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ C) fun x : (A × Y) × S ↦ x.1.1 := by
    intro x x' h
    rw [kroneckerMap_apply, Matrix.one_apply] at h
    split_ifs at h with he
    · show x'.1.1 = x.1.1
      rw [he]
    · exact absurd (zero_mul _) h
  have h2 : Keeps (tableOracle read) fun x : (A × Y) × S ↦ x.1.1 := by
    intro x x' h
    rw [tableOracle_apply] at h
    split_ifs at h with he
    · rw [he]
      rfl
    · exact absurd rfl h
  exact keeps_mul (keeps_mul h1 h2) h1

/-- Cell locality of a port: a nonzero entry at the queried address `q.1` keeps every other cell
event. -/
def CellLocal : Prop :=
  ∀ (q q' : A × Y) (s s' : S), portOp C read (q', s') (q, s) ≠ 0 →
    ∀ z, z ≠ q.1 → (bad z s' ↔ bad z s)

omit [Fintype E] in
/-- A nonzero entry of a framed call keeps the addresses and the cell events off the queried
address. -/
theorem wireOp_portOp_ne_zero (hloc : CellLocal C read bad) {j : Fin P}
    {ω ω' : Lane P A Y E × S} (h : wireOp j (portOp C read) ω' ω ≠ 0) :
    addr ω'.1 = addr ω.1 ∧ ∀ z, z ≠ addr ω.1 j → (bad z ω'.2 ↔ bad z ω.2) := by
  rw [wireOp_apply] at h
  split_ifs at h with hc
  · refine ⟨funext fun k ↦ ?_, fun z hz ↦ hloc _ _ _ _ h z hz⟩
    by_cases hk : k = j
    · subst hk
      exact keeps_portOp_addr C read _ _ h
    · exact congrArg Prod.fst (hc.2 k hk)
  · exact absurd rfl h

theorem commute_ind_liftC (p : Lane P A Y E → Prop) :
    Commute (ind fun ω : Lane P A Y E × S ↦ p ω.1) (liftC C) :=
  commute_ind_of_keeps fun ω ω' h ↦ Iff.of_eq (keeps_liftC C p ω ω' h)

theorem commute_ind_wireOp_addr (j : Fin P) (p : (Fin P → A) → Prop) :
    Commute (ind fun ω : Lane P A Y E × S ↦ p (addr ω.1)) (wireOp j (portOp C read)) := by
  refine commute_ind_of_keeps fun ω ω' h ↦ ?_
  rw [wireOp_apply] at h
  split_ifs at h with hc
  · have ha : addr ω'.1 = addr ω.1 := funext fun k ↦ by
      by_cases hk : k = j
      · subst hk
        exact keeps_portOp_addr C read _ _ h
      · exact congrArg Prod.fst (hc.2 k hk)
    rw [ha]
  · exact absurd rfl h

/-! ## The representatives' layer as a product -/

/-- **`W_j`**: the call on wire `j` when `j` represents its address, the identity otherwise. -/
theorem repLayer_single (hC : C * C = 1) (j : Fin P) :
    layerOp (E := E) C (repSet read {j}) =
      ind (isRep j) * wireOp j (portOp C read) + (1 - ind (isRep (E := E) (S := S) j)) := by
  classical
  have hm := shiftOp_mask (E := E) (fun a : Fin P → A ↦ rep a j = j) (single read j)
  have hc1 := commute_ind_liftC (P := P) (A := A) (Y := Y) (E := E) C
    (fun x ↦ rep (addr x) j = j)
  have hc2 := commute_ind_liftC (P := P) (A := A) (Y := Y) (E := E) C
    (fun x ↦ ¬ rep (addr x) j = j)
  rw [repSet_singleton, layerOp, hm, wireOp_portOp, layerOp, one_sub_ind, Matrix.mul_add,
    Matrix.add_mul]
  congr 1
  · rw [← Matrix.mul_assoc, ← hc1.eq]
    simp only [Matrix.mul_assoc]
    rfl
  · rw [← hc2.eq, Matrix.mul_assoc, liftC_mul_self hC, Matrix.mul_one]
    rfl

theorem layerOp_repSet_insert (hC : C * C = 1) {j : Fin P} {K : Finset (Fin P)} (hj : j ∉ K) :
    layerOp (E := E) C (repSet read (insert j K)) =
      layerOp C (repSet read K) * layerOp C (repSet read {j}) := by
  rw [layerOp_mul hC, repSet_insert read hj, add_comm]

theorem commute_layerOp_repSet (hC : C * C = 1) {D : Matrix (Lane P A Y E × S) _ ℂ}
    (K : Finset (Fin P)) (h : ∀ k ∈ K, Commute D (layerOp (E := E) C (repSet read {k}))) :
    Commute D (layerOp C (repSet read K)) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [repSet_empty, layerOp_zero hC]
    exact Commute.one_right D
  | insert j K hj ih =>
    rw [layerOp_repSet_insert C read hC hj]
    exact (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)).mul_right
      (h j (Finset.mem_insert_self j K))

/-! ## The per-address union -/

/-- A bad cell off every queried address. -/
def offBad (ω : Lane P A Y E × S) : Prop := ∃ z, (∀ k, addr ω.1 k ≠ z) ∧ bad z ω.2

/-- Wire `j` represents its address and its cell is bad. -/
def repBad (j : Fin P) (ω : Lane P A Y E × S) : Prop := isRep j ω ∧ bad (addr ω.1 j) ω.2

/-- The cell of wire `j` is bad. -/
def wireBad (j : Fin P) (ω : Lane P A Y E × S) : Prop := bad (addr ω.1 j) ω.2

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype S]
  [DecidableEq S] [AddCommGroup Y] in
theorem badEv_cover (ω : Lane P A Y E × S) (h : badEv bad ω) :
    offBad bad ω ∨ ∃ j, repBad bad j ω := by
  obtain ⟨z, hz⟩ := h
  by_cases hq : ∃ k, addr ω.1 k = z
  · obtain ⟨k, rfl⟩ := hq
    exact Or.inr ⟨rep (addr ω.1) k, rep_rep _ _, by rw [apply_rep (addr ω.1) k]; exact hz⟩
  · exact Or.inl ⟨z, fun k hk ↦ hq ⟨k, hk⟩, hz⟩

theorem commute_offBad_wireOp (hloc : CellLocal C read bad) (k : Fin P) :
    Commute (ind (offBad (P := P) (Y := Y) (E := E) bad)) (wireOp k (portOp C read)) := by
  refine commute_ind_of_keeps fun ω ω' h ↦ ?_
  obtain ⟨ha, hb⟩ := wireOp_portOp_ne_zero C read bad hloc h
  simp only [offBad, ha]
  constructor
  · rintro ⟨z, hz, hb'⟩
    exact ⟨z, hz, (hb z (hz k).symm).mp hb'⟩
  · rintro ⟨z, hz, hb'⟩
    exact ⟨z, hz, (hb z (hz k).symm).mpr hb'⟩

theorem commute_offBad_layer (hC : C * C = 1) (hloc : CellLocal C read bad) (k : Fin P) :
    Commute (ind (offBad (P := P) (Y := Y) (E := E) bad)) (layerOp C (repSet read {k})) := by
  rw [repLayer_single C read hC]
  exact ((commute_ind_ind _ _).mul_right (commute_offBad_wireOp C read bad hloc k)).add_right
    ((Commute.one_right _).sub_right (commute_ind_ind _ _))

theorem commute_repBad_layer (hC : C * C = 1) (hloc : CellLocal C read bad) {j k : Fin P}
    (hjk : k ≠ j) : Commute (ind (repBad (P := P) (Y := Y) (E := E) bad j)) (layerOp C (repSet read {k})) := by
  classical
  rw [repLayer_single C read hC]
  refine Commute.add_right (commute_ind_of_keeps fun ω ω' h ↦ ?_)
    ((Commute.one_right _).sub_right (commute_ind_ind _ _))
  simp only [ind, diagonal_mul] at h
  have hk : isRep k ω' := by
    by_contra hk
    simp [hk] at h
  have hU : wireOp k (portOp C read) ω' ω ≠ 0 := by
    intro h0
    simp [h0] at h
  obtain ⟨ha, hb⟩ := wireOp_portOp_ne_zero C read bad hloc hU
  simp only [repBad, isRep, ha] at hk ⊢
  constructor
  · rintro ⟨hr, hb'⟩
    exact ⟨hr, (hb _ fun h' ↦ hjk (eq_of_rep hk hr h'.symm)).mp hb'⟩
  · rintro ⟨hr, hb'⟩
    exact ⟨hr, (hb _ fun h' ↦ hjk (eq_of_rep hk hr h'.symm)).mpr hb'⟩

/-! ## The framed scalar call -/

/-- The event of the table register on the query register of a scalar call. -/
noncomputable abbrev badQ : Matrix ((A × Y) × S) ((A × Y) × S) ℂ := ind fun x : (A × Y) × S ↦ ∃ z, bad z x.2

/-- The scalar good-to-bad estimate of a port. -/
def ScalarFresh (r : ℝ) : Prop :=
  ∀ σ : Matrix ((A × Y) × S) ((A × Y) × S) ℂ, σ.PosSemidef → badQ bad * σ = 0 →
    (badQ bad * MatrixMap.conj (portOp C read) σ).trace.re ≤ r * σ.trace.re

theorem wireOp_badQ (j : Fin P) : wireOp (E := E) j (badQ (Y := Y) bad) = ind (badEv bad) := by
  ext ω' ω
  simp only [wireOp_apply, badQ, ind_apply]
  by_cases he : ω' = ω
  · subst he
    by_cases hb : ∃ z, bad z ω'.2 <;> simp [hb, badEv]
  · rw [ite_eq_right (c := ω' = ω ∧ badEv bad ω) fun h ↦ he h.1]
    split_ifs with hc h2
    · exfalso
      obtain ⟨h21, h22⟩ := Prod.mk.inj h2.1
      exact he (Prod.ext (Prod.ext (funext fun k ↦ by
        by_cases hk : k = j
        · subst hk
          exact h21
        · exact hc.2 k hk) hc.1) h22)
    · rfl
    · rfl

/-- **Framed scalar leakage**: one scalar call on wire `j`, framed by the other wires and the
spectator, takes a good input to a bad weight at most `r tr σ`. -/
theorem trace_badEv_conj_wireOp_le {r : ℝ} (hs : ScalarFresh C read bad r) (j : Fin P)
    {σ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hσ : σ.PosSemidef)
    (hB : ind (badEv bad) * σ = 0) :
    (ind (badEv bad) * MatrixMap.conj (wireOp j (portOp C read)) σ).trace.re ≤
      r * σ.trace.re := by
  have hσσ : σ = (σ.submatrix (wireEquiv j).symm (wireEquiv j).symm).submatrix (wireEquiv j)
      (wireEquiv j) := by
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  generalize σ.submatrix (wireEquiv j).symm (wireEquiv j).symm = σ' at hσσ
  subst hσσ
  have hσ' : σ'.PosSemidef := (posSemidef_submatrix_equiv (wireEquiv j)).mp hσ
  have hW := wireOp_badQ (E := E) (Y := Y) bad j
  rw [← hW, wireOp, submatrix_mul_equiv] at hB
  have hB' : (badQ (Y := Y) bad ⊗ₖ (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) *
      σ' = 0 := by
    rw [show (badQ (Y := Y) bad ⊗ₖ (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) * σ' =
        (((badQ (Y := Y) bad ⊗ₖ (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) *
          σ').submatrix (wireEquiv j) (wireEquiv j)).submatrix (wireEquiv j).symm
          (wireEquiv j).symm by
        simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id], hB]
    ext x y
    simp
  have key := trace_kronecker_conj_le (U := portOp C read) (B₀ := badQ bad)
    (fun σ h1 h2 ↦ hs σ h1 h2) hσ' hB'
  rw [← hW, wireOp, wireOp, MatrixMap.conj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_mul_equiv, trace_submatrix_equiv, trace_submatrix_equiv]
  rwa [MatrixMap.conj_apply] at key

/-! ## The good-to-bad block of the collapsed layer -/

/-- **One call per distinct address.** For a good input `τ` (`B τ = 0`) the representatives' layer
`Ṽ` has `tr (B Ṽ τ Ṽ†) ≤ r Σ_j tr (Π_j τ)`. -/
theorem trace_bad_conj_repLayer_le (hC : C * C = 1) (hCh : Cᴴ = C) (hloc : CellLocal C read bad)
    {r : ℝ} (hs : ScalarFresh C read bad r)
    {τ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hτ : τ.PosSemidef)
    (hB : ind (badEv bad) * τ = 0) :
    (ind (badEv bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re ≤
      r * ∑ j, (ind (isRep j) * τ).trace.re := by
  have hunit : ∀ c : (Fin P → A) → S → Fin P → Y,
      (layerOp (E := E) C c)ᴴ * layerOp C c = 1 := conjTranspose_layerOp_mul_self hC hCh
  -- the bad cells off the queried addresses
  have hN : (ind (offBad (P := P) (Y := Y) (E := E) bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re
      = 0 := by
    have hcomm : Commute (ind (offBad (P := P) (Y := Y) (E := E) bad))
        (layerOp (P := P) (E := E) C (repRead read)) := by
      rw [← repSet_univ]
      exact commute_layerOp_repSet C read hC _ fun k _ ↦ commute_offBad_layer C read bad hC hloc k
    have h := trace_mul_conj_mul_of_commute hcomm (hunit _)
      (W := (1 : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ)) τ
    rw [Matrix.mul_one] at h
    have hz : ind (offBad (P := P) (Y := Y) (E := E) bad) * τ = 0 := by
      have hNB : ind (offBad (P := P) (Y := Y) (E := E) bad) =
          ind (offBad (P := P) (Y := Y) (E := E) bad) * ind (badEv (P := P) (Y := Y) (E := E) bad) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ ⟨fun h ↦ ⟨h, h.elim fun z hz ↦ ⟨z, hz.2⟩⟩, fun h ↦ h.1⟩
      rw [hNB, Matrix.mul_assoc, hB, Matrix.mul_zero]
    rw [h, MatrixMap.conj_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hz,
      Matrix.trace_zero, Complex.zero_re]
  -- one representative
  have hj : ∀ j, (ind (repBad (P := P) (Y := Y) (E := E) bad j) *
      MatrixMap.conj (layerOp C (repRead read)) τ).trace.re ≤
        r * (ind (isRep j) * τ).trace.re := by
    intro j
    have hV : layerOp (E := E) C (repRead read) =
        layerOp C (repSet read (Finset.univ.erase j)) * layerOp C (repSet read {j}) := by
      calc layerOp (E := E) C (repRead read)
          = layerOp C (repSet read (insert j (Finset.univ.erase j))) := by
            rw [Finset.insert_erase (Finset.mem_univ j), repSet_univ]
        _ = _ := layerOp_repSet_insert C read hC (Finset.notMem_erase j _)
    have hcomm : Commute (ind (repBad (P := P) (Y := Y) (E := E) bad j))
        (layerOp (E := E) C (repSet read (Finset.univ.erase j))) :=
      commute_layerOp_repSet C read hC _ fun k hk ↦
        commute_repBad_layer C read bad hC hloc (Finset.ne_of_mem_erase hk)
    have hQW : ind (repBad (P := P) (Y := Y) (E := E) bad j) * layerOp C (repSet read {j}) =
        ind (wireBad bad j) * (wireOp j (portOp C read) * ind (isRep j)) := by
      have hQP : ind (repBad (P := P) (Y := Y) (E := E) bad j) * ind (isRep j) = ind (repBad bad j) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
      have hQ : ind (repBad (P := P) (Y := Y) (E := E) bad j) = ind (wireBad bad j) * ind (isRep j) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ and_comm
      rw [repLayer_single C read hC, Matrix.mul_add, ← Matrix.mul_assoc, hQP, Matrix.mul_sub,
        Matrix.mul_one, hQP, sub_self, add_zero, hQ, Matrix.mul_assoc]
      exact congrArg (ind (wireBad bad j) * ·)
        (commute_ind_wireOp_addr C read j fun a ↦ rep a j = j).eq
    set σ := MatrixMap.conj (ind (isRep (E := E) (S := S) j)) τ
    have hσ : σ.PosSemidef := posSemidef_conj _ hτ
    have hσB : ind (badEv bad) * σ = 0 := by
      have hc : Commute (ind (badEv (P := P) (Y := Y) (E := E) bad)) (ind (isRep j)) := commute_ind_ind _ _
      simp only [σ, MatrixMap.conj_apply, ← Matrix.mul_assoc, hc.eq]
      rw [Matrix.mul_assoc (ind (isRep j)), hB, Matrix.mul_zero, Matrix.zero_mul]
    rw [hV, trace_mul_conj_mul_of_commute hcomm (hunit _), trace_ind_mul_eq_conj,
      ← LinearMap.comp_apply, ← MatrixMap.conj_mul, hQW, MatrixMap.conj_mul,
      LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply, ← trace_ind_mul_eq_conj]
    have hσtr : σ.trace = (ind (isRep j) * τ).trace := (trace_ind_mul_eq_conj _ _).symm
    rw [← hσtr]
    exact (re_trace_ind_mul_le (fun ω h ↦ ⟨_, h⟩) (posSemidef_conj _ hσ)).trans
      (trace_badEv_conj_wireOp_le C read bad hs j hσ hσB)
  calc (ind (badEv bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re
      ≤ (ind (offBad (P := P) (Y := Y) (E := E) bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re +
          ∑ j, (ind (repBad (P := P) (Y := Y) (E := E) bad j) *
            MatrixMap.conj (layerOp C (repRead read)) τ).trace.re :=
        re_trace_ind_mul_le_sum (badEv_cover bad) (posSemidef_conj _ hτ)
    _ ≤ 0 + ∑ j, r * (ind (isRep j) * τ).trace.re :=
        add_le_add hN.le (Finset.sum_le_sum fun j _ ↦ hj j)
    _ = r * ∑ j, (ind (isRep j) * τ).trace.re := by rw [zero_add, Finset.mul_sum]

/-! ## The whole layer -/

theorem one_kronecker_ind {T : Type} [Fintype T] [DecidableEq T] (p : S → Prop) :
    (1 : Matrix T T ℂ) ⊗ₖ ind p = ind fun ω : T × S ↦ p ω.2 := by
  ext ⟨x', s'⟩ ⟨x, s⟩
  by_cases hx : x' = x <;> by_cases hs : s' = s <;> by_cases hp : p s <;>
    simp [kroneckerMap_apply, ind_apply, hx, hs, hp]

theorem potential_ind_eq {T : Type} [Fintype T] [DecidableEq T] (p : S → Prop)
    (ρ : Matrix (T × S) (T × S) ℂ) :
    QuantumRuntime.potential (ind p) ρ = ENNReal.ofReal ((ind fun ω : T × S ↦ p ω.2) * ρ).trace.re := by
  rw [QuantumRuntime.potential_eq, conjTranspose_ind, ind_mul_self, one_kronecker_ind]

theorem commute_badEv_subOp :
    Commute (ind (badEv (P := P) (Y := Y) (E := E) bad)) (subOp (S := S)) :=
  commute_ind_of_keeps fun ω ω' h ↦ by
    have he := congrArg Prod.snd (keeps_subOp ω ω' h)
    simp only at he
    simp only [badEv, he]

/-- **The good-to-bad block of a whole layer**: for a good input `τ` (`B τ = 0`),
`tr (B V τ V†) ≤ P r tr τ`, with `V` the layer of `P` calls on one shared table. Equal addresses
are allowed in any pattern. -/
theorem trace_badEv_conj_layerOp_le (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {r : ℝ} (hr : 0 ≤ r) (hs : ScalarFresh C read bad r)
    {τ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hτ : τ.PosSemidef)
    (hB : ind (badEv bad) * τ = 0) :
    (ind (badEv bad) * MatrixMap.conj (layerOp C (allRead read)) τ).trace.re ≤
      P * r * τ.trace.re := by
  have hF := subOp_mul_layerOp_allRead (P := P) (E := E) C read
  have hV : layerOp (E := E) C (allRead (P := P) read) =
      (subOp (S := S))ᴴ * (layerOp C (repRead read) * subOp) := by
    calc layerOp (E := E) C (allRead (P := P) read)
        = (subOp (S := S))ᴴ * subOp * layerOp C (allRead read) := by
          rw [conjTranspose_subOp_mul_self, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hF]
  have hc := commute_badEv_subOp (P := P) (Y := Y) (E := E) (S := S) bad
  have hc' : Commute (ind (badEv (P := P) (Y := Y) (E := E) bad)) (subOp (S := S))ᴴ := by
    have h := congrArg conjTranspose hc.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_ind] at h
    exact h.symm
  have hFτ : (MatrixMap.conj (subOp (S := S)) τ).PosSemidef := posSemidef_conj _ hτ
  have hFB : ind (badEv bad) * MatrixMap.conj (subOp (S := S)) τ = 0 := by
    rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc
      subOp, hB, Matrix.mul_zero, Matrix.zero_mul]
  rw [hV, trace_mul_conj_mul_of_commute hc' (by
      rw [conjTranspose_conjTranspose]; exact subOp_mul_conjTranspose_self),
    MatrixMap.conj_mul, LinearMap.comp_apply]
  refine (trace_bad_conj_repLayer_le C read bad hC hCh hloc hs hFτ hFB).trans ?_
  have hsum : ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) * MatrixMap.conj (subOp (S := S)) τ).trace.re ≤
      P * τ.trace.re := by
    calc ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) * MatrixMap.conj (subOp (S := S)) τ).trace.re
        ≤ ∑ _j : Fin P, (MatrixMap.conj (subOp (S := S)) τ).trace.re :=
          Finset.sum_le_sum (f := fun j ↦ (ind (isRep (Y := Y) (E := E) (S := S) j) *
            MatrixMap.conj (subOp (S := S)) τ).trace.re) fun j _ ↦
              re_trace_ind_mul_le_trace _ hFτ
      _ = P * τ.trace.re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            trace_conj_of_isometry conjTranspose_subOp_mul_self]
  calc r * ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) * MatrixMap.conj (subOp (S := S)) τ).trace.re
      ≤ r * (P * τ.trace.re) := mul_le_mul_of_nonneg_left hsum hr
    _ = P * r * τ.trace.re := by ring

/-- **The `6 P ε` layer bound, square-root form.** For the layer `V` of `P` framed calls on one
shared table and any positive semidefinite `ρ`,
`√mass_B(V ρ V†) ≤ √mass_B(ρ) + √(P r tr ρ)`. -/
theorem rpow_inv_two_potential_layerOp_le (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {r : ℝ} (hr : 0 ≤ r) (hs : ScalarFresh C read bad r)
    {ρ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hρ : ρ.PosSemidef) :
    QuantumRuntime.potential (ind fun s : S ↦ ∃ z, bad z s)
        (MatrixMap.conj (layerOp C (allRead read)) ρ) ^ (2⁻¹ : ℝ) ≤
      QuantumRuntime.potential (ind fun s : S ↦ ∃ z, bad z s) ρ ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal ((P : ℝ) * r) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hG : (ind fun ω : Lane P A Y E × S ↦ ¬ badEv bad ω) = 1 - ind (badEv bad) :=
    (one_sub_ind _).symm
  have hunit := conjTranspose_layerOp_mul_self (E := E) hC hCh (allRead (P := P) read)
  rw [potential_ind_eq, potential_ind_eq]
  have hsplit : (ind (badEv (P := P) (Y := Y) (E := E) bad) *
      MatrixMap.conj (layerOp C (allRead read)) ρ).trace =
      (MatrixMap.conj (ind (badEv bad) * layerOp C (allRead read) * ind (badEv bad) +
        ind (badEv bad) * layerOp C (allRead read) *
          ind (fun ω : Lane P A Y E × S ↦ ¬ badEv bad ω)) ρ).trace := by
    rw [← Matrix.mul_add, hG, add_sub_cancel, Matrix.mul_one, MatrixMap.conj_mul,
      LinearMap.comp_apply, ← trace_ind_mul_eq_conj]
  change ENNReal.ofReal (ind (badEv (P := P) (Y := Y) (E := E) bad) *
    MatrixMap.conj (layerOp C (allRead read)) ρ).trace.re ^ (2⁻¹ : ℝ) ≤ _
  rw [hsplit]
  refine (MatrixMap.ofReal_trace_conj_add_rpow_le hρ _ _).trans (add_le_add ?_ ?_)
  · refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    rw [MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply,
      ← trace_ind_mul_eq_conj]
    refine (re_trace_ind_mul_le_trace _ (posSemidef_conj _ (posSemidef_conj _ hρ))).trans ?_
    rw [trace_conj_of_isometry hunit]
    exact le_of_eq (congrArg Complex.re (trace_ind_mul_eq_conj (badEv bad) ρ).symm)
  · rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg P) hr)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    rw [MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply,
      ← trace_ind_mul_eq_conj]
    set τ := MatrixMap.conj (ind fun ω : Lane P A Y E × S ↦ ¬ badEv bad ω) ρ
    have hτ : τ.PosSemidef := posSemidef_conj _ hρ
    have hτB : ind (badEv bad) * τ = 0 := by
      simp only [τ, MatrixMap.conj_apply, ← Matrix.mul_assoc, ind_mul_ind]
      rw [show (ind fun ω : Lane P A Y E × S ↦ badEv bad ω ∧ ¬ badEv bad ω) = 0 by
        rw [show (fun ω : Lane P A Y E × S ↦ badEv bad ω ∧ ¬ badEv bad ω) = fun _ ↦ False from
          funext fun ω ↦ propext ⟨fun h ↦ h.2 h.1, False.elim⟩, ind_false]]
      rw [Matrix.zero_mul, Matrix.zero_mul]
    refine (trace_badEv_conj_layerOp_le C read bad hC hCh hloc hr hs hτ hτB).trans ?_
    have hτρ : τ.trace.re ≤ ρ.trace.re := by
      rw [← trace_ind_mul_eq_conj]
      exact re_trace_ind_mul_le_trace _ hρ
    exact mul_le_mul_of_nonneg_left hτρ (mul_nonneg (Nat.cast_nonneg P) hr)

/-- **The serial layer bound**: the `P` framed calls `wireOp j (portOp C read)` in sequence on one
shared table (`serialOp`), on any positive semidefinite `ρ`. -/
theorem rpow_inv_two_potential_serialOp_le (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {r : ℝ} (hr : 0 ≤ r) (hs : ScalarFresh C read bad r)
    {ρ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hρ : ρ.PosSemidef) :
    QuantumRuntime.potential (ind fun s : S ↦ ∃ z, bad z s)
        (MatrixMap.conj (serialOp (P := P) (E := E) (portOp C read) P) ρ) ^ (2⁻¹ : ℝ) ≤
      QuantumRuntime.potential (ind fun s : S ↦ ∃ z, bad z s) ρ ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal ((P : ℝ) * r) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  rw [serialOp_portOp_full hC read]
  exact rpow_inv_two_potential_layerOp_le C read bad hC hCh hloc hr hs hρ

end core

/-! ## The hardwired `h` port with frozen cell targets -/

section hardwired

open Quantum.Sponge Quantum.Qrom

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]

/-- The lookup of the `h` port: the hardwired value, else the decompressed database entry. -/
def hRead (s : HwReg X Z M) (z : Z) : X := (s.2.1.1 z).getD (s.1.1.lookup z)

/-- The `h` port of the hardwired runtime is a port `(1 ⊗ C) T (1 ⊗ C)` with `C = compressReg`. -/
theorem spongeHardwired_U_h (W₀ : Hw X Z) (m₀ : M) :
    (spongeHardwired X Z W₀ m₀).U .h = portOp (compressReg X Z M) hRead :=
  rfl

/-- The cell `z` of `h` holds a value in its frozen target. -/
def cellBad (tgt : Hw X Z → M → Z → Set X) (z : Z) (s : HwReg X Z M) : Prop :=
  ∃ y, unionH s z = some y ∧ y ∈ tgt s.2.1 s.2.2 z

theorem hwProjector_cellTargetBad (tgt : Hw X Z → M → Z → Set X) :
    hwProjector (CellTargetBad tgt) = ind fun s : HwReg X Z M ↦ ∃ z, cellBad tgt z s := by
  ext s' s
  by_cases he : s' = s
  · subst he
    by_cases hb : s' ∈ CellTargetBad tgt
    · have hb' : ∃ z, cellBad tgt z s' := hb
      simp [hwProjector, labelProjector, ind_apply, hb, hb']
    · have hb' : ¬ ∃ z, cellBad tgt z s' := hb
      simp [hwProjector, labelProjector, ind_apply, hb, hb']
  · simp [hwProjector, labelProjector, ind_apply, he]

/-- **Cell locality of the hardwired `h` port** for frozen targets
(`eraseCell_of_spongeHardwired_U_ne_zero`). -/
theorem cellLocal_hRead (tgt : Hw X Z → M → Z → Set X) :
    CellLocal (compressReg X Z M) hRead (cellBad tgt) := by
  intro q q' s s' h z hz
  rw [← spongeHardwired_U_h s.2.1 s.2.2] at h
  obtain ⟨hb, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero s.2.1 s.2.2 .h q q' s s' h
  have hc : s'.1.1 z = s.1.1 z := by
    have h1 := congrArg (fun D : DbReg X Z ↦ D.1 z) hD
    simpa [eraseCell, Function.update_of_ne hz] using h1
  simp only [cellBad, unionH, hb, hc]

/-- **The scalar fresh estimate of the hardwired `h` port**: a good input goes to bad weight at
most `6 ε tr σ` (`rpow_inv_two_potential_spongeHardwired_le` at the finite grade ceiling, with
zero input potential). -/
theorem scalarFresh_hRead [Nonempty X] [Nonempty Z] (tgt : Hw X Z → M → Z → Set X) {ε : ℝ≥0∞}
    (hεtop : ε ≠ ⊤) (hε : ∀ W m t, FreshBound (slice (CellTargetBad tgt) W m) t ε) :
    ScalarFresh (compressReg X Z M) hRead (cellBad tgt) (6 * ε).toReal := by
  intro σ hσ hB
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · simp [Matrix.trace]
  set N := Finset.univ.sup fun D : DbReg X Z ↦ dbGrade D
  have hg : QuerySupportedOn (fun q : spongeIn X Z .h × HwReg X Z M ↦ dbGrade q.2.1)
      (Set.Iic N) σ := fun _ _ _ ↦
    ⟨Finset.le_sup (f := fun D : DbReg X Z ↦ dbGrade D) (Finset.mem_univ _),
      Finset.le_sup (f := fun D : DbReg X Z ↦ dbGrade D) (Finset.mem_univ _)⟩
  have h := rpow_inv_two_potential_spongeHardwired_le (CellTargetBad tgt)
    (fun W m ↦ upClosed_slice_cellTargetBad W m) hεtop (fun W m ↦ hε W m (N + 1))
    (Database.empty, Database.empty, Database.empty) m₀ .h hσ hg
  have hpot : ∀ τ : Matrix ((Z × X) × HwReg X Z M) ((Z × X) × HwReg X Z M) ℂ,
      QuantumRuntime.potential (hwProjector (CellTargetBad tgt)) τ =
        ENNReal.ofReal (badQ (cellBad tgt) * τ).trace.re := fun τ ↦ by
    rw [hwProjector_cellTargetBad, potential_ind_eq]
  rw [spongeHardwired_U_h] at h
  erw [hpot, hpot, hB] at h
  rw [Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_pos (by norm_num), zero_add,
    ENNReal.rpow_le_rpow_iff (by norm_num)] at h
  have htr : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.trace_nonneg).1
  rw [← ENNReal.ofReal_toReal (a := 6 * ε) (ENNReal.mul_ne_top (by norm_num) hεtop),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg htr)).mp h

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The `6 P ε` layer bound for the hardwired `h` port with frozen cell targets.** For `P`
framed calls of `h`, in sequence on the one shared hardwired register, every `W₀`, `m₀`, every
spectator `E` and every positive semidefinite `ρ`:

`√mass(V ρ V†) ≤ √mass(ρ) + √(6 P ε tr ρ)`,

`mass` the weight of `CellTargetBad tgt` and `ε` the fresh bound of every slice. No hypothesis on
the addresses, the grades or the support; `P = 0` is included. -/
theorem rpow_inv_two_potential_serialOp_cellTargetBad_le [Nonempty X] [Nonempty Z]
    (tgt : Hw X Z → M → Z → Set X) {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤)
    (hε : ∀ W m t, FreshBound (slice (CellTargetBad tgt) W m) t ε) (W₀ : Hw X Z) (m₀ : M)
    {ρ : Matrix (Lane P Z X E × HwReg X Z M) (Lane P Z X E × HwReg X Z M) ℂ}
    (hρ : ρ.PosSemidef) :
    QuantumRuntime.potential (hwProjector (CellTargetBad tgt))
        (MatrixMap.conj (serialOp (P := P) (E := E) ((spongeHardwired X Z W₀ m₀).U .h) P) ρ) ^
          (2⁻¹ : ℝ) ≤
      QuantumRuntime.potential (hwProjector (CellTargetBad tgt)) ρ ^ (2⁻¹ : ℝ) +
        ((P : ℝ≥0∞) * (6 * ε) * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_potential_serialOp_le (P := P) (E := E) (compressReg X Z M) hRead
    (cellBad tgt) compressReg_mul_self conjTranspose_compressReg (cellLocal_hRead tgt)
    ENNReal.toReal_nonneg (scalarFresh_hRead tgt hεtop hε) hρ
  rw [hwProjector_cellTargetBad, spongeHardwired_U_h]
  refine h.trans_eq ?_
  congr 2
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg P), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by norm_num) hεtop)]

end hardwired

end Quantum.Parallel

end
