module

public import Proof.Quantum.Parallel.AddressBlocks

@[expose] public section

/-!
# Exact collapse of repeated addresses by response subtraction

For an address tuple `a : Fin P → A` let `rep a j` be the first wire with the address of `j`. The
*response subtraction* `F` keeps the response of a representative and replaces every other
response `y j` by `y j - y (rep a j)`. It is a permutation of the layer register controlled on the
addresses (which it keeps), acting only on the responses: no measurement, classifier or sorting is
inserted, and a coherent superposition of equality patterns is handled at once.

Translating every wire by one value per address and subtracting gives the translation of the
representatives only: `F ∘ S_c = S_{F c} ∘ F` (`subFun_shiftFun`), where `F c` subtracts the
representative's translation (`collapse`). For the full layer `c = allRead read` the repeated
lookups of one cell cancel exactly (`collapse_allRead`):

`F · layerOp C (allRead read) = layerOp C (repRead read) · F`  (`subOp_mul_layerOp_allRead`),

where `repRead read` translates the representatives only. `F` commutes with the table involution
and keeps the addresses and the table register, so with every projector of the addresses and the
table. This is valid for empty, populated and hardwired cells and for entangled response wires.
-/

open Matrix
open scoped Kronecker

namespace Quantum.Parallel

open Quantum

/-! ## Representatives -/

section rep

variable {P : ℕ} {A : Type} [DecidableEq A]

/-- The first wire with the address of wire `j`. -/
def rep (a : Fin P → A) (j : Fin P) : Fin P :=
  (Finset.univ.filter fun i ↦ a i = a j).min' ⟨j, by simp⟩

theorem apply_rep (a : Fin P → A) (j : Fin P) : a (rep a j) = a j :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i ↦ a i = a j) ⟨j, by simp⟩)).2

theorem rep_eq_rep_iff {a : Fin P → A} {i j : Fin P} : rep a i = rep a j ↔ a i = a j := by
  constructor
  · intro h
    calc a i = a (rep a i) := (apply_rep a i).symm
      _ = a (rep a j) := by rw [h]
      _ = a j := apply_rep a j
  · intro h
    simp only [rep]
    congr 1
    ext k
    simp [h]

theorem rep_rep (a : Fin P → A) (j : Fin P) : rep a (rep a j) = rep a j :=
  rep_eq_rep_iff.mpr (apply_rep a j)

/-- Two representatives with the same address are the same wire. -/
theorem eq_of_rep {a : Fin P → A} {i j : Fin P} (hi : rep a i = i) (hj : rep a j = j)
    (h : a i = a j) : i = j := by
  rw [← hi, ← hj]
  exact rep_eq_rep_iff.mpr h

/-! ## Subtracting the representative's response -/

variable {Y : Type} [AddCommGroup Y]

/-- Subtract from every non-representative the value of its representative. -/
def subRep (a : Fin P → A) (y : Fin P → Y) : Fin P → Y :=
  fun k ↦ y k - if rep a k = k then 0 else y (rep a k)

/-- Add back the value of the representative. -/
def addRep (a : Fin P → A) (y : Fin P → Y) : Fin P → Y :=
  fun k ↦ y k + if rep a k = k then 0 else y (rep a k)

theorem addRep_subRep (a : Fin P → A) (y : Fin P → Y) : addRep a (subRep a y) = y := by
  funext k
  by_cases hk : rep a k = k
  · simp [addRep, subRep, hk]
  · simp [addRep, subRep, hk, rep_rep]

theorem subRep_addRep (a : Fin P → A) (y : Fin P → Y) : subRep a (addRep a y) = y := by
  funext k
  by_cases hk : rep a k = k
  · simp [addRep, subRep, hk]
  · simp [addRep, subRep, hk, rep_rep]

theorem subRep_add (a : Fin P → A) (y z : Fin P → Y) :
    subRep a (y + z) = subRep a y + subRep a z := by
  funext k
  by_cases hk : rep a k = k
  · simp [subRep, hk]
  · simp only [subRep, hk, ↓reduceIte, Pi.add_apply]
    abel

end rep

/-! ## The response subtraction on the layer -/

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [AddCommGroup Y]

/-- The responses of the wires. -/
def resp (x : Lane P A Y E) : Fin P → Y := fun k ↦ (x.1 k).2

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]
  [AddCommGroup Y] in
theorem lane_ext {x x' : Lane P A Y E} (ha : addr x = addr x') (hy : resp x = resp x')
    (he : x.2 = x'.2) : x = x' :=
  Prod.ext (funext fun k ↦ Prod.ext (congrFun ha k) (congrFun hy k)) he

/-- A lane with the given addresses and responses. -/
def mkLane (a : Fin P → A) (y : Fin P → Y) (e : E) : Lane P A Y E := (fun k ↦ (a k, y k), e)

/-- The response subtraction on the program side. -/
def subLane (x : Lane P A Y E) : Lane P A Y E := mkLane (addr x) (subRep (addr x) (resp x)) x.2

/-- Its inverse. -/
def addLane (x : Lane P A Y E) : Lane P A Y E := mkLane (addr x) (addRep (addr x) (resp x)) x.2

/-- **The response subtraction**, a permutation of the program side controlled on the addresses. -/
def subEquiv : Equiv.Perm (Lane P A Y E) where
  toFun := subLane
  invFun := addLane
  left_inv x := lane_ext rfl (addRep_subRep (addr x) (resp x)) rfl
  right_inv x := lane_ext rfl (subRep_addRep (addr x) (resp x)) rfl

/-- The response subtraction on the whole layer register. -/
def subOp : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  basisMatrix (Prod.map (subEquiv (P := P) (A := A) (Y := Y) (E := E)) (id : S → S))

/-- `F c`: the translation `c` with the representative's translation subtracted. -/
def collapse (c : (Fin P → A) → S → Fin P → Y) : (Fin P → A) → S → Fin P → Y :=
  fun a s ↦ subRep a (c a s)

/-- The lookup of its own address on every representative wire, zero on the others. -/
def repRead (read : S → A → Y) : (Fin P → A) → S → Fin P → Y :=
  fun a s k ↦ if rep a k = k then read s (a k) else 0

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype S]
  [DecidableEq S] in
/-- **The repeated lookups of one cell cancel exactly.** -/
theorem collapse_allRead (read : S → A → Y) :
    collapse (P := P) (allRead read) = repRead read := by
  funext a s k
  by_cases hk : rep a k = k
  · simp [collapse, subRep, allRead, repRead, hk]
  · simp [collapse, subRep, allRead, repRead, hk, apply_rep]

omit [Fintype A] [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype S]
  [DecidableEq S] in
theorem subFun_shiftFun (c : (Fin P → A) → S → Fin P → Y) (ω : Lane P A Y E × S) :
    Prod.map (subEquiv (P := P) (A := A) (Y := Y) (E := E)) id (shiftFun c ω) =
      shiftFun (collapse c) (Prod.map subEquiv id ω) := by
  refine Prod.ext (lane_ext rfl ?_ rfl) rfl
  change subRep (addr ω.1) (resp ω.1 + c (addr ω.1) ω.2) =
    subRep (addr ω.1) (resp ω.1) + subRep (addr ω.1) (c (addr ω.1) ω.2)
  exact subRep_add _ _ _

/-- **Response subtraction intertwines the translations**: `F · S_c = S_{F c} · F`. -/
theorem subOp_mul_shiftOp (c : (Fin P → A) → S → Fin P → Y) :
    subOp (P := P) (A := A) (Y := Y) (E := E) (S := S) * shiftOp c =
      shiftOp (collapse c) * subOp := by
  rw [subOp, shiftOp, shiftOp, ← basisMatrix_comp, ← basisMatrix_comp]
  congr 1
  funext ω
  exact subFun_shiftFun c ω

theorem subOp_mul_liftC (C : Matrix S S ℂ) :
    subOp (P := P) (A := A) (Y := Y) (E := E) * liftC C = liftC C * subOp := by
  rw [subOp, ← basisMatrix_kronecker_one, liftC, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- `F · layerOp C c = layerOp C (F c) · F`. -/
theorem subOp_mul_layerOp (C : Matrix S S ℂ) (c : (Fin P → A) → S → Fin P → Y) :
    subOp (P := P) (A := A) (Y := Y) (E := E) * layerOp C c = layerOp C (collapse c) * subOp := by
  rw [layerOp, layerOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, subOp_mul_liftC,
    Matrix.mul_assoc (liftC C), subOp_mul_shiftOp, ← Matrix.mul_assoc, Matrix.mul_assoc _ subOp,
    subOp_mul_liftC, ← Matrix.mul_assoc]

/-- **The full layer collapses to one call per distinct address.** -/
theorem subOp_mul_layerOp_allRead (C : Matrix S S ℂ) (read : S → A → Y) :
    subOp (P := P) (A := A) (Y := Y) (E := E) * layerOp C (allRead read) =
      layerOp C (repRead read) * subOp := by
  rw [subOp_mul_layerOp, collapse_allRead]

theorem conjTranspose_subOp_mul_self :
    (subOp (P := P) (A := A) (Y := Y) (E := E) (S := S))ᴴ * subOp = 1 :=
  conjTranspose_basisMatrix_mul_self (Equiv.prodCongr subEquiv (Equiv.refl S)).injective

theorem subOp_mul_conjTranspose_self :
    subOp (P := P) (A := A) (Y := Y) (E := E) (S := S) * (subOp)ᴴ = 1 := by
  have h := conjTranspose_basisMatrix_equiv (Equiv.prodCongr (subEquiv (P := P) (A := A) (Y := Y)
    (E := E)) (Equiv.refl S))
  change subOp * (basisMatrix (Equiv.prodCongr subEquiv (Equiv.refl S)))ᴴ = 1
  rw [h, subOp, show (Prod.map (subEquiv (P := P) (A := A) (Y := Y) (E := E)) (id : S → S)) =
    (Equiv.prodCongr subEquiv (Equiv.refl S) : _ → _) from rfl, ← basisMatrix_comp]
  rw [show ((Equiv.prodCongr subEquiv (Equiv.refl S) : _ → _) ∘
      (Equiv.prodCongr subEquiv (Equiv.refl S)).symm) = id from
    funext fun ω ↦ Equiv.apply_symm_apply _ ω, basisMatrix_id]

/-- The response subtraction keeps the addresses and the table register. -/
theorem keeps_subOp :
    Keeps (subOp (P := P) (A := A) (Y := Y) (E := E) (S := S)) fun ω ↦ (addr ω.1, ω.2) := by
  intro ω ω' h
  rw [subOp, basisMatrix_apply] at h
  split_ifs at h with he
  · rw [he]
    rfl
  · exact absurd rfl h

end Quantum.Parallel

end
