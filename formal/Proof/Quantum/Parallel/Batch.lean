module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Runtime

@[expose] public section

/-!
# One batched query to a hardwired port

A batch of `P` simultaneous queries to a port of the hardwired runtime is one register holding the
address tuple `a : Fin P → A` and the response tuple `y : Fin P → Y`. Every lane reads the **same**
decompressed table through `read`; the batched operator is the port of the vector read
`batchRead read P` (`hwPort`, a unitary by `hwPort_mem_unitaryGroup`).

* **Product identity** (`hwPort_add`, `hwPort_prefixRead_succ`, `hwPort_prefixRead_of_le`): ports
  of sums of reads are products of ports, because the compression `C` of the shared database is an
  involution: `C T C · C T' C = C (T T') C`. The lane operators `hwPort (laneRead read j)` commute
  (`hwPort_mul_comm`), even at repeated addresses, and applying them one after the other in lane
  order (`prefixRead`) gives the batched operator after the last lane. No copy of the database
  is made per lane.
* **A lane is the framed scalar port** (`submatrix_hwPort_kronecker_one`, `submatrix_lane`): the
  scalar port of `read`, framed by the other lanes and relabelled by `laneEquiv j`, which moves
  lane `j` into the query position, is the lane operator `hwPort (laneRead read j)`.
* **Width zero** (`hwPort_batchRead_zero`): the empty batch is the identity.
-/

open Matrix
open scoped Kronecker

namespace Quantum.Parallel

open Quantum Quantum.Sponge

/-! ## Reads of a batch -/

section reads

variable {T A Y : Type} [AddCommGroup Y]

/-- The read of a batch: lane `j` reads `read t` at its own address. -/
def batchRead (read : T → A → Y) (P : ℕ) : T → (Fin P → A) → Fin P → Y :=
  fun t a j ↦ read t (a j)

/-- The read of lane `j` alone: the other lanes read `0`. -/
def laneRead {P : ℕ} (read : T → A → Y) (j : Fin P) : T → (Fin P → A) → Fin P → Y :=
  fun t a ↦ Pi.single j (read t (a j))

/-- The read of the lanes below `k`: the other lanes read `0`. -/
def prefixRead (read : T → A → Y) (P k : ℕ) : T → (Fin P → A) → Fin P → Y :=
  fun t a j ↦ if (j : ℕ) < k then read t (a j) else 0

theorem prefixRead_zero (read : T → A → Y) (P : ℕ) : prefixRead read P 0 = 0 := by
  funext t a j
  simp [prefixRead]

theorem prefixRead_succ (read : T → A → Y) {P k : ℕ} (hk : k < P) :
    prefixRead read P (k + 1) = prefixRead read P k + laneRead read ⟨k, hk⟩ := by
  funext t a j
  simp only [prefixRead, laneRead, Pi.add_apply]
  by_cases hj : (j : ℕ) = k
  · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj
    simp
  · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hj (congrArg Fin.val h)
    simp only [Pi.single_apply, hne, ↓reduceIte, add_zero]
    split_ifs <;> first | rfl | omega

theorem prefixRead_of_le (read : T → A → Y) {P k : ℕ} (hk : P ≤ k) :
    prefixRead read P k = batchRead read P := by
  funext t a j
  simp [prefixRead, batchRead, lt_of_lt_of_le j.isLt hk]

/-- The empty batch reads nothing. -/
theorem batchRead_zero (read : T → A → Y) : batchRead read 0 = 0 := by
  funext t a j
  exact j.elim0

end reads

/-! ## Table oracles of sums -/

section table

variable {T A Y : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Fintype Y]
  [DecidableEq Y] [AddCommGroup Y]

/-- The table oracle of a sum of reads is the product of the table oracles. -/
theorem tableOracle_add (r r' : T → A → Y) :
    tableOracle (r + r') = tableOracle r * tableOracle r' := by
  rw [tableOracle, tableOracle, tableOracle, ← basisMatrix_comp]
  congr 1
  funext p
  obtain ⟨⟨a, y⟩, t⟩ := p
  show ((a, y + (r t a + r' t a)), t) = ((a, y + r' t a + r t a), t)
  rw [show y + (r t a + r' t a) = y + r' t a + r t a by abel]

/-- The table oracle of the zero read is the identity. -/
theorem tableOracle_zero : tableOracle (0 : T → A → Y) = 1 := by
  rw [tableOracle]
  convert basisMatrix_id
  funext p
  obtain ⟨⟨a, y⟩, t⟩ := p
  show ((a, y + 0), t) = ((a, y), t)
  rw [add_zero]

end table

/-! ## Ports of sums of reads -/

section port

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [AddCommGroup Y] in
theorem one_kronecker_compressReg_mul_self :
    ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) *
      ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]

/-- **Ports of sums are products.** The compression of the shared database is an involution, so
the conjugated table oracles multiply as the table oracles do. -/
theorem hwPort_add (r r' : HwReg X Z M → A → Y) : hwPort (r + r') = hwPort r * hwPort r' := by
  rw [hwPort, hwPort, hwPort, tableOracle_add]
  have hCC := one_kronecker_compressReg_mul_self (X := X) (Z := Z) (M := M) (A := A) (Y := Y)
  set C := (1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M
  calc C * (tableOracle r * tableOracle r') * C
      = C * tableOracle r * (C * C) * tableOracle r' * C := by
        rw [hCC, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The port of the zero read is the identity. -/
theorem hwPort_zero : hwPort (0 : HwReg X Z M → A → Y) = 1 := by
  rw [hwPort, tableOracle_zero, Matrix.mul_one, one_kronecker_compressReg_mul_self]

/-- Ports commute: they read the same database into the response register. -/
theorem hwPort_mul_comm (r r' : HwReg X Z M → A → Y) :
    hwPort r * hwPort r' = hwPort r' * hwPort r := by
  rw [← hwPort_add, ← hwPort_add, add_comm]

/-- The port of a sum of a list of reads is the product of their ports. -/
theorem hwPort_list_sum (l : List (HwReg X Z M → A → Y)) :
    hwPort l.sum = (l.map hwPort).prod := by
  induction l with
  | nil => exact hwPort_zero
  | cons r l ih => rw [List.sum_cons, hwPort_add, ih, List.map_cons, List.prod_cons]

/-! ## The batch as lanes one after the other -/

variable (read : HwReg X Z M → A → Y)

/-- No lane has been applied. -/
theorem hwPort_prefixRead_zero (P : ℕ) : hwPort (prefixRead read P 0) = 1 := by
  rw [prefixRead_zero, hwPort_zero]

/-- **Applying lane `k` after the lanes below it.** -/
theorem hwPort_prefixRead_succ {P k : ℕ} (hk : k < P) :
    hwPort (prefixRead read P (k + 1)) =
      hwPort (laneRead read ⟨k, hk⟩) * hwPort (prefixRead read P k) := by
  rw [prefixRead_succ read hk, hwPort_add, hwPort_mul_comm]

/-- **The product identity.** After every lane, the lanes applied one after the other are the
batched operator. -/
theorem hwPort_prefixRead_of_le {P k : ℕ} (hk : P ≤ k) :
    hwPort (prefixRead read P k) = hwPort (batchRead read P) := by
  rw [prefixRead_of_le read hk]

/-- **Width zero.** The empty batch is the identity. -/
theorem hwPort_batchRead_zero : hwPort (batchRead read 0) = 1 := by
  rw [batchRead_zero, hwPort_zero]

/-- The batched operator is unitary. -/
theorem hwPort_batchRead_mem_unitaryGroup (P : ℕ) :
    hwPort (batchRead read P) ∈ unitaryGroup (((Fin P → A) × (Fin P → Y)) × HwReg X Z M) ℂ :=
  hwPort_mem_unitaryGroup _

end port

/-! ## A lane is the framed scalar port -/

section frame

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  {A' Y' E : Type} [Fintype A'] [DecidableEq A'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
  [Fintype E] [DecidableEq E]

/-- **A framed port is a port.** If the relabelling `ℓ` of the query register intertwines the
oracle permutations of `read'` and of `read` framed by `E`, the port of `read` framed by `E` and
relabelled as a call through `ℓ` is the port of `read'`. -/
theorem submatrix_hwPort_kronecker_one (ℓ : A' × Y' ≃ (A × Y) × E)
    (read : HwReg X Z M → A → Y) (read' : HwReg X Z M → A' → Y')
    (hℓ : ∀ s m, ℓ (oracleEquiv (read' s) m) = (oracleEquiv (read s) (ℓ m).1, (ℓ m).2)) :
    (hwPort read ⊗ₖ (1 : Matrix E E ℂ)).submatrix
        (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M))
        (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M)) = hwPort read' := by
  have hk : hwPort read ⊗ₖ (1 : Matrix E E ℂ) =
      ((((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) ⊗ₖ (1 : Matrix E E ℂ)) *
        (tableOracle read ⊗ₖ (1 : Matrix E E ℂ))) *
        (((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) ⊗ₖ (1 : Matrix E E ℂ)) := by
    rw [hwPort, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hC : (((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) ⊗ₖ
      (1 : Matrix E E ℂ)).submatrix (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M))
        (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M)) =
      (1 : Matrix (A' × Y') (A' × Y') ℂ) ⊗ₖ compressReg X Z M := by
    ext ⟨m, s⟩ ⟨m', s'⟩
    simp only [submatrix_apply, QuantumRuntime.queryEquivIn_apply, kroneckerMap_apply]
    by_cases h : m = m'
    · subst h
      simp
    · have h' : ℓ m ≠ ℓ m' := ℓ.injective.ne h
      by_cases h1 : (ℓ m).1 = (ℓ m').1
      · have h2 : (ℓ m).2 ≠ (ℓ m').2 := fun h2 ↦ h' (Prod.ext h1 h2)
        simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h2]
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h1]
  have hT : (tableOracle read ⊗ₖ (1 : Matrix E E ℂ)).submatrix
      (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M))
      (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M)) = tableOracle read' := by
    ext ⟨m, s⟩ ⟨m', s'⟩
    simp only [submatrix_apply, QuantumRuntime.queryEquivIn_apply, kroneckerMap_apply,
      tableOracle_apply, tableOracleEquiv_apply, Matrix.one_apply, Prod.mk.injEq]
    have key : m = oracleEquiv (read' s') m' ↔
        (ℓ m).1 = oracleEquiv (read s') (ℓ m').1 ∧ (ℓ m).2 = (ℓ m').2 := by
      rw [← ℓ.apply_eq_iff_eq, hℓ, Prod.ext_iff]
    simp only [key]
    by_cases h1 : (ℓ m).1 = oracleEquiv (read s') (ℓ m').1 <;>
      by_cases h2 : (ℓ m).2 = (ℓ m').2 <;> by_cases hs : s = s' <;> simp [h1, h2, hs]
  rw [hk, ← submatrix_mul_equiv _ _ _ (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M)) _,
    ← submatrix_mul_equiv _ _ _ (QuantumRuntime.queryEquivIn ℓ (HwReg X Z M)) _, hC, hT]
  rfl

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
/-- Lane `j` of a batch moved into the query position; the other lanes are the frame. -/
def laneEquiv {P : ℕ} (j : Fin P) :
    (Fin P → A) × (Fin P → Y) ≃ (A × Y) × ({i // i ≠ j} → A × Y) :=
  (Equiv.arrowProdEquivProdArrow (Fin P) (fun _ ↦ A) (fun _ ↦ Y)).symm.trans
    (Equiv.piSplitAt j fun _ ↦ A × Y)

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem laneEquiv_apply {P : ℕ} (j : Fin P) (m : (Fin P → A) × (Fin P → Y)) :
    laneEquiv j m = ((m.1 j, m.2 j), fun i : {i // i ≠ j} ↦ (m.1 i, m.2 i)) :=
  rfl

omit [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] in
/-- The lane read intertwines with the scalar read through `laneEquiv`. -/
theorem laneEquiv_oracleEquiv {P : ℕ} (j : Fin P) (r : A → Y) (m : (Fin P → A) × (Fin P → Y)) :
    laneEquiv j (oracleEquiv (fun a ↦ Pi.single j (r (a j))) m) =
      (oracleEquiv r (laneEquiv j m).1, (laneEquiv j m).2) := by
  obtain ⟨a, y⟩ := m
  rw [laneEquiv_apply, laneEquiv_apply]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp
  · simp [i.2]

/-- **A lane is the framed scalar port.** The scalar port of `read` on lane `j`, framed by the
other lanes, is the lane operator `hwPort (laneRead read j)` on the batch register. -/
theorem submatrix_lane {P : ℕ} (read : HwReg X Z M → A → Y) (j : Fin P) :
    (hwPort read ⊗ₖ (1 : Matrix ({i // i ≠ j} → A × Y) ({i // i ≠ j} → A × Y) ℂ)).submatrix
        (QuantumRuntime.queryEquivIn (laneEquiv j) (HwReg X Z M))
        (QuantumRuntime.queryEquivIn (laneEquiv j) (HwReg X Z M)) =
      hwPort (laneRead read j) :=
  submatrix_hwPort_kronecker_one (laneEquiv j) read (laneRead read j)
    fun s m ↦ laneEquiv_oracleEquiv j (read s) m

end frame

end Quantum.Parallel

end
