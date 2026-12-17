module

public import Proof.Qrpm.Assembly.FullPrior

@[expose] public section

/-!
# Weighted cell grades of runtime 2 with record ports

`FullPrior.fullGrade` counts every live cell and every hardwired cell off the structural sets. Here
each cell carries a natural weight (`Weights`): the grade of a register is the sum of the weights of
its occupied live cells and of its occupied hardwired cells off the excluded sets
(`weightGrade`).

* `growth`: if every weight is at most `c`, the weighted grade is a `Stopped.Prior.Growth` charge of
  `runtimeR` with cost `c * fullCost`: `c` on every sponge and read port, `c` on a program port off
  the excluded sets, `0` on an excluded program port and on every record port. No assumption on the
  adversary, the workspace or the memory.
* `weightGrade_init`: the initial register has weighted grade `0`.
-/

open Finset Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Scan

open Stopped _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly.PriorGrade
  leanSphincs.QuantumGame.Qrpm.FullPrior

open Stopped.Grades (supp)

/-! ## One weighted database -/

section db

variable {A Y : Type} [Fintype A] [DecidableEq A]

/-- The weighted occupied cells of a database off the excluded cells `E`. -/
def wGrade (w : A → ℕ) (E : Finset A) (D : Database A Y) : ℕ := ∑ a ∈ supp D \ E, w a

theorem sum_insert_le (w : A → ℕ) (s : Finset A) (z : A) :
    ∑ a ∈ insert z s, w a ≤ ∑ a ∈ s, w a + w z := by
  by_cases hz : z ∈ s
  · rw [insert_eq_of_mem hz]
    exact Nat.le_add_right _ _
  · rw [sum_insert hz, Nat.add_comm]

theorem wGrade_update_le (w : A → ℕ) (E : Finset A) (D : Database A Y) (z : A) (u : Option Y) :
    wGrade w E (Function.update D z u) ≤ wGrade w E D + w z := by
  unfold wGrade
  refine (sum_le_sum_of_subset (fun a ha ↦ ?_)).trans (sum_insert_le w _ z)
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
  rcases mem_insert.mp (Stopped.Grades.supp_update_subset D z u h₁) with h | h
  · exact h ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h, h₂⟩)

theorem wGrade_update_of_mem (w : A → ℕ) {E : Finset A} (D : Database A Y) {z : A} (hz : z ∈ E)
    (u : Option Y) : wGrade w E (Function.update D z u) ≤ wGrade w E D := by
  unfold wGrade
  refine sum_le_sum_of_subset fun a ha ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
  rcases mem_insert.mp (Stopped.Grades.supp_update_subset D z u h₁) with h | h
  · exact absurd (h ▸ hz) h₂
  · exact mem_sdiff.mpr ⟨h, h₂⟩

theorem wGrade_update_none_le (w : A → ℕ) (E : Finset A) (D : Database A Y) (z : A) :
    wGrade w E (Function.update D z none) ≤ wGrade w E D := by
  unfold wGrade
  refine sum_le_sum_of_subset fun a ha ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, h₂⟩
  have h₁' := (mem_filter.mp h₁).2
  by_cases haz : a = z
  · subst haz
    simp at h₁'
  · rwa [Function.update_of_ne haz] at h₁'

theorem wGrade_le_of_eq_off (w : A → ℕ) (E : Finset A) {D D' : Database A Y} {z : A}
    (h : ∀ x, x ≠ z → D' x = D x) : wGrade w E D' ≤ wGrade w E D + w z := by
  have hD : D' = Function.update D z (D' z) := by
    funext x
    by_cases hx : x = z
    · subst hx
      simp
    · rw [Function.update_of_ne hx, h x hx]
  rw [hD]
  exact wGrade_update_le w E D z _

/-- Changing one cell costs its weight, nothing on an excluded cell. -/
theorem wGrade_update_le_cellCost {c : ℕ} (w : A → ℕ) (hw : ∀ a, w a ≤ c) (E : Finset A)
    (D : Database A Y) (z : A) (u : Option Y) :
    wGrade w E (Function.update D z u) ≤ wGrade w E D + c * Qrom.Assembly.PriorGrade.cellCost E z := by
  unfold Qrom.Assembly.PriorGrade.cellCost
  split_ifs with hz
  · rw [Nat.mul_zero, Nat.add_zero]
    exact wGrade_update_of_mem w D hz u
  · rw [Nat.mul_one]
    exact (wGrade_update_le w E D z u).trans (Nat.add_le_add_left (hw z) _)

theorem wGrade_empty (w : A → ℕ) (E : Finset A) : wGrade w E (Database.empty : Database A Y) = 0 :=
  sum_eq_zero fun a ha ↦ by
    have := (mem_filter.mp (mem_sdiff.mp ha).1).2
    simp [Database.empty_apply] at this

theorem wGrade_le_mul_dbGrade {c : ℕ} (w : A → ℕ) (hw : ∀ a, w a ≤ c) (E : Finset A)
    (D : Database A Y) : wGrade w E D ≤ c * Stopped.Grades.dbGrade E D := by
  unfold wGrade Stopped.Grades.dbGrade Stopped.Grades.grade
  refine (sum_le_sum fun a _ ↦ hw a).trans_eq ?_
  rw [sum_const, smul_eq_mul, Nat.mul_comm]

end db

/-! ## The register -/

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Cell weights of the three databases. -/
structure Weights (X Z : Type) where
  h : Z → ℕ
  k : X → ℕ
  k' : X → ℕ

/-- Every weight is at most `c`. -/
def Weights.Le (ω : Weights X Z) (c : ℕ) : Prop :=
  (∀ z, ω.h z ≤ c) ∧ (∀ x, ω.k x ≤ c) ∧ ∀ x, ω.k' x ≤ c

variable (ω : Weights X Z) (Hh : Finset Z) (Hk Hk' : Finset X)

/-- The weighted occupied cells of the three live databases. -/
def regW (D : DbReg X Z) : ℕ := wGrade ω.h ∅ D.1 + wGrade ω.k ∅ D.2.1 + wGrade ω.k' ∅ D.2.2

/-- The weighted occupied hardwired cells off the excluded cells `Hh`, `Hk`, `Hk'`. -/
def hwW (W : Hw X Z) : ℕ := wGrade ω.h Hh W.1 + wGrade ω.k Hk W.2.1 + wGrade ω.k' Hk' W.2.2

/-- **The weighted grade** of a register. -/
def weightGrade {N : Type} (s : HwReg X Z N) : ℕ := regW ω s.1 + hwW ω Hh Hk Hk' s.2.1

variable {ω} {c : ℕ}

theorem regW_le_of_eraseCell (hω : ω.Le c) (i : SpongePort) (a : spongeIn X Z i) {D D' : DbReg X Z}
    (h : eraseCell i a D' = eraseCell i a D) : regW ω D' ≤ regW ω D + c := by
  obtain ⟨dh', dk', dk₂'⟩ := D'
  obtain ⟨dh, dk, dk₂⟩ := D
  cases i <;> simp only [eraseCell, Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    unfold regW <;> dsimp only
  · have := wGrade_le_of_eq_off ω.h ∅ (eq_off_of_update_none_eq h₁)
    have := hω.1 (a : Z × X).1
    rw [h₂, h₃]
    omega
  · have := wGrade_le_of_eq_off ω.k ∅ (eq_off_of_update_none_eq h₂)
    have := hω.2.1 (a : X × Z).1
    rw [h₁, h₃]
    omega
  · have := wGrade_le_of_eq_off ω.k' ∅ (eq_off_of_update_none_eq h₃)
    have := hω.2.2 (a : X × Z).1
    rw [h₁, h₂]
    omega

/-- Hardwiring one cell costs at most `c` times its charge. -/
theorem hwW_progUpdate_le (hω : ω.Le c) (p : HwProg X Z) (W : Hw X Z) :
    hwW ω Hh Hk Hk' (progUpdate p W) ≤ hwW ω Hh Hk Hk' W + c * progCost Hh Hk Hk' p := by
  obtain ⟨wh, wk, wk₂⟩ := W
  cases p with
  | programH z v =>
    have := wGrade_update_le_cellCost ω.h hω.1 Hh wh z (some v)
    unfold hwW progUpdate progCost
    dsimp only
    omega
  | programK x v =>
    have := wGrade_update_le_cellCost ω.k hω.2.1 Hk wk x (some v)
    unfold hwW progUpdate progCost
    dsimp only
    omega
  | programK' x v =>
    have := wGrade_update_le_cellCost ω.k' hω.2.2 Hk' wk₂ x (some v)
    unfold hwW progUpdate progCost
    dsimp only
    omega

variable {N : Type}

theorem weightGrade_le_of_db {s s' : HwReg X Z N} {e : ℕ} (hD : regW ω s'.1 ≤ regW ω s.1 + e)
    (hW : s'.2.1 = s.2.1) : weightGrade ω Hh Hk Hk' s' ≤ weightGrade ω Hh Hk Hk' s + e := by
  unfold weightGrade
  rw [hW]
  omega

variable (ω) in
theorem weightGrade_init (m : N) :
    weightGrade ω Hh Hk Hk' (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m) :
      HwReg X Z N) = 0 := by
  change regW ω ((Database.empty, Database.empty, Database.empty) : DbReg X Z) +
    hwW ω Hh Hk Hk' ((Database.empty, Database.empty, Database.empty) : Hw X Z) = 0
  unfold regW hwW
  simp only [wGrade_empty]

/-- The weighted grade is at most `c` times the full grade. -/
theorem weightGrade_le_mul (hω : ω.Le c) (s : HwReg X Z N) :
    weightGrade ω Hh Hk Hk' s ≤ c * fullGrade Hh Hk Hk' s := by
  unfold weightGrade regW hwW fullGrade regGrade hwGrade
  have := wGrade_le_mul_dbGrade ω.h hω.1 ∅ s.1.1
  have := wGrade_le_mul_dbGrade ω.k hω.2.1 ∅ s.1.2.1
  have := wGrade_le_mul_dbGrade ω.k' hω.2.2 ∅ s.1.2.2
  have := wGrade_le_mul_dbGrade ω.h hω.1 Hh s.2.1.1
  have := wGrade_le_mul_dbGrade ω.k hω.2.1 Hk s.2.1.2.1
  have := wGrade_le_mul_dbGrade ω.k' hω.2.2 Hk' s.2.1.2.2
  simp only [Nat.mul_add]
  omega

/-! ## The growth of the weighted grade along `runtimeR` -/

variable {S : Type} [DecidableEq S] {M : Type}

/-- The charge of a port of `runtimeR`, scaled by the weight bound `c`. -/
def wCost (c : ℕ) (i : (recHwSpec X Z S M).Port) : ℕ := c * fullCost Hh Hk Hk' i

variable [Fintype S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] [Nonempty X]
  [Nonempty Z]

/-- **The weighted grade grows by `c` times the port charge** along `runtimeR`, from any operator
supported on weighted grade at most `t`. -/
theorem growth (hω : ω.Le c) (m₀ : Finset S × M) :
    Stopped.Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (weightGrade ω Hh Hk Hk')
      (wCost Hh Hk Hk' (S := S) (M := M) c) := by
  intro i r t σ hs
  rcases i with ((i | p) | p) | T
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change weightGrade ω Hh Hk Hk' s ≤ t at h
    change weightGrade ω Hh Hk Hk' s' ≤ t + c * 1
    obtain ⟨hb, -, he⟩ :=
      eraseCell_of_spongeHardwired_U_ne_zero (hwEmpty X Z) m₀ i u u' s s' hk
    have := weightGrade_le_of_db Hh Hk Hk' (regW_le_of_eraseCell hω i u he)
      (congrArg Prod.fst hb)
    omega
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ p r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change weightGrade ω Hh Hk Hk' s ≤ t at h
    change weightGrade ω Hh Hk Hk' s' ≤ t + c * 1
    have hW : s'.2.1 = s.2.1 := by
      cases p <;> simp only [hwReadKraus, readKrausH, readKrausK, readKrausK'] at hk <;>
        have := congrArg Prod.fst (clsKraus_ne_zero_cls (one_kronecker_ne_zero hk).2).2 <;>
        exact this
    obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
    obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
    refine (weightGrade_le_of_db Hh Hk Hk' (e := c) ?_ hW).trans (by omega)
    unfold regW
    dsimp only
    cases p with
    | readH z upd =>
      simp only [hwReadKraus, readKrausH] at hk
      obtain ⟨h₂, he⟩ := kronecker_one_ne_zero (clsKraus_ne_zero (one_kronecker_ne_zero hk).2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have := wGrade_le_of_eq_off ω.h ∅ (cellRead_apply_ne_zero h₂)
      have := hω.1 z
      omega
    | readK x upd =>
      simp only [hwReadKraus, readKrausK] at hk
      have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
      obtain ⟨h₂, rfl⟩ := kronecker_one_ne_zero h₁
      have := wGrade_le_of_eq_off ω.k ∅ (cellRead_apply_ne_zero h₂)
      have := hω.2.1 x
      omega
    | readK' x upd =>
      simp only [hwReadKraus, readKrausK'] at hk
      have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
      obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
      have := wGrade_le_of_eq_off ω.k' ∅ (cellRead_apply_ne_zero h₂)
      have := hω.2.2 x
      omega
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ p r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change weightGrade ω Hh Hk Hk' s ≤ t at h
    change weightGrade ω Hh Hk Hk' s' ≤ t + c * progCost Hh Hk Hk' p
    have hW : s'.2.1 = progUpdate p s.2.1 := congrArg Prod.fst (hwProgKraus_ne_zero_snd p r hk)
    have hP := hwW_progUpdate_le Hh Hk Hk' hω p s.2.1
    have hD : regW ω s'.1 ≤ regW ω s.1 := by
      obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
      obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
      unfold regW
      dsimp only
      cases p with
      | programH z v =>
        simp only [hwProgKraus, programKrausH] at hk
        obtain ⟨h₂, he⟩ := kronecker_one_ne_zero (clsKraus_ne_zero (one_kronecker_ne_zero hk).2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have := wGrade_update_none_le ω.h ∅ dh z
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
      | programK x v =>
        simp only [hwProgKraus, programKrausK] at hk
        have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
        obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
        obtain ⟨h₂, rfl⟩ := kronecker_one_ne_zero h₁
        have := wGrade_update_none_le ω.k ∅ dk x
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
      | programK' x v =>
        simp only [hwProgKraus, programKrausK'] at hk
        have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
        obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
        obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
        have := wGrade_update_none_le ω.k' ∅ dk₂ x
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
    unfold weightGrade at h ⊢
    rw [hW]
    omega
  · refine hs.conj ?_
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change weightGrade ω Hh Hk Hk' s ≤ t at h
    change weightGrade ω Hh Hk Hk' s' ≤ t + c * 0
    have hW' := congrArg Prod.fst (recKraus_ne_zero hk)
    have hW : s'.2.1 = s.2.1 := hW'
    have hD : s'.1 = s.1 := recKraus_ne_zero_fst hk
    unfold weightGrade at h ⊢
    rw [hD, hW]
    omega

/-- The initial state of `runtimeR`, next to any workspace, has weighted grade `0`. -/
theorem supportedOn_init (m₀ : Finset S × M) {A : Type} [Fintype A] [DecidableEq A]
    (σ : Matrix A A ℂ) :
    QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M) ↦ weightGrade ω Hh Hk Hk' a.2)
      (Set.Iic 0)
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  intro a b h
  change (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty),
    hwEmpty X Z, m₀) : HwReg X Z (Finset S × M))).matrix) a b ≠ 0 at h
  rw [SubState.matrix_basis, kroneckerMap_apply] at h
  have h' := right_ne_zero_of_mul h
  rw [Matrix.single_apply] at h'
  split_ifs at h' with he
  · change weightGrade ω Hh Hk Hk' a.2 ≤ 0 ∧ weightGrade ω Hh Hk Hk' b.2 ≤ 0
    rw [← he.1, ← he.2, weightGrade_init]
    exact ⟨le_rfl, le_rfl⟩
  · exact absurd rfl h'

end leanSphincs.QuantumGame.Parallel.Qrpm.Scan
