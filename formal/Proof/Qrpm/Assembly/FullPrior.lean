module

public import Proof.Qrom.Assembly.PriorGrade
public import Proof.Qrpm.Assembly.EligibleWindow

@[expose] public section

/-!
# The full record grade of runtime 2 with record ports

The record grade of `runtimeR` counting every cell of the three compressed databases and the cells
of the three hardwired databases off excluded sets `Hh, Hk, Hk'` (`fullGrade Hh Hk Hk'`).

* `growth`: the grade is a `Stopped.Prior.Growth` charge of `runtimeR` with cost `1` on every
  sponge and read port, `cellCost` of the excluded set on a program port (`progCost`), and `0` on
  every record port (`fullCost`). No assumption on the adversary, the workspace or the memory.
* `supportedOn_init`: the initial register has grade `0`.
* `prior_window_filtered`: an operator supported on grade at most `6 q + K` satisfies the size
  hypothesis of `Load.prior_window_hw`, with the live databases and the hardwired cells of the basis
  state as `D` and `W`, charged as `D` and the hardwired cells off the excluded sets (`hwCut`).
* `prior_window_full`: the instance with no excluded cell.
-/

open Finset Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumGame.Qrpm.FullPrior

open Stopped _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly.PriorGrade

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## Cells -/

theorem dbGrade_le_of_eq_off {A Y : Type} [Fintype A] [DecidableEq A] {D D' : Database A Y}
    {z : A} (h : ∀ x, x ≠ z → D' x = D x) :
    Stopped.Grades.dbGrade ∅ D' ≤ Stopped.Grades.dbGrade ∅ D + 1 := by
  have hD : D' = Function.update D z (D' z) := by
    funext x
    by_cases hx : x = z
    · subst hx
      simp
    · rw [Function.update_of_ne hx, h x hx]
  rw [hD]
  exact Stopped.Grades.dbGrade_update_le ∅ D z _

theorem eq_off_of_update_none_eq {A Y : Type} [DecidableEq A] {D D' : Database A Y} {z : A}
    (h : Function.update D' z none = Function.update D z none) :
    ∀ x, x ≠ z → D' x = D x := fun x hx ↦ by
  simpa [Function.update_of_ne hx] using congrFun h x

/-! ## The grade of the register -/

/-- The cells of the three databases of a database triple. -/
def regGrade (D : DbReg X Z) : ℕ :=
  Stopped.Grades.dbGrade ∅ D.1 + Stopped.Grades.dbGrade ∅ D.2.1 + Stopped.Grades.dbGrade ∅ D.2.2

variable (Hh : Finset Z) (Hk Hk' : Finset X)

/-- The hardwired cells off the excluded cells `Hh`, `Hk`, `Hk'`. -/
def hwGrade (W : Hw X Z) : ℕ :=
  Stopped.Grades.dbGrade Hh W.1 + Stopped.Grades.dbGrade Hk W.2.1 +
    Stopped.Grades.dbGrade Hk' W.2.2

/-- **The full grade**: every cell of the compressed databases and the hardwired cells off the
excluded cells. -/
def fullGrade {N : Type} (s : HwReg X Z N) : ℕ := regGrade s.1 + hwGrade Hh Hk Hk' s.2.1

/-- Two triples with the same erasure at a sponge query differ by at most one cell. -/
theorem regGrade_le_of_eraseCell (i : SpongePort) (a : spongeIn X Z i) {D D' : DbReg X Z}
    (h : eraseCell i a D' = eraseCell i a D) : regGrade D' ≤ regGrade D + 1 := by
  obtain ⟨dh', dk', dk₂'⟩ := D'
  obtain ⟨dh, dk, dk₂⟩ := D
  cases i <;> simp only [eraseCell, Prod.mk.injEq] at h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    unfold regGrade <;> dsimp only
  · have := dbGrade_le_of_eq_off (eq_off_of_update_none_eq h₁)
    rw [h₂, h₃]
    omega
  · have := dbGrade_le_of_eq_off (eq_off_of_update_none_eq h₂)
    rw [h₁, h₃]
    omega
  · have := dbGrade_le_of_eq_off (eq_off_of_update_none_eq h₃)
    rw [h₁, h₂]
    omega

/-- The charge of a program port: nothing on an excluded cell, else one. -/
def progCost : HwProg X Z → ℕ
  | .programH z _ => cellCost Hh z
  | .programK x _ => cellCost Hk x
  | .programK' x _ => cellCost Hk' x

/-- Hardwiring one cell costs at most its charge. -/
theorem hwGrade_progUpdate_le (c : HwProg X Z) (W : Hw X Z) :
    hwGrade Hh Hk Hk' (progUpdate c W) ≤ hwGrade Hh Hk Hk' W + progCost Hh Hk Hk' c := by
  obtain ⟨wh, wk, wk₂⟩ := W
  cases c with
  | programH z v =>
    have := dbGrade_update_le_cellCost Hh wh z (some v)
    unfold hwGrade progUpdate progCost
    dsimp only
    omega
  | programK x v =>
    have := dbGrade_update_le_cellCost Hk wk x (some v)
    unfold hwGrade progUpdate progCost
    dsimp only
    omega
  | programK' x v =>
    have := dbGrade_update_le_cellCost Hk' wk₂ x (some v)
    unfold hwGrade progUpdate progCost
    dsimp only
    omega

variable {N : Type}

theorem fullGrade_le_of_db {s s' : HwReg X Z N} {c : ℕ} (hD : regGrade s'.1 ≤ regGrade s.1 + c)
    (hW : s'.2.1 = s.2.1) : fullGrade Hh Hk Hk' s' ≤ fullGrade Hh Hk Hk' s + c := by
  unfold fullGrade
  rw [hW]
  omega

omit [DecidableEq X] [DecidableEq Z] in
theorem fullGrade_init [DecidableEq X] [DecidableEq Z] (Hh : Finset Z) (Hk Hk' : Finset X)
    (m : N) :
    fullGrade Hh Hk Hk' (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m) :
      HwReg X Z N) = 0 := by
  have h₁ := Stopped.Grades.dbGrade_le_size ∅ (Database.empty : Database Z X)
  have h₂ := Stopped.Grades.dbGrade_le_size ∅ (Database.empty : Database X Z)
  have h₃ := Stopped.Grades.dbGrade_le_size Hh (Database.empty : Database Z X)
  have h₄ := Stopped.Grades.dbGrade_le_size Hk (Database.empty : Database X Z)
  have h₅ := Stopped.Grades.dbGrade_le_size Hk' (Database.empty : Database X Z)
  rw [Database.size_empty] at h₁ h₂ h₃ h₄ h₅
  change regGrade ((Database.empty, Database.empty, Database.empty) : DbReg X Z) +
    hwGrade Hh Hk Hk' ((Database.empty, Database.empty, Database.empty) : Hw X Z) = 0
  unfold regGrade hwGrade
  dsimp only
  omega

/-! ## The growth of the grade along `runtimeR` -/

variable {S : Type} [DecidableEq S] {M : Type}

/-- The charge of a port of `runtimeR`: one on every sponge and read port, `progCost` on a
program port, nothing on a record port. -/
def fullCost : (recHwSpec X Z S M).Port → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr c) => progCost Hh Hk Hk' c
  | .inr _ => 0

variable [Fintype S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] [Nonempty X]
  [Nonempty Z]

/-- **The full grade grows by the port charge** along `runtimeR`, from any operator supported on
grade at most `t`. -/
theorem growth (m₀ : Finset S × M) :
    Stopped.Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (fullGrade Hh Hk Hk')
      (fullCost Hh Hk Hk') := by
  intro i r t σ hs
  rcases i with ((i | c) | c) | T
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change fullGrade Hh Hk Hk' s ≤ t at h
    change fullGrade Hh Hk Hk' s' ≤ t + 1
    obtain ⟨hb, -, he⟩ :=
      eraseCell_of_spongeHardwired_U_ne_zero (hwEmpty X Z) m₀ i u u' s s' hk
    have := fullGrade_le_of_db Hh Hk Hk' (regGrade_le_of_eraseCell i u he) (congrArg Prod.fst hb)
    omega
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change fullGrade Hh Hk Hk' s ≤ t at h
    change fullGrade Hh Hk Hk' s' ≤ t + 1
    have hW : s'.2.1 = s.2.1 := by
      cases c <;> simp only [hwReadKraus, readKrausH, readKrausK, readKrausK'] at hk <;>
        have := congrArg Prod.fst (clsKraus_ne_zero_cls (one_kronecker_ne_zero hk).2).2 <;>
        exact this
    obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
    obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
    refine (fullGrade_le_of_db Hh Hk Hk' (c := 1) ?_ hW).trans (by omega)
    unfold regGrade
    dsimp only
    cases c with
    | readH z upd =>
      simp only [hwReadKraus, readKrausH] at hk
      obtain ⟨h₂, he⟩ := kronecker_one_ne_zero (clsKraus_ne_zero (one_kronecker_ne_zero hk).2)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have := dbGrade_le_of_eq_off (cellRead_apply_ne_zero h₂)
      omega
    | readK x upd =>
      simp only [hwReadKraus, readKrausK] at hk
      have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
      obtain ⟨h₂, rfl⟩ := kronecker_one_ne_zero h₁
      have := dbGrade_le_of_eq_off (cellRead_apply_ne_zero h₂)
      omega
    | readK' x upd =>
      simp only [hwReadKraus, readKrausK'] at hk
      have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
      obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
      have := dbGrade_le_of_eq_off (cellRead_apply_ne_zero h₂)
      omega
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change fullGrade Hh Hk Hk' s ≤ t at h
    change fullGrade Hh Hk Hk' s' ≤ t + progCost Hh Hk Hk' c
    have hW : s'.2.1 = progUpdate c s.2.1 := congrArg Prod.fst (hwProgKraus_ne_zero_snd c r hk)
    have hP := hwGrade_progUpdate_le Hh Hk Hk' c s.2.1
    have hD : regGrade s'.1 ≤ regGrade s.1 := by
      obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
      obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
      unfold regGrade
      dsimp only
      cases c with
      | programH z v =>
        simp only [hwProgKraus, programKrausH] at hk
        obtain ⟨h₂, he⟩ := kronecker_one_ne_zero (clsKraus_ne_zero (one_kronecker_ne_zero hk).2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have := dbGrade_update_none_le ∅ dh z
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
      | programK x v =>
        simp only [hwProgKraus, programKrausK] at hk
        have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
        obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
        obtain ⟨h₂, rfl⟩ := kronecker_one_ne_zero h₁
        have := dbGrade_update_none_le ∅ dk x
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
      | programK' x v =>
        simp only [hwProgKraus, programKrausK'] at hk
        have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
        obtain ⟨rfl, h₁⟩ := one_kronecker_ne_zero h₀
        obtain ⟨rfl, h₂⟩ := one_kronecker_ne_zero h₁
        have := dbGrade_update_none_le ∅ dk₂ x
        rw [← eq_update_of_cellDiscard_ne_zero h₂] at this
        omega
    unfold fullGrade at h ⊢
    rw [hW]
    omega
  · refine hs.conj ?_
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change fullGrade Hh Hk Hk' s ≤ t at h
    change fullGrade Hh Hk Hk' s' ≤ t + 0
    have hW' := congrArg Prod.fst (recKraus_ne_zero hk)
    have hW : s'.2.1 = s.2.1 := hW'
    have hD : s'.1 = s.1 := recKraus_ne_zero_fst hk
    unfold fullGrade at h ⊢
    rw [hD, hW]
    omega

/-- The initial state of `runtimeR`, next to any workspace, has full grade `0`. -/
theorem supportedOn_init (m₀ : Finset S × M) {A : Type} [Fintype A] [DecidableEq A]
    (σ : Matrix A A ℂ) :
    QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M) ↦ fullGrade Hh Hk Hk' a.2)
      (Set.Iic 0)
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  intro a b h
  change (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty),
    hwEmpty X Z, m₀) : HwReg X Z (Finset S × M))).matrix) a b ≠ 0 at h
  rw [SubState.matrix_basis, kroneckerMap_apply] at h
  have h' := right_ne_zero_of_mul h
  rw [Matrix.single_apply] at h'
  split_ifs at h' with he
  · change fullGrade Hh Hk Hk' a.2 ≤ 0 ∧ fullGrade Hh Hk Hk' b.2 ≤ 0
    rw [← he.1, ← he.2, fullGrade_init]
    exact ⟨le_rfl, le_rfl⟩
  · exact absurd rfl h'

end generic

/-! ## The prior window on the Keccak sponge -/

section window

open Spec QuantumBridge Load Stopped.Grades

theorem dbGrade_empty_eq {A Y : Type} [Fintype A] [DecidableEq A] (D : Database A Y) :
    dbGrade ∅ D = D.size := by
  rw [Stopped.Grades.dbGrade, Stopped.Grades.grade, sdiff_empty, card_supp]

theorem size_eq_regGrade (D : DbReg X Z) : size D = regGrade D := by
  simp only [size, regGrade, dbGrade_empty_eq]

/-- On the Keccak sponge the full grade with no excluded cell is the size of the live databases
plus the size of the hardwired cells. -/
theorem fullGrade_eq_size {Mem : Type} (s : HwReg X Z Mem) :
    fullGrade ∅ ∅ ∅ s = size s.1 + size s.2.1 := by
  simp only [fullGrade, hwGrade, size_eq_regGrade, regGrade]

/-- A database with the cells of `H` emptied. -/
def cut {A Y : Type} [DecidableEq A] (H : Finset A) (D : Database A Y) : Database A Y :=
  fun x ↦ if x ∈ H then none else D x

theorem size_cut {A Y : Type} [Fintype A] [DecidableEq A] (H : Finset A) (D : Database A Y) :
    (cut H D).size = Stopped.Grades.dbGrade H D := by
  rw [← card_supp, Stopped.Grades.dbGrade, Stopped.Grades.grade]
  congr 1
  ext x
  rw [mem_sdiff, mem_supp_iff, mem_supp_iff]
  by_cases hx : x ∈ H <;> simp [cut, hx]

/-- The hardwired cells off the excluded cells. -/
def hwCut (Hh : Finset Z) (Hk Hk' : Finset X) (W : Hw X Z) : DbReg X Z :=
  (cut Hh W.1, cut Hk W.2.1, cut Hk' W.2.2)

theorem size_hwCut (Hh : Finset Z) (Hk Hk' : Finset X) (W : Hw X Z) :
    size (hwCut Hh Hk Hk' W) = hwGrade Hh Hk Hk' W := by
  simp only [size, hwCut, size_cut, hwGrade]

theorem covered_self (D : DbReg X Z) (Hh : Finset Z) (Hk Hk' : Finset X) :
    Covered D D Hh Hk Hk' :=
  ⟨fun _ h ↦ Or.inl h, fun _ h ↦ Or.inl h, fun _ h ↦ Or.inl h⟩

theorem covered_hwCut (W : Hw X Z) (Hh : Finset Z) (Hk Hk' : Finset X) :
    Covered W (hwCut Hh Hk Hk' W) Hh Hk Hk' := by
  refine ⟨fun z h ↦ ?_, fun x h ↦ ?_, fun x h ↦ ?_⟩
  · by_cases hz : z ∈ Hh
    · exact Or.inr hz
    · exact Or.inl (by simpa [hwCut, cut, hz] using h)
  · by_cases hx : x ∈ Hk
    · exact Or.inr hx
    · exact Or.inl (by simpa [hwCut, cut, hx] using h)
  · by_cases hx : x ∈ Hk'
    · exact Or.inr hx
    · exact Or.inl (by simpa [hwCut, cut, hx] using h)

/-- **The prior window from the filtered full grade.** An operator on a workspace and the register,
supported on full grade at most `6 q + K` off the hardwired sets `Hh, Hk, Hk'`, satisfies
`Load.prior_window_hw` with the live databases `a.2.1` and the hardwired cells `a.2.2.1` of each
basis state `a` (charged as `a.2.1` and `hwCut Hh Hk Hk' a.2.2.1`), when the labels of each
request incident to the hardwired sets lie in at most two bases. -/
theorem prior_window_filtered (p : Profile) {P root : Bytes} {k k' : X → Z}
    {π : Equiv.Perm (X × Z)} {Hh : Finset Z} {Hk Hk' : Finset X}
    {Mem W : Type} [Fintype Mem] [DecidableEq Mem] [Fintype W] (m : W × HwReg X Z Mem → Req)
    (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (ha : SelfLoad36 P root k k' π)
    {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48) {σ : Matrix (W × HwReg X Z Mem) (W × HwReg X Z Mem) ℂ}
    (hσ : σ.PosSemidef)
    (hg : QuerySupportedOn (fun a ↦ fullGrade Hh Hk Hk' a.2) (Set.Iic (6*q + K)) σ)
    (hload : ∀ m : Req, ∃ S : Finset Base, #S ≤ 2 ∧
      ∀ b, Hit P root k k' π Hh Hk Hk' (m, b) → b ∈ S) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π a.2.1 ∪
        touched P root k k' π a.2.2.1 ∪ aliasLabels P root k k' π (m a),
        d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re := by
  refine prior_window_hw p m (fun a ↦ a.2.1) (fun a ↦ a.2.2.1) (fun a ↦ a.2.1)
    (fun a ↦ hwCut Hh Hk Hk' a.2.2.1) hp hr hs ha hk hσ (fun a ↦ covered_self _ _ _ _)
    (fun a ↦ covered_hwCut _ _ _ _) (fun a ha ↦ ?_) hload
  have hne : σ a a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact lt_irrefl _ ha
  have h : fullGrade Hh Hk Hk' a.2 ≤ 6*q + K := (hg a a hne).1
  rw [size_eq_regGrade, size_hwCut]
  exact h

/-- **The prior window from the full grade**: `prior_window_filtered` with no excluded cell. -/
theorem prior_window_full (p : Profile) {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    {Mem W : Type} [Fintype Mem] [DecidableEq Mem] [Fintype W] (m : W × HwReg X Z Mem → Req)
    (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (ha : SelfLoad36 P root k k' π)
    {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48) {σ : Matrix (W × HwReg X Z Mem) (W × HwReg X Z Mem) ℂ}
    (hσ : σ.PosSemidef)
    (hg : QuerySupportedOn (fun a ↦ fullGrade ∅ ∅ ∅ a.2) (Set.Iic (6*q + K)) σ) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π a.2.1 ∪
        touched P root k k' π a.2.2.1 ∪ aliasLabels P root k k' π (m a),
        d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re :=
  prior_window_filtered p m hp hr hs ha hk hσ hg fun _ ↦
    ⟨∅, by rw [card_empty]; omega, fun _ hb ↦ by simp [Hit] at hb⟩

end window

end leanSphincs.QuantumGame.Qrpm.FullPrior

end
