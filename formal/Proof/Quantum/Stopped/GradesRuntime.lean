module

public import Proof.Quantum.Stopped.Grades
public import VCVio.Quantum.Comp.GradedRuntime
public import VCVio.Quantum.Oracle.Compressed.Size

@[expose] public section

/-!
# Record grades on compressed databases

The grade of `Grades` read on the nonempty cells of a compressed database (`dbGrade E D`), as a
support property of operators (`QuerySupportedOn`), so that the compressed runtime's size argument
carries over with the excluded cells `E` (structural and visited cells) removed.

* `dbGrade_update_le`, `dbGrade_update_of_mem`: one cell changes the grade by at most one, and by
  nothing on an excluded cell.
* `conj_oneCell_dbGrade`, `conj_excludedCell_dbGrade`: any operator whose nonzero entries change at
  most one cell of the database raises the grade of the support by at most one (an adversary or
  verifier port, a programmed point, a non-structural honest read), and by nothing when that cell is
  excluded (a scan read or a structural honest read, once its cell is added to `E`).
* `conj_compressedOracle_dbGrade`, `run_compressedRuntime_dbGrade`: the compressed oracle is such an
  operator, so a program with at most `n` calls on every path takes grade `t` to `t + n`.
* `card_eligible_le_of_dbGrade`: on the diagonal support, the eligible labels of a fresh message
  are at most `k t`, the input to the diagonal window mass.
-/

open Finset Matrix

namespace leanSphincs.QuantumGame.Stopped

namespace Grades

open _root_.Quantum

variable {X Y : Type} [Fintype X] [DecidableEq X]

/-- The nonempty cells of a compressed database. -/
def supp (D : Database X Y) : Finset X := univ.filter fun x ↦ (D x).isSome

theorem card_supp (D : Database X Y) : (supp D).card = D.size := rfl

theorem supp_update_subset (D : Database X Y) (x : X) (u : Option Y) :
    supp (Function.update D x u) ⊆ insert x (supp D) := fun z hz ↦ by
  by_cases hzx : z = x
  · exact hzx ▸ mem_insert_self _ _
  · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have := (mem_filter.1 hz).2
    rwa [Function.update_of_ne hzx] at this

/-- The record grade of a database off the excluded cells `E`. -/
def dbGrade (E : Finset X) (D : Database X Y) : ℕ := grade E (supp D)

theorem dbGrade_le_size (E : Finset X) (D : Database X Y) : dbGrade E D ≤ D.size :=
  grade_le_card

theorem dbGrade_update_le (E : Finset X) (D : Database X Y) (x : X) (u : Option Y) :
    dbGrade E (Function.update D x u) ≤ dbGrade E D + 1 :=
  (grade_mono (supp_update_subset D x u)).trans grade_insert_le

theorem dbGrade_update_of_mem {E : Finset X} (D : Database X Y) {x : X} (hx : x ∈ E)
    (u : Option Y) : dbGrade E (Function.update D x u) ≤ dbGrade E D :=
  (grade_mono (supp_update_subset D x u)).trans_eq (grade_insert_of_mem hx)

theorem dbGrade_anti {E E' : Finset X} (h : E ⊆ E') (D : Database X Y) :
    dbGrade E' D ≤ dbGrade E D :=
  grade_anti h

/-- The size invariant implies the grade invariant, for any excluded cells. -/
theorem DatabaseSupportedOn.dbGrade {M : Type} {E : Finset X} {t : ℕ}
    {ρ : Matrix (M × Database X Y) (M × Database X Y) ℂ} (h : DatabaseSupportedOn t ρ) :
    QuerySupportedOn (fun m : M × Database X Y ↦ dbGrade E m.2) (Set.Iic t) ρ :=
  QuerySupportedOn.imp h fun m hm ↦ (dbGrade_le_size E m.2).trans hm

variable [Fintype Y] [DecidableEq Y]

/-! ## One-cell operators -/

section oneCell

variable {A B : Type} [Fintype A]

/-- **A one-cell step raises the grade by at most one.** -/
theorem conj_oneCell_dbGrade {E : Finset X} {t : ℕ} {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (h : QuerySupportedOn (fun p : A × Database X Y ↦ dbGrade E p.2) (Set.Iic t) ρ)
    {K : Matrix (B × Database X Y) (A × Database X Y) ℂ}
    (hK : ∀ p' p, K p' p ≠ 0 → ∃ x u, p'.2 = Function.update p.2 x u) :
    QuerySupportedOn (fun p : B × Database X Y ↦ dbGrade E p.2) (Set.Iic (t + 1))
      (MatrixMap.conj K ρ) :=
  QuerySupportedOn.conj h fun p' p hne hp ↦ by
    obtain ⟨x, u, he⟩ := hK p' p hne
    show dbGrade E p'.2 ≤ t + 1
    rw [he]
    exact (dbGrade_update_le E p.2 x u).trans (Nat.add_le_add_right hp 1)

/-- **A read of an excluded cell keeps the grade**: a scan read or a structural honest read, with its
cell added to the excluded cells. -/
theorem conj_excludedCell_dbGrade {E : Finset X} {t : ℕ}
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (h : QuerySupportedOn (fun p : A × Database X Y ↦ dbGrade E p.2) (Set.Iic t) ρ)
    {E' : Finset X} (hE : E ⊆ E') {K : Matrix (B × Database X Y) (A × Database X Y) ℂ}
    (hK : ∀ p' p, K p' p ≠ 0 → ∃ x ∈ E', ∃ u, p'.2 = Function.update p.2 x u) :
    QuerySupportedOn (fun p : B × Database X Y ↦ dbGrade E' p.2) (Set.Iic t)
      (MatrixMap.conj K ρ) :=
  QuerySupportedOn.conj h fun p' p hne hp ↦ by
    obtain ⟨x, hx, u, he⟩ := hK p' p hne
    show dbGrade E' p'.2 ≤ t
    rw [he]
    exact (dbGrade_update_of_mem p.2 hx u).trans ((dbGrade_anti hE p.2).trans hp)

end oneCell

/-! ## The compressed runtime -/

section compressed

variable [AddCommGroup Y]

/-- The compressed oracle changes one cell: it raises the grade by at most one. -/
theorem conj_compressedOracle_dbGrade {E : Finset X} {t : ℕ}
    {ρ : Matrix ((X × Y) × Database X Y) ((X × Y) × Database X Y) ℂ}
    (h : QuerySupportedOn (fun p : (X × Y) × Database X Y ↦ dbGrade E p.2) (Set.Iic t) ρ) :
    QuerySupportedOn (fun p : (X × Y) × Database X Y ↦ dbGrade E p.2) (Set.Iic (t + 1))
      (MatrixMap.conj (compressedOracle X Y) ρ) :=
  conj_oneCell_dbGrade h fun p' p hne ↦
    ⟨p.1.1, p'.2 p.1.1, eq_update_of_compressedOracle_apply_ne_zero (m := p'.1) (m' := p.1) hne⟩

variable {L : LocalSig.{0, 0}} {W : QReg → Type} {A : QReg}

/-- **The grade after a program** against the compressed runtime: at most `n` calls on every path
take grade `t` to grade `t + n`, on every branch. -/
theorem run_compressedRuntime_dbGrade (E : Finset X) (I : L.Interp)
    {x : QuantumComp L (qromSpec X Y) W A} {n : ℕ} (hx : x.IsTotalQueryBound n) {t : ℕ}
    {ρ : Matrix (A × Database X Y) (A × Database X Y) ℂ}
    (hρ : QuerySupportedOn (fun m : A × Database X Y ↦ dbGrade E m.2) (Set.Iic t) ρ)
    (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × Database X Y ↦ dbGrade E m.2) (Set.Iic (t + n))
      (((compressedRuntime X Y).run I x).branch p ρ) :=
  QuerySupportedOn.run_of_total_step (compressedRuntime X Y) (dbGrade E)
    (fun i r t σ hσ ↦ by
      rw [compressedRuntime_step, branch_compressedQuery_apply]
      exact conj_compressedOracle_dbGrade hσ) I hx hρ p

/-- From the empty database, at most `q` calls on every path leave grade at most `q`. -/
theorem jointPost_compressedRuntime_dbGrade (E : Finset X) (I : L.Interp)
    {x : QuantumComp L (qromSpec X Y) W A} {q : ℕ} (hx : x.IsQueryBound fun _ ↦ q)
    (ρ : SubState A) (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × Database X Y ↦ dbGrade E m.2) (Set.Iic q)
      ((compressedRuntime X Y).jointPost I x ρ p).matrix :=
  DatabaseSupportedOn.dbGrade (databaseSupportedOn_jointPost_compressedRuntime I hx ρ p)

end compressed

/-! ## Eligible labels on the diagonal support -/

/-- **The prior eligible bound on the diagonal support.** If `σ` is supported on grade at most `t`
off the excluded cells `E`, and `E` is `Null` for the message of every basis state (structural cells
and cells visited for other messages: `null_structural`, `null_visited_other`), then every diagonal
basis state of positive weight has at most `k t` eligible labels, `k` bounding the labels per
cell. The message may depend on the basis state. -/
theorem card_eligible_le_of_dbGrade {Λ : Type} [DecidableEq Λ] {α : Type} (db : α → Database X Y)
    {E : Finset X} {t : ℕ} {σ : Matrix α α ℂ}
    (hσ : QuerySupportedOn (fun a ↦ dbGrade E (db a)) (Set.Iic t) σ) (addr : α → Base → Λ)
    (lab : X → Finset Λ) (hnull : ∀ a, Null (addr a) lab E) {k : ℕ} (hk : ∀ x, (lab x).card ≤ k)
    (a : α) (ha : 0 < (σ a a).re) : (eligible (addr a) lab (supp (db a))).card ≤ k * t := by
  have hne : σ a a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact lt_irrefl _ ha
  exact (card_eligible_le_grade (hnull a) hk _).trans (Nat.mul_le_mul_left k (hσ a a hne).1)

end Grades

end leanSphincs.QuantumGame.Stopped
