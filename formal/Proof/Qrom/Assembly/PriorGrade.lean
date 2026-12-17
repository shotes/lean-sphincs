module

public import Proof.Qrom.Assembly.Prior
public import Proof.Quantum.Stopped.Prior
public import Proof.Quantum.StaticWave.Support
public import Proof.Quantum.Sponge.Oracle.Hardwired.Potential

@[expose] public section

/-!
# The prior grade of the actual QROM runtime

The record grade of runtime 2 with record ports (`runtimeR`), read directly on its register: the
cells of the compressed `h` database and of the hardwired `h` cells off the excluded cells `E`
(`priorGrade`). For the QROM, `E` is every address that is not the address of a `120`-byte input
(`nonDigest`), so only message-digest cells are charged.

* `growth`: the grade is a `Stopped.Prior.Growth` charge of `runtimeR` with cost `1` on the direct
  `h` port, `cellCost E z` (`0` on `E`, else `1`) on a read or a program of cell `z` of `h`, and `0`
  on every other port. No assumption on the adversary, the workspace or the unmeasured databases.
* `supportedOn_init`: the initial register has grade `0`.
* `avg_diagMass_touched_le`, `avg_diagMass_prior_le`: a positive semidefinite operator supported on
  grade at most `t` puts average mass at most `priorRate t L` times its trace on the basis states
  whose compressed or hardwired `h` cells meet the fresh window, for injective address maps (which
  may depend on the basis state) avoiding `E`.
* `prior_runtime`: the instance at the digest addresses `label` and `limit p`, the runtime version
  of `Assembly.prior`.
-/

open Finset Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumGame.Qrom.Assembly.PriorGrade

open Stopped _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## Cells -/

section cells

/-- The charge of changing cell `z`: nothing on an excluded cell. -/
def cellCost (E : Finset Z) (z : Z) : ℕ := if z ∈ E then 0 else 1

theorem cellCost_le_one (E : Finset Z) (z : Z) : cellCost E z ≤ 1 := by
  unfold cellCost
  split_ifs <;> omega

theorem dbGrade_update_le_cellCost (E : Finset Z) (D : Database Z X) (z : Z) (u : Option X) :
    Stopped.Grades.dbGrade E (Function.update D z u) ≤
      Stopped.Grades.dbGrade E D + cellCost E z := by
  unfold cellCost
  split_ifs with hz
  · exact Stopped.Grades.dbGrade_update_of_mem D hz u
  · exact Stopped.Grades.dbGrade_update_le E D z u

/-- Emptying a cell never raises the grade. -/
theorem dbGrade_update_none_le (E : Finset Z) (D : Database Z X) (z : Z) :
    Stopped.Grades.dbGrade E (Function.update D z none) ≤ Stopped.Grades.dbGrade E D :=
  Stopped.Grades.grade_mono fun x hx ↦ by
    have hx' := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hxz : x = z
    · subst hxz
      simp at hx'
    · rwa [Function.update_of_ne hxz] at hx'

theorem eq_update_of_eq_off {D D' : Database Z X} {z : Z} (h : ∀ x, x ≠ z → D' x = D x) :
    D' = Function.update D z (D' z) := by
  funext x
  by_cases hx : x = z
  · subst hx
    simp
  · rw [Function.update_of_ne hx, h x hx]

theorem eq_update_of_cellDiscard_ne_zero {z : Z} {o : Option X} {D' D : Database Z X}
    (h : cellDiscard z o D' D ≠ 0) : D' = Function.update D z none := by
  simp only [cellDiscard, of_apply] at h
  split_ifs at h with hD
  · exact hD.2
  · exact absurd rfl h

end cells

/-! ## The grade of the register -/

section grade

variable {N : Type}

/-- **The prior grade**: the compressed and the hardwired cells of `h` off the excluded cells. -/
def priorGrade (E : Finset Z) (s : HwReg X Z N) : ℕ :=
  Stopped.Grades.dbGrade E s.1.1 + Stopped.Grades.dbGrade E s.2.1.1

variable {E : Finset Z} {s s' : HwReg X Z N}

theorem priorGrade_eq (h₁ : s'.1.1 = s.1.1) (h₂ : s'.2.1.1 = s.2.1.1) :
    priorGrade E s' = priorGrade E s := by
  unfold priorGrade
  rw [h₁, h₂]

/-- A change of one compressed cell `z` costs at most `cellCost E z`. -/
theorem priorGrade_le_of_cell {z : Z} (h₁ : ∀ x, x ≠ z → s'.1.1 x = s.1.1 x)
    (h₂ : s'.2.1.1 = s.2.1.1) : priorGrade E s' ≤ priorGrade E s + cellCost E z := by
  have hc := dbGrade_update_le_cellCost E s.1.1 z (s'.1.1 z)
  rw [← eq_update_of_eq_off h₁] at hc
  unfold priorGrade
  rw [h₂]
  omega

/-- Moving cell `z` from the database to the hardwired cells costs at most `cellCost E z`. -/
theorem priorGrade_le_of_program {z : Z} {v : X} (h₁ : s'.1.1 = Function.update s.1.1 z none)
    (h₂ : s'.2.1.1 = Function.update s.2.1.1 z (some v)) :
    priorGrade E s' ≤ priorGrade E s + cellCost E z := by
  have h₃ := dbGrade_update_none_le E s.1.1 z
  have h₄ := dbGrade_update_le_cellCost E s.2.1.1 z (some v)
  unfold priorGrade
  rw [h₁, h₂]
  omega

omit [DecidableEq X] [DecidableEq Z] in
theorem priorGrade_init [DecidableEq Z] (E : Finset Z) (m : N) :
    priorGrade E (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m) :
      HwReg X Z N) = 0 := by
  have h := Stopped.Grades.dbGrade_le_size E (Database.empty : Database Z X)
  rw [Database.size_empty] at h
  change Stopped.Grades.dbGrade E (Database.empty : Database Z X) +
    Stopped.Grades.dbGrade E (Database.empty : Database Z X) = 0
  omega

end grade

/-! ## The growth of the grade along `runtimeR` -/

section growth

variable {S : Type} [DecidableEq S] {M : Type}

/-- The charge of a port of `runtimeR`: one on the direct `h` port, `cellCost E z` on a read or a
program of cell `z` of `h`, nothing on the other ports. -/
def priorCost (E : Finset Z) : (recHwSpec X Z S M).Port → ℕ
  | .inl (.inl (.inl .h)) => 1
  | .inl (.inl (.inr (.readH z _))) => cellCost E z
  | .inl (.inr (.programH z _)) => cellCost E z
  | _ => 0

variable [Fintype S] [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] [Nonempty X]
  [Nonempty Z]

/-- A record keeps the databases. -/
theorem recKraus_ne_zero_fst {T : Finset S} {m : Finset S × M} {u u' : Unit}
    {s s' : HwReg X Z (Finset S × M)} (h : recKraus T m (u', s') (u, s) ≠ 0) : s'.1 = s.1 := by
  have h₀ := clsKraus_ne_zero (one_kronecker_ne_zero h).2
  by_contra hne
  exact h₀ (Matrix.one_apply_ne hne)

/-- **The prior grade grows by the port charge** along `runtimeR`, from any operator supported on
grade at most `t`. -/
theorem growth (E : Finset Z) (m₀ : Finset S × M) :
    Stopped.Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (priorGrade E) (priorCost E) := by
  intro i r t σ hs
  rcases i with ((i | c) | c) | T
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ i r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change priorGrade E s ≤ t at h
    obtain ⟨hb, -, he⟩ :=
      eraseCell_of_spongeHardwired_U_ne_zero (hwEmpty X Z) m₀ i u u' s s' hk
    have hW : s'.2.1.1 = s.2.1.1 := congrArg (fun w ↦ w.1.1) hb
    cases i with
    | h =>
      change priorGrade E s' ≤ t + 1
      have h₁ : ∀ x, x ≠ u.1 → s'.1.1 x = s.1.1 x := fun x hx ↦ by
        have := congrArg (fun D : DbReg X Z ↦ D.1 x) he
        simpa [eraseCell, Function.update_of_ne hx] using this
      have := priorGrade_le_of_cell (E := E) h₁ hW
      have := cellCost_le_one E u.1
      omega
    | k =>
      have hd : s'.1.1 = s.1.1 := by
        have := congrArg (fun D : DbReg X Z ↦ D.1) he
        exact this
      exact (priorGrade_eq (E := E) hd hW).trans_le h
    | k' =>
      have hd : s'.1.1 = s.1.1 := by
        have := congrArg (fun D : DbReg X Z ↦ D.1) he
        exact this
      exact (priorGrade_eq (E := E) hd hW).trans_le h
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change priorGrade E s ≤ t at h
    have hW : s'.2.1.1 = s.2.1.1 := by
      cases c <;> simp only [hwReadKraus, readKrausH, readKrausK, readKrausK'] at hk <;>
        exact congrArg (fun w ↦ w.1.1) (clsKraus_ne_zero_cls (one_kronecker_ne_zero hk).2).2
    obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
    obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
    cases c with
    | readH z upd =>
      change priorGrade E ((dh', dk', dk₂'), b') ≤ t + cellCost E z
      simp only [hwReadKraus, readKrausH] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨h₂, -⟩ := kronecker_one_ne_zero h₁
      have := priorGrade_le_of_cell (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) (cellRead_apply_ne_zero h₂) hW
      omega
    | readK x upd =>
      simp only [hwReadKraus, readKrausK] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨hd, -⟩ := one_kronecker_ne_zero h₁
      exact (priorGrade_eq (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) hd hW).trans_le h
    | readK' x upd =>
      simp only [hwReadKraus, readKrausK'] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨hd, -⟩ := one_kronecker_ne_zero h₁
      exact (priorGrade_eq (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) hd hW).trans_le h
  · have hb := LinearMap.congr_fun (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ c r) σ
    refine (congrArg (QuerySupportedOn _ _) hb).mpr (hs.conj ?_)
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change priorGrade E s ≤ t at h
    have hW : s'.2.1.1 = (progUpdate c s.2.1).1 :=
      congrArg (fun w ↦ w.1.1) (hwProgKraus_ne_zero_snd c r hk)
    obtain ⟨⟨dh', dk', dk₂'⟩, b'⟩ := s'
    obtain ⟨⟨dh, dk, dk₂⟩, b⟩ := s
    cases c with
    | programH z v =>
      change priorGrade E ((dh', dk', dk₂'), b') ≤ t + cellCost E z
      simp only [hwProgKraus, programKrausH] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨h₂, -⟩ := kronecker_one_ne_zero h₁
      have := priorGrade_le_of_program (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) (v := v) (eq_update_of_cellDiscard_ne_zero h₂) hW
      omega
    | programK x v =>
      simp only [hwProgKraus, programKrausK] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨hd, -⟩ := one_kronecker_ne_zero h₁
      exact (priorGrade_eq (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) hd hW).trans_le h
    | programK' x v =>
      simp only [hwProgKraus, programKrausK'] at hk
      have h₁ := clsKraus_ne_zero (one_kronecker_ne_zero hk).2
      obtain ⟨hd, -⟩ := one_kronecker_ne_zero h₁
      exact (priorGrade_eq (E := E) (s := ((dh, dk, dk₂), b))
        (s' := ((dh', dk', dk₂'), b')) hd hW).trans_le h
  · refine hs.conj ?_
    rintro ⟨u', s'⟩ ⟨u, s⟩ hk h
    change priorGrade E s ≤ t at h
    have hW : s'.2.1.1 = s.2.1.1 := congrArg (fun w ↦ w.1.1) (recKraus_ne_zero hk)
    have hd : s'.1.1 = s.1.1 := congrArg Prod.fst (recKraus_ne_zero_fst hk)
    exact (priorGrade_eq (E := E) hd hW).trans_le h

/-- The initial state of `runtimeR`, next to any workspace, has grade `0`. -/
theorem supportedOn_init (E : Finset Z) (m₀ : Finset S × M) {A : Type} [Fintype A]
    [DecidableEq A] (σ : Matrix A A ℂ) :
    QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M) ↦ priorGrade E a.2) (Set.Iic 0)
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  intro a b h
  change (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty),
    hwEmpty X Z, m₀) : HwReg X Z (Finset S × M))).matrix) a b ≠ 0 at h
  rw [SubState.matrix_basis, kroneckerMap_apply] at h
  have h' := right_ne_zero_of_mul h
  rw [Matrix.single_apply] at h'
  split_ifs at h' with he
  · change priorGrade E a.2 ≤ 0 ∧ priorGrade E b.2 ≤ 0
    rw [← he.1, ← he.2, priorGrade_init]
    exact ⟨le_rfl, le_rfl⟩
  · exact absurd rfl h'

end growth

/-! ## The prior window mass -/

section window

/-- **The prior window mass on two databases.** -/
theorem avg_diagMass_touched_le {Y α : Type} [Fintype α] (db₁ db₂ : α → Database Z Y)
    (E : Finset Z) {t : ℕ} {σ : Matrix α α ℂ} (hpsd : σ.PosSemidef)
    (hσ : QuerySupportedOn
      (fun a ↦ Stopped.Grades.dbGrade E (db₁ a) + Stopped.Grades.dbGrade E (db₂ a))
      (Set.Iic t) σ)
    (addr : α → Base → Z) (haddr : ∀ a, Function.Injective (addr a)) (hE : ∀ a b, addr a b ∉ E)
    (L : ℕ) :
    avg (fun b ↦ diagMass
      {a | ∃ z ∈ window (addr a) b L, (db₁ a z).isSome ∨ (db₂ a z).isSome} σ) ≤
      Stopped.Grades.priorRate t L * ENNReal.ofReal σ.trace.re := by
  have hset : ∀ b, {a | ∃ z ∈ window (addr a) b L, (db₁ a z).isSome ∨ (db₂ a z).isSome} =
      {a | ∃ d ∈ (Stopped.Grades.supp (db₁ a) ∪ Stopped.Grades.supp (db₂ a)) \ E,
        d ∈ window (addr a) b L} := fun b ↦ Set.ext fun a ↦ by
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hw, hz⟩
      obtain ⟨i, -, rfl⟩ := Diagonal.mem_window.1 hw
      refine ⟨_, mem_sdiff.2 ⟨?_, hE a _⟩, hw⟩
      rcases hz with hz | hz
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hz⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hz⟩)
    · rintro ⟨d, hd, hw⟩
      refine ⟨d, hw, ?_⟩
      rcases mem_union.1 (mem_sdiff.1 hd).1 with h | h
      · exact Or.inl (mem_filter.1 h).2
      · exact Or.inr (mem_filter.1 h).2
  simp only [hset]
  refine avg_diagMass_window_le_adaptive addr haddr _ L hpsd fun a ha ↦ ?_
  have hne : σ a a ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at ha; exact lt_irrefl _ ha
  have ht : Stopped.Grades.dbGrade E (db₁ a) + Stopped.Grades.dbGrade E (db₂ a) ≤ t :=
    (hσ a a hne).1
  rw [union_sdiff_distrib]
  exact (card_union_le _ _).trans ht

/-- **The prior window mass on the register of `runtimeR`.** A positive semidefinite operator on a
workspace and the register, supported on prior grade at most `t`, puts average mass at most
`priorRate t L` times its trace on the basis states whose compressed or hardwired `h` cells meet
the window, for injective address maps avoiding `E`; the address map may depend on the basis
state. -/
theorem avg_diagMass_prior_le {N W : Type} [Fintype N] [DecidableEq N] [Fintype W] (E : Finset Z)
    {t : ℕ} {σ : Matrix (W × HwReg X Z N) (W × HwReg X Z N) ℂ} (hpsd : σ.PosSemidef)
    (hσ : QuerySupportedOn (fun a ↦ priorGrade E a.2) (Set.Iic t) σ)
    (addr : W × HwReg X Z N → Base → Z) (haddr : ∀ a, Function.Injective (addr a))
    (hE : ∀ a b, addr a b ∉ E) (L : ℕ) :
    avg (fun b ↦ diagMass
      {a | ∃ z ∈ window (addr a) b L, (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome} σ) ≤
      Stopped.Grades.priorRate t L * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_touched_le (Y := X) (α := W × HwReg X Z N) (fun a ↦ a.2.1.1) (fun a ↦ a.2.2.1.1) E
    hpsd hσ addr haddr hE L

end window

/-! ## The QROM instance -/

section qrom

open Spec Private QuantumBridge _root_.Quantum.Qrom

/-- The excluded cells of the QROM: every address that is not that of a `120`-byte input. -/
def nonDigest : Finset Address := univ.filter fun z ↦ z.1 ≠ 120

theorem address_notMem_nonDigest {x : List UInt8} (hx : x.length = 120) :
    address x ∉ nonDigest := by
  simp [nonDigest, address, hx]

variable (p : Profile) (H : Digests) (P : Word) (T : Table)

theorem label_notMem_nonDigest (d : Digest.Cell) : label p H P T d ∉ nonDigest :=
  address_notMem_nonDigest
    (length_addr (P := P.toList) Vector.length_toList
      (key_spec p (publicH_length H) P T zeroBases).2.2.2.2.2 d.1 d.2)

/-- The growth of the QROM prior grade along `runtimeR`. -/
theorem growth_nonDigest {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M]
    [DecidableEq M] (m₀ : Finset S × M) :
    Stopped.Prior.Growth (runtimeR (X := DigestResponse) (Z := Address) m₀)
      (priorGrade nonDigest) (priorCost nonDigest) :=
  growth nonDigest m₀

/-- **The prior window mass of the QROM runtime.** The runtime version of `Assembly.prior`: the
records are the compressed and hardwired `h` cells of the register, the message may depend on the
basis state. -/
theorem prior_runtime {N W : Type} [Fintype N] [DecidableEq N] [Fintype W]
    (m : W × HwReg DigestResponse Address N → Req) {t : ℕ}
    {σ : Matrix (W × HwReg DigestResponse Address N) (W × HwReg DigestResponse Address N) ℂ}
    (hpsd : σ.PosSemidef)
    (hσ : QuerySupportedOn (fun a ↦ priorGrade nonDigest a.2) (Set.Iic t) σ) :
    avg (fun b ↦ diagMass {a | ∃ z ∈ window (fun r ↦ label p H P T (m a, r)) b (limit p),
      (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome} σ) ≤
      Stopped.Grades.priorRate t (limit p) * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_prior_le nonDigest hpsd hσ (fun a r ↦ label p H P T (m a, r))
    (fun _ _ _ h ↦ (Prod.mk.inj (label_injective p H P T h)).2)
    (fun _ _ ↦ label_notMem_nonDigest p H P T _) (limit p)

end qrom

end leanSphincs.QuantumGame.Qrom.Assembly.PriorGrade
