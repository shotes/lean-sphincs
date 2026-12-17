module

public import Proof.Quantum.StaticWave.SectorProj

@[expose] public section

/-!
# Decompressed events on a registry of cells of all three databases

A *registry* `B : Finset Z × Finset X × Finset X` designates cells of `h`, `k` and `k'`. An event
`F` on database triples looks only at the registry (`On B F`) when it is determined by the cells
of `B`. Its decompressed projector `hwDecProj E`, `E = {s | F s.1}`, is a union (a combination
with `0/1` coefficients) of pattern projectors (`hwDecProj_eq_sum_patSet`), each a product of
one-cell operators on the cells of `B` in the three databases (`keepsOff_patSet`).

* **Locality** (`keepsOff_hwDecProj_on`): `1 ⊗ hwDecProj E` has nonzero entries only between
  basis states agreeing off `B` (`FAgree`).
* **Commuting with classical projections** (`setProj_mul_hwDecProj_on`,
  `conj_setProj_conj_hwDecProj_on`): the projector of a set invariant off `B` (`Invariant`)
  commutes with it.
* **The registry sector** (`SecEvent3`, `uniform_secEvent3`): the event that every cell of `B`
  holds the value of a table `t`; its uniform probability is
  `|X|⁻¹ ^ #B.1 * (|Z|⁻¹ ^ #B.2.1 * |Z|⁻¹ ^ #B.2.2)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.StaticWave.Triple

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid

/-- A registry of cells of `h`, `k` and `k'`. -/
abbrev Registry (X Z : Type) := Finset Z × Finset X × Finset X

/-! ## Events on the registry -/

section defs

variable {X Z : Type} {M : Type}

/-- An event on database triples **looking only at the cells of the registry `B`**. -/
def On (B : Registry X Z) (F : DbReg X Z → Prop) : Prop :=
  ∀ D D' : DbReg X Z, (∀ z ∈ B.1, D.1 z = D'.1 z) → (∀ x ∈ B.2.1, D.2.1 x = D'.2.1 x) →
    (∀ x ∈ B.2.2, D.2.2 x = D'.2.2 x) → (F D ↔ F D')

/-- One registry is contained in another, channel by channel. -/
def Le (B B' : Registry X Z) : Prop :=
  B.1 ⊆ B'.1 ∧ B.2.1 ⊆ B'.2.1 ∧ B.2.2 ⊆ B'.2.2

/-- Two hardwired registers **agree off the registry `B`**: equal cells outside `B` in the three
databases, equal classical data. -/
def Agree (B : Registry X Z) (s s' : HwReg X Z M) : Prop :=
  (∀ z ∉ B.1, s.1.1 z = s'.1.1 z) ∧ (∀ x ∉ B.2.1, s.1.2.1 x = s'.1.2.1 x) ∧
    (∀ x ∉ B.2.2, s.1.2.2 x = s'.1.2.2 x) ∧ s.2 = s'.2

/-- Two framed basis states agree off `B`: equal frame, registers agreeing off `B`. -/
def FAgree {n : Type} (B : Registry X Z) (a b : n × HwReg X Z M) : Prop :=
  a.1 = b.1 ∧ Agree B a.2 b.2

/-- A set of framed basis states **invariant under changes of the cells of `B`**. -/
def Invariant {n : Type} (B : Registry X Z) (G : Set (n × HwReg X Z M)) : Prop :=
  ∀ a b, FAgree B a b → (a ∈ G ↔ b ∈ G)

theorem Agree.trans {B : Registry X Z} {s s' s'' : HwReg X Z M} (h₁ : Agree B s s')
    (h₂ : Agree B s' s'') : Agree B s s'' :=
  ⟨fun z hz ↦ (h₁.1 z hz).trans (h₂.1 z hz), fun x hx ↦ (h₁.2.1 x hx).trans (h₂.2.1 x hx),
    fun x hx ↦ (h₁.2.2.1 x hx).trans (h₂.2.2.1 x hx), h₁.2.2.2.trans h₂.2.2.2⟩

theorem Agree.mono {B B' : Registry X Z} (hB : Le B B') {s s' : HwReg X Z M}
    (h₁ : Agree B s s') : Agree B' s s' :=
  ⟨fun z hz ↦ h₁.1 z fun h ↦ hz (hB.1 h), fun x hx ↦ h₁.2.1 x fun h ↦ hx (hB.2.1 h),
    fun x hx ↦ h₁.2.2.1 x fun h ↦ hx (hB.2.2 h), h₁.2.2.2⟩

variable [DecidableEq X] [DecidableEq Z]

/-- **The registry sector**: every cell of `B` holds the value of the table `t`. -/
def SecEvent3 (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) (D : DbReg X Z) : Prop :=
  (∀ z ∈ B.1, D.1 z = some (t.1 z)) ∧ (∀ x ∈ B.2.1, D.2.1 x = some (t.2.1 x)) ∧
    ∀ x ∈ B.2.2, D.2.2 x = some (t.2.2 x)

instance SecEvent3.instDecidablePred (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) :
    DecidablePred (SecEvent3 B t) :=
  fun D ↦ inferInstanceAs (Decidable ((∀ z ∈ B.1, D.1 z = some (t.1 z)) ∧
    (∀ x ∈ B.2.1, D.2.1 x = some (t.2.1 x)) ∧ ∀ x ∈ B.2.2, D.2.2 x = some (t.2.2 x)))

theorem on_secEvent3 (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) :
    On B (SecEvent3 B t) := by
  intro D D' h₁ h₂ h₃
  refine ⟨fun ⟨a₁, a₂, a₃⟩ ↦ ⟨fun z hz ↦ (h₁ z hz).symm.trans (a₁ z hz),
    fun x hx ↦ (h₂ x hx).symm.trans (a₂ x hx), fun x hx ↦ (h₃ x hx).symm.trans (a₃ x hx)⟩,
    fun ⟨a₁, a₂, a₃⟩ ↦ ⟨fun z hz ↦ (h₁ z hz).trans (a₁ z hz),
    fun x hx ↦ (h₂ x hx).trans (a₂ x hx), fun x hx ↦ (h₃ x hx).trans (a₃ x hx)⟩⟩

end defs

/-! ## Operators that keep the register off `B` -/

section keeps

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {n : Type} [Fintype n] [DecidableEq n]

/-- An operator on the framed register **keeps it off `B`**. -/
def KeepsOff (B : Registry X Z) (N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) : Prop :=
  ∀ a b, N a b ≠ 0 → FAgree B a b

theorem keepsOff_one (B : Registry X Z) :
    KeepsOff B (1 : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) := by
  intro a b hab
  by_cases he : a = b
  · subst he
    exact ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  · exact absurd (Matrix.one_apply_ne he) hab

theorem KeepsOff.mono {B B' : Registry X Z}
    {N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hN : KeepsOff B N) (hB : Le B B') :
    KeepsOff B' N :=
  fun a b hab ↦ ⟨(hN a b hab).1, (hN a b hab).2.mono hB⟩

theorem KeepsOff.mul {B : Registry X Z} {N N' : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (hN : KeepsOff B N) (hN' : KeepsOff B N') : KeepsOff B (N * N') := by
  intro a b hab
  rw [Matrix.mul_apply] at hab
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  obtain ⟨h₁, h₂⟩ := hN a c (left_ne_zero_of_mul hc)
  obtain ⟨h₃, h₄⟩ := hN' c b (right_ne_zero_of_mul hc)
  exact ⟨h₁.trans h₃, h₂.trans h₄⟩

/-- An operator on cell `z` of `h` keeps the register off `({z}, ∅, ∅)`. -/
theorem keepsOff_liftCell_lensH (z : Z) (C : Matrix (Option X) (Option X) ℂ) :
    KeepsOff (({z}, ∅, ∅) : Registry X Z) (liftCell (lensH n M z) C) := by
  rintro ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ hab
  have he' := Sector.liftCell_ne_zero _ C hab
  simp only [lensH, lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at he'
  obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := he'
  refine ⟨hpq, fun z' hz' ↦ ?_, fun x _ ↦ congrFun hd₂ x, fun x _ ↦ congrFun hd₃ x, hw⟩
  have hne : z' ≠ z := fun e ↦ hz' (by simp [e])
  exact congrFun hd₁ ⟨z', hne⟩

/-- An operator on cell `x` of `k` keeps the register off `(∅, {x}, ∅)`. -/
theorem keepsOff_liftCell_lensK (x : X) (C : Matrix (Option Z) (Option Z) ℂ) :
    KeepsOff ((∅, {x}, ∅) : Registry X Z) (liftCell (lensK n M x) C) := by
  rintro ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ hab
  have he' := Sector.liftCell_ne_zero _ C hab
  simp only [lensK, lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at he'
  obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := he'
  refine ⟨hpq, fun z _ ↦ congrFun hd₁ z, fun x' hx' ↦ ?_, fun y _ ↦ congrFun hd₃ y, hw⟩
  have hne : x' ≠ x := fun e ↦ hx' (by simp [e])
  exact congrFun hd₂ ⟨x', hne⟩

/-- An operator on cell `x` of `k'` keeps the register off `(∅, ∅, {x})`. -/
theorem keepsOff_liftCell_lensK' (x : X) (C : Matrix (Option Z) (Option Z) ℂ) :
    KeepsOff ((∅, ∅, {x}) : Registry X Z) (liftCell (lensK' n M x) C) := by
  rintro ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ hab
  have he' := Sector.liftCell_ne_zero _ C hab
  simp only [lensK', lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at he'
  obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := he'
  refine ⟨hpq, fun z _ ↦ congrFun hd₁ z, fun y _ ↦ congrFun hd₂ y, fun x' hx' ↦ ?_, hw⟩
  have hne : x' ≠ x := fun e ↦ hx' (by simp [e])
  exact congrFun hd₃ ⟨x', hne⟩

/-- A diagonal operator invariant off `B` commutes with an operator keeping the register off
`B`. -/
theorem diagonal_mul_of_keepsOff {B : Registry X Z}
    {N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hN : KeepsOff B N)
    (d : n × HwReg X Z M → ℂ) (hd : ∀ a b, FAgree B a b → d a = d b) :
    diagonal d * N = N * diagonal d := by
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases hab : N a b = 0
  · rw [hab, mul_zero, zero_mul]
  · rw [hd a b (hN a b hab), mul_comm]

/-- An operator on the register **keeps it off `B`**. -/
def KeepsOffR (B : Registry X Z) (N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) : Prop :=
  ∀ s s', N s s' ≠ 0 → Agree B s s'

omit [Fintype n] in
theorem KeepsOffR.one_kron {B : Registry X Z} {N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ}
    (hN : KeepsOffR B N) : KeepsOff B ((1 : Matrix n n ℂ) ⊗ₖ N) := by
  rintro ⟨p, s⟩ ⟨q, s'⟩ hab
  obtain ⟨hpq, hs⟩ := one_kronecker_ne_zero hab
  exact ⟨hpq, hN s s' hs⟩

theorem keepsOffR_of_keepsOff {B : Registry X Z} {N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ}
    (hN : KeepsOff B ((1 : Matrix Unit Unit ℂ) ⊗ₖ N)) : KeepsOffR B N := by
  intro s s' hs
  refine (hN ((), s) ((), s') ?_).2
  rwa [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

theorem keepsOffR_sum {ι : Type} (T : Finset ι) {B : Registry X Z} (c : ι → ℂ)
    (N : ι → Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (hN : ∀ i ∈ T, KeepsOffR B (N i)) :
    KeepsOffR B (∑ i ∈ T, c i • N i) := by
  intro s s' hs
  rw [Matrix.sum_apply] at hs
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact hN i hi s s' (right_ne_zero_of_mul hne)

end keeps

/-! ## Patterns on the registry -/

section proj

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {n : Type} [Fintype n] [DecidableEq n]

theorem keepsOff_cellProjH (z : Z) (g : Option X → Prop) [DecidablePred g] :
    KeepsOff (({z}, ∅, ∅) : Registry X Z)
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | g (s.1.1 z)}) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensH n M z) (fun s ↦ s.1.1 z)
    (fun _ ↦ rfl) fun o ↦ if g o then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.1 z) g, hG, conj_lensH]
  exact keepsOff_liftCell_lensH z _

theorem keepsOff_cellProjK (x : X) (g : Option Z → Prop) [DecidablePred g] :
    KeepsOff ((∅, {x}, ∅) : Registry X Z)
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | g (s.1.2.1 x)}) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensK n M x) (fun s ↦ s.1.2.1 x)
    (fun _ ↦ rfl) fun o ↦ if g o then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.2.1 x) g, hG, conj_lensK]
  exact keepsOff_liftCell_lensK x _

theorem keepsOff_cellProjK' (x : X) (g : Option Z → Prop) [DecidablePred g] :
    KeepsOff ((∅, ∅, {x}) : Registry X Z)
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | g (s.1.2.2 x)}) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensK' n M x) (fun s ↦ s.1.2.2 x)
    (fun _ ↦ rfl) fun o ↦ if g o then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.2.2 x) g, hG, conj_lensK']
  exact keepsOff_liftCell_lensK' x _

theorem one_kron_mul (P Q : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) :
    (1 : Matrix n n ℂ) ⊗ₖ (P * Q) = ((1 : Matrix n n ℂ) ⊗ₖ P) * ((1 : Matrix n n ℂ) ⊗ₖ Q) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

variable (M) in
/-- The registers whose `h` cells in `A` hold the pattern `o`. -/
def patH (A : Finset Z) (o : Z → Option X) : Set (HwReg X Z M) := {s | ∀ z ∈ A, s.1.1 z = o z}

variable (M) in
/-- The registers whose `k` cells in `A` hold the pattern `o`. -/
def patK (A : Finset X) (o : X → Option Z) : Set (HwReg X Z M) :=
  {s | ∀ x ∈ A, s.1.2.1 x = o x}

variable (M) in
/-- The registers whose `k'` cells in `A` hold the pattern `o`. -/
def patK' (A : Finset X) (o : X → Option Z) : Set (HwReg X Z M) :=
  {s | ∀ x ∈ A, s.1.2.2 x = o x}

instance patH.instDecidablePred (A : Finset Z) (o : Z → Option X) :
    DecidablePred (· ∈ patH M A o) :=
  fun s ↦ inferInstanceAs (Decidable (∀ z ∈ A, s.1.1 z = o z))

instance patK.instDecidablePred (A : Finset X) (o : X → Option Z) :
    DecidablePred (· ∈ patK M A o) :=
  fun s ↦ inferInstanceAs (Decidable (∀ x ∈ A, s.1.2.1 x = o x))

instance patK'.instDecidablePred (A : Finset X) (o : X → Option Z) :
    DecidablePred (· ∈ patK' M A o) :=
  fun s ↦ inferInstanceAs (Decidable (∀ x ∈ A, s.1.2.2 x = o x))

theorem keepsOff_patH (A : Finset Z) (o : Z → Option X) :
    KeepsOff ((A, ∅, ∅) : Registry X Z) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patH M A o)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact keepsOff_one _
  | insert a A _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun x : Option X ↦ x = o a) (s.1.1 a)} (patH M A o)
      (patH M (insert a A) o) fun s ↦ by simp [patH], one_kron_mul]
    exact ((keepsOff_cellProjH a (fun x : Option X ↦ x = o a)).mono (B' := (insert a A, ∅, ∅))
      ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A), subset_rfl, subset_rfl⟩).mul
      (ih.mono (B' := (insert a A, ∅, ∅)) ⟨Finset.subset_insert a A, subset_rfl, subset_rfl⟩)

theorem keepsOff_patK (A : Finset X) (o : X → Option Z) :
    KeepsOff ((∅, A, ∅) : Registry X Z) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patK M A o)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact keepsOff_one _
  | insert a A _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun x : Option Z ↦ x = o a) (s.1.2.1 a)} (patK M A o)
      (patK M (insert a A) o) fun s ↦ by simp [patK], one_kron_mul]
    exact ((keepsOff_cellProjK a (fun x : Option Z ↦ x = o a)).mono (B' := (∅, insert a A, ∅))
      ⟨subset_rfl, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A), subset_rfl⟩).mul
      (ih.mono (B' := (∅, insert a A, ∅)) ⟨subset_rfl, Finset.subset_insert a A, subset_rfl⟩)

theorem keepsOff_patK' (A : Finset X) (o : X → Option Z) :
    KeepsOff ((∅, ∅, A) : Registry X Z) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patK' M A o)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact keepsOff_one _
  | insert a A _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun x : Option Z ↦ x = o a) (s.1.2.2 a)} (patK' M A o)
      (patK' M (insert a A) o) fun s ↦ by simp [patK'], one_kron_mul]
    exact ((keepsOff_cellProjK' a (fun x : Option Z ↦ x = o a)).mono (B' := (∅, ∅, insert a A))
      ⟨subset_rfl, subset_rfl, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A)⟩).mul
      (ih.mono (B' := (∅, ∅, insert a A)) ⟨subset_rfl, subset_rfl, Finset.subset_insert a A⟩)

variable (M) in
/-- The registers whose cells of `B` hold the pattern `o` (a database triple). -/
def patSet (B : Registry X Z) (o : DbReg X Z) : Set (HwReg X Z M) :=
  {s | (∀ z ∈ B.1, s.1.1 z = o.1 z) ∧ (∀ x ∈ B.2.1, s.1.2.1 x = o.2.1 x) ∧
    ∀ x ∈ B.2.2, s.1.2.2 x = o.2.2 x}

instance patSet.instDecidablePred (B : Registry X Z) (o : DbReg X Z) :
    DecidablePred (· ∈ patSet M B o) :=
  fun s ↦ inferInstanceAs (Decidable ((∀ z ∈ B.1, s.1.1 z = o.1 z) ∧
    (∀ x ∈ B.2.1, s.1.2.1 x = o.2.1 x) ∧ ∀ x ∈ B.2.2, s.1.2.2 x = o.2.2 x))

/-- **Locality of a pattern projector**: a product of one-cell operators on the cells of `B`. -/
theorem keepsOff_patSet (B : Registry X Z) (o : DbReg X Z) :
    KeepsOff B ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patSet M B o)) := by
  have e₁ := Sector.hwDecProj_mul_hwDecProj (patK M B.2.1 o.2.1) (patK' M B.2.2 o.2.2)
    {s : HwReg X Z M | s ∈ patK M B.2.1 o.2.1 ∧ s ∈ patK' M B.2.2 o.2.2} fun _ ↦ Iff.rfl
  have e₂ := Sector.hwDecProj_mul_hwDecProj (patH M B.1 o.1)
    {s : HwReg X Z M | s ∈ patK M B.2.1 o.2.1 ∧ s ∈ patK' M B.2.2 o.2.2} (patSet M B o)
    fun _ ↦ Iff.rfl
  rw [← e₂, ← e₁, one_kron_mul, one_kron_mul]
  exact ((keepsOff_patH B.1 o.1).mono (B' := B) ⟨subset_rfl, Finset.empty_subset _,
    Finset.empty_subset _⟩).mul (((keepsOff_patK B.2.1 o.2.1).mono (B' := B)
      ⟨Finset.empty_subset _, subset_rfl, Finset.empty_subset _⟩).mul
        ((keepsOff_patK' B.2.2 o.2.2).mono (B' := B)
          ⟨Finset.empty_subset _, Finset.empty_subset _, subset_rfl⟩))

omit [Fintype X] [Fintype Z] [AddCommGroup X] [AddCommGroup Z] in
/-- The patterns that vanish off `B`. -/
def OffNone (B : Registry X Z) (o : DbReg X Z) : Prop :=
  (∀ z ∉ B.1, o.1 z = none) ∧ (∀ x ∉ B.2.1, o.2.1 x = none) ∧ ∀ x ∉ B.2.2, o.2.2 x = none

open scoped Classical in
/-- **An event on the registry is the union of its patterns**: its decompressed projector is the
sum of the pattern projectors of the patterns in the event. -/
theorem hwDecProj_eq_sum_patSet {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1) :
    hwDecProj E = ∑ o ∈ Finset.univ.filter (OffNone B),
      (if F o then (1 : ℂ) else 0) • hwDecProj (patSet M B o) := by
  set T := Finset.univ.filter (OffNone B)
  have hdiag : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) =
      ∑ o ∈ T, (if F o then (1 : ℂ) else 0) •
        diagonal fun s : HwReg X Z M ↦ if s ∈ patSet M B o then (1 : ℂ) else 0 := by
    ext s s'
    rw [Matrix.sum_apply]
    by_cases hss : s = s'
    · subst hss
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      set o₀ : DbReg X Z := (fun z ↦ if z ∈ B.1 then s.1.1 z else none,
        fun x ↦ if x ∈ B.2.1 then s.1.2.1 x else none,
        fun x ↦ if x ∈ B.2.2 then s.1.2.2 x else none)
      have hA₁ : ∀ z ∈ B.1, o₀.1 z = s.1.1 z := fun z hz ↦ by simp [o₀, hz]
      have hA₂ : ∀ x ∈ B.2.1, o₀.2.1 x = s.1.2.1 x := fun x hx ↦ by simp [o₀, hx]
      have hA₃ : ∀ x ∈ B.2.2, o₀.2.2 x = s.1.2.2 x := fun x hx ↦ by simp [o₀, hx]
      have hN₀ : OffNone B o₀ := ⟨fun z hz ↦ by simp [o₀, hz], fun x hx ↦ by simp [o₀, hx],
        fun x hx ↦ by simp [o₀, hx]⟩
      have ho₀ : o₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀⟩
      rw [Finset.sum_eq_single o₀]
      · have hpat : s ∈ patSet M B o₀ := ⟨fun z hz ↦ (hA₁ z hz).symm,
          fun x hx ↦ (hA₂ x hx).symm, fun x hx ↦ (hA₃ x hx).symm⟩
        have hF₀ : F o₀ ↔ s ∈ E := (hF _ _ hA₁ hA₂ hA₃).trans (hE s).symm
        by_cases hsE : s ∈ E
        · simp [hsE, hpat, hF₀.mpr hsE]
        · have hnF : ¬ F o₀ := fun h ↦ hsE (hF₀.mp h)
          simp [hsE, hnF]
      · intro o ho hne
        have hoN := (Finset.mem_filter.mp ho).2
        have hnot : s ∉ patSet M B o := fun hs ↦ hne (Prod.ext (funext fun z ↦ by
          by_cases hz : z ∈ B.1
          · exact (hs.1 z hz).symm.trans (hA₁ z hz).symm
          · exact (hoN.1 z hz).trans (hN₀.1 z hz).symm) (Prod.ext (funext fun x ↦ by
          by_cases hx : x ∈ B.2.1
          · exact (hs.2.1 x hx).symm.trans (hA₂ x hx).symm
          · exact (hoN.2.1 x hx).trans (hN₀.2.1 x hx).symm) (funext fun x ↦ by
          by_cases hx : x ∈ B.2.2
          · exact (hs.2.2 x hx).symm.trans (hA₃ x hx).symm
          · exact (hoN.2.2 x hx).trans (hN₀.2.2 x hx).symm)))
        simp [hnot]
      · exact fun h ↦ absurd ho₀ h
    · rw [diagonal_apply_ne _ hss]
      refine (Finset.sum_eq_zero fun o _ ↦ ?_).symm
      rw [Matrix.smul_apply, diagonal_apply_ne _ hss, smul_zero]
  unfold hwDecProj
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Locality of the decompressed projector of an event on the registry.** -/
theorem keepsOff_hwDecProj_on {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1) :
    KeepsOff B ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) := by
  classical
  rw [hwDecProj_eq_sum_patSet hF E hE]
  exact KeepsOffR.one_kron (keepsOffR_sum _ _ _ fun o _ ↦
    keepsOffR_of_keepsOff (keepsOff_patSet B o))

/-- **The projector of a set invariant off `B` commutes with the decompressed projector of an
event on `B`.** -/
theorem setProj_mul_hwDecProj_on {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (n × HwReg X Z M)} (hG : Invariant B G) :
    setProj G * ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) =
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) * setProj G := by
  refine diagonal_mul_of_keepsOff (keepsOff_hwDecProj_on hF E hE) _ fun a b hab ↦ ?_
  by_cases ha : a ∈ G
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hG a b hab).mp ha)]
    rfl
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun hb ↦ ha ((hG a b hab).mpr hb)]

/-- **Pushing the decompressed projector of an event on `B` through the classical projection of
a set invariant off `B`** (the `retain` of a cut). -/
theorem conj_setProj_conj_hwDecProj_on {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (n × HwReg X Z M)} (hG : Invariant B G)
    (ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) :
    MatrixMap.conj (setProj G) (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) ρ) =
      MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) (MatrixMap.conj (setProj G) ρ) := by
  rw [← LinearMap.comp_apply (MatrixMap.conj (setProj G)), ← MatrixMap.conj_mul,
    setProj_mul_hwDecProj_on hF E hE hG, MatrixMap.conj_mul, LinearMap.comp_apply]

/-! ## The uniform probability of the registry sector -/

omit [AddCommGroup X] [AddCommGroup Z] in
/-- The fraction of the functions fixed to `h` on `A`. -/
theorem ratio_fix [Nonempty X] (A : Finset Z) (h : Z → X) :
    ((Finset.univ.filter fun f : Z → X ↦ ∀ z ∈ A, f z = h z).card : ℝ) /
        ((Fintype.card X : ℝ) ^ Fintype.card Z) = ((Fintype.card X : ℝ)⁻¹) ^ A.card := by
  have hcard := Sector.card_fix_mul_pow A h
  rw [Fintype.card_subtype] at hcard
  have : Nonempty {f : Z → X // ∀ z ∈ A, f z = h z} := ⟨⟨h, fun _ _ ↦ rfl⟩⟩
  have h₁ : ((Finset.univ.filter fun f : Z → X ↦ ∀ z ∈ A, f z = h z).card : ℝ) ≠ 0 := by
    rw [← Fintype.card_subtype]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₃ : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Nat.cast_pow, ← hcard]
  push_cast
  rw [inv_pow]
  field_simp

omit [AddCommGroup X] [AddCommGroup Z] in
/-- **The registry sector has uniform probability**
`|X|⁻¹ ^ #B.1 * (|Z|⁻¹ ^ #B.2.1 * |Z|⁻¹ ^ #B.2.2)` over the total tables. -/
theorem uniform_secEvent3 [Nonempty X] [Nonempty Z] (B : Registry X Z)
    (t : (Z → X) × (X → Z) × (X → Z))
    [DecidablePred fun u : (Z → X) × (X → Z) × (X → Z) ↦ SecEvent3 B t (ofFunDbs u)] :
    ((Finset.univ.filter fun u : (Z → X) × (X → Z) × (X → Z) ↦
        SecEvent3 B t (ofFunDbs u)).card : ℝ) / Fintype.card ((Z → X) × (X → Z) × (X → Z)) =
      ((Fintype.card X : ℝ)⁻¹) ^ B.1.card *
        (((Fintype.card Z : ℝ)⁻¹) ^ B.2.1.card * ((Fintype.card Z : ℝ)⁻¹) ^ B.2.2.card) := by
  have hfilt : (Finset.univ.filter fun u : (Z → X) × (X → Z) × (X → Z) ↦
      SecEvent3 B t (ofFunDbs u)) =
      (Finset.univ.filter fun f : Z → X ↦ ∀ z ∈ B.1, f z = t.1 z) ×ˢ
        ((Finset.univ.filter fun f : X → Z ↦ ∀ x ∈ B.2.1, f x = t.2.1 x) ×ˢ
          (Finset.univ.filter fun f : X → Z ↦ ∀ x ∈ B.2.2, f x = t.2.2 x)) := by
    ext u
    simp [SecEvent3, ofFunDbs, Database.ofFun]
  have hden : (Fintype.card ((Z → X) × (X → Z) × (X → Z)) : ℝ) =
      ((Fintype.card X : ℝ) ^ Fintype.card Z) *
        (((Fintype.card Z : ℝ) ^ Fintype.card X) * ((Fintype.card Z : ℝ) ^ Fintype.card X)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    push_cast
    ring
  rw [hfilt, Finset.card_product, Finset.card_product, hden, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_comm, mul_div_mul_comm, ratio_fix, ratio_fix, ratio_fix]

end proj

end leanSphincs.QuantumGame.StaticWave.Triple

end
