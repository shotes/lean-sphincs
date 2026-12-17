module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Persistence
public import Proof.Quantum.Hybrid.Kraus

@[expose] public section

/-!
# A decompressed sector of the `h` database fixed on a finite set of cells

For a finite set `A : Finset Z` of designated `h` cells and a table `h : Z → X`, the *sector*
`secSet M A h` is the set of hardwired registers whose decompressed `h` database holds `h z` at
every `z ∈ A`, and `secProj M A h = hwDecProj (secSet M A h)` its projector in the compressed
basis (conjugation by `compressReg`).

* **Locality** (`keepsOff_secProj`, `keepsOff_hwDecProj_onA`): `1 ⊗ secProj M A h`, and more
  generally `1 ⊗ hwDecProj E` for an event `E` looking only at the `h` cells in `A` (`OnA`), has
  nonzero entries only between basis states that agree off the `h` cells in `A` (`FAgreeOff`): a
  pattern projector is a product of one-cell operators `liftCell (lensH n M z) _`, `z ∈ A`
  (`keepsOff_patProj`, `keepsOff_cellProj`), and an event on `A` is a combination of patterns
  (`hwDecProj_eq_sum_patSet`).
* **Orthogonality** (`secProj_mul_secProj_of_ne`): sectors of tables differing on `A` are
  orthogonal.
* **Commuting with classical projections** (`diagonal_mul_of_keepsOff`, `setProj_mul_secProj`,
  `conj_setProj_conj_secProj`, `conj_setProj_conj_hwDecProj_onA`): a diagonal operator, in particular the projector `setProj G` of a
  set `G` invariant under changes of the compressed `h` cells in `A` (`SecInvariant`), commutes
  with `1 ⊗ secProj M A h`.
* **The initial mass** (`uniform_secEvent`, `trace_conj_secProj_basis`): from the empty databases
  the weight of the sector is `|X|⁻¹ ^ #A` times the trace.
* **A read of a free cell of `A` is deterministic on the sector** (`readKrausH_secProj_eq_zero`,
  `secProj_readKrausH_eq_zero`): a read of `z ∈ A`, not hardwired, with an outcome other than
  `some (h z)` annihilates the sector.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.StaticWave.Sector

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid

/-! ## The sector -/

section defs

variable {X Z : Type} [DecidableEq X] {M : Type}

/-- **The sector event** on database triples: the `h` database holds `h z` at every `z ∈ A`. -/
def SecEvent (A : Finset Z) (h : Z → X) (D : DbReg X Z) : Prop :=
  ∀ z ∈ A, D.1 z = some (h z)

instance SecEvent.instDecidablePred (A : Finset Z) (h : Z → X) :
    DecidablePred (SecEvent A h) :=
  fun D ↦ inferInstanceAs (Decidable (∀ z ∈ A, D.1 z = some (h z)))

variable (M) in
/-- **The sector** of the hardwired register: the database triple is in `SecEvent A h`. -/
def secSet (A : Finset Z) (h : Z → X) : Set (HwReg X Z M) :=
  {s | SecEvent A h s.1}

instance secSet.instDecidablePred (A : Finset Z) (h : Z → X) :
    DecidablePred (· ∈ secSet M A h) :=
  fun s ↦ inferInstanceAs (Decidable (SecEvent A h s.1))

/-- Two hardwired registers **agree off the `h` cells in `A`**: equal `h` cells outside `A`, equal
databases `k`, `k'`, equal classical data. -/
def AgreeOff (A : Finset Z) (s s' : HwReg X Z M) : Prop :=
  (∀ z ∉ A, s.1.1 z = s'.1.1 z) ∧ s.1.2 = s'.1.2 ∧ s.2 = s'.2

/-- Two framed basis states agree off the `h` cells in `A`: equal frame, registers agreeing off
`A`. -/
def FAgreeOff {n : Type} (A : Finset Z) (a b : n × HwReg X Z M) : Prop :=
  a.1 = b.1 ∧ AgreeOff A a.2 b.2

theorem AgreeOff.trans {A : Finset Z} {s s' s'' : HwReg X Z M} (h₁ : AgreeOff A s s')
    (h₂ : AgreeOff A s' s'') : AgreeOff A s s'' :=
  ⟨fun z hz ↦ (h₁.1 z hz).trans (h₂.1 z hz), h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem AgreeOff.mono {A A' : Finset Z} (hA : A ⊆ A') {s s' : HwReg X Z M}
    (h₁ : AgreeOff A s s') : AgreeOff A' s s' :=
  ⟨fun z hz ↦ h₁.1 z fun h ↦ hz (hA h), h₁.2⟩

/-- A set of framed basis states **invariant under changes of the `h` cells in `A`**: membership
depends only on the frame and on the register off the `h` cells in `A`. -/
def SecInvariant {n : Type} (A : Finset Z) (G : Set (n × HwReg X Z M)) : Prop :=
  ∀ a b, FAgreeOff A a b → (a ∈ G ↔ b ∈ G)

/-- The sector event looks only at the `h` cells in `A`. -/
theorem secEvent_iff_of_agree {A : Finset Z} (h : Z → X) {D D' : DbReg X Z}
    (hD : ∀ z ∈ A, D.1 z = D'.1 z) : SecEvent A h D ↔ SecEvent A h D' :=
  ⟨fun hs z hz ↦ (hD z hz).symm.trans (hs z hz), fun hs z hz ↦ (hD z hz).trans (hs z hz)⟩

/-- An event on database triples **looking only at the `h` cells in `A`**. -/
def OnA (A : Finset Z) (F : DbReg X Z → Prop) : Prop :=
  ∀ D D' : DbReg X Z, (∀ z ∈ A, D.1 z = D'.1 z) → (F D ↔ F D')

theorem onA_secEvent (A : Finset Z) (h : Z → X) : OnA A (SecEvent A h) :=
  fun _ _ hD ↦ secEvent_iff_of_agree h hD

end defs

/-! ## Operators that keep the register off `A` -/

section keeps

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {n : Type} [Fintype n] [DecidableEq n]

/-- An operator on the framed hardwired register **keeps the register off `A`**: its nonzero
entries join basis states agreeing off the `h` cells in `A`. -/
def KeepsOff (A : Finset Z) (N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) : Prop :=
  ∀ a b, N a b ≠ 0 → FAgreeOff A a b

theorem keepsOff_one (A : Finset Z) :
    KeepsOff A (1 : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) := by
  intro a b hab
  by_cases he : a = b
  · subst he
    exact ⟨rfl, fun _ _ ↦ rfl, rfl, rfl⟩
  · exact absurd (Matrix.one_apply_ne he) hab

theorem KeepsOff.mono {A A' : Finset Z} (hA : A ⊆ A')
    {N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hN : KeepsOff A N) : KeepsOff A' N :=
  fun a b hab ↦ ⟨(hN a b hab).1, (hN a b hab).2.mono hA⟩

theorem KeepsOff.mul {A : Finset Z} {N N' : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ}
    (hN : KeepsOff A N) (hN' : KeepsOff A N') : KeepsOff A (N * N') := by
  intro a b hab
  rw [Matrix.mul_apply] at hab
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  obtain ⟨h₁, h₂⟩ := hN a c (left_ne_zero_of_mul hc)
  obtain ⟨h₃, h₄⟩ := hN' c b (right_ne_zero_of_mul hc)
  exact ⟨h₁.trans h₃, h₂.trans h₄⟩

open scoped Classical in
/-- A nonzero entry of an operator on one cell joins basis states with the same rest. -/
theorem liftCell_ne_zero {N Y R : Type} (e : N ≃ Option Y × R)
    (B : Matrix (Option Y) (Option Y) ℂ) {a b : N} (hab : liftCell e B a b ≠ 0) :
    (e a).2 = (e b).2 := by
  rw [liftCell_apply] at hab
  by_contra hne
  exact right_ne_zero_of_mul hab (Matrix.one_apply_ne hne)

/-- An operator on cell `z` of `h` keeps the register off `{z}`. -/
theorem keepsOff_liftCell_lensH (z : Z) (B : Matrix (Option X) (Option X) ℂ) :
    KeepsOff {z} (liftCell (lensH n M z) B) := by
  rintro ⟨p, ⟨d₁, d₂₃⟩, w⟩ ⟨q, ⟨e₁, e₂₃⟩, w'⟩ hab
  have he' := liftCell_ne_zero _ B hab
  simp only [lensH, lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at he'
  obtain ⟨hpq, ⟨hd₁, hd₂₃⟩, hw⟩ := he'
  refine ⟨hpq, fun z' hz' ↦ ?_, hd₂₃, hw⟩
  have hne : z' ≠ z := fun e ↦ hz' (by simp [e])
  exact congrFun hd₁ ⟨z', hne⟩

/-- A diagonal operator invariant off `A` commutes with an operator keeping the register off
`A`. -/
theorem diagonal_mul_of_keepsOff {A : Finset Z}
    {N : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hN : KeepsOff A N)
    (d : n × HwReg X Z M → ℂ) (hd : ∀ a b, FAgreeOff A a b → d a = d b) :
    diagonal d * N = N * diagonal d := by
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases hab : N a b = 0
  · rw [hab, mul_zero, zero_mul]
  · rw [hd a b (hN a b hab), mul_comm]

/-- An operator on the register **keeps it off `A`**: its nonzero entries join registers agreeing
off the `h` cells in `A`. -/
def KeepsOffR (A : Finset Z) (N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ) : Prop :=
  ∀ s s', N s s' ≠ 0 → AgreeOff A s s'

omit [Fintype n] in
theorem KeepsOffR.one_kron {A : Finset Z} {N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ}
    (hN : KeepsOffR A N) : KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ N) := by
  rintro ⟨p, s⟩ ⟨q, s'⟩ hab
  obtain ⟨hpq, hs⟩ := one_kronecker_ne_zero hab
  exact ⟨hpq, hN s s' hs⟩

theorem keepsOffR_of_keepsOff {A : Finset Z} {N : Matrix (HwReg X Z M) (HwReg X Z M) ℂ}
    (hN : KeepsOff A ((1 : Matrix Unit Unit ℂ) ⊗ₖ N)) : KeepsOffR A N := by
  intro s s' hs
  refine (hN ((), s) ((), s') ?_).2
  rwa [kroneckerMap_apply, Matrix.one_apply_eq, one_mul]

theorem keepsOffR_sum {ι : Type} (T : Finset ι) {A : Finset Z} (c : ι → ℂ)
    (N : ι → Matrix (HwReg X Z M) (HwReg X Z M) ℂ) (hN : ∀ i ∈ T, KeepsOffR A (N i)) :
    KeepsOffR A (∑ i ∈ T, c i • N i) := by
  intro s s' hs
  rw [Matrix.sum_apply] at hs
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact hN i hi s s' (right_ne_zero_of_mul hne)

end keeps

/-! ## The sector projector -/

section proj

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {n : Type} [Fintype n] [DecidableEq n]

variable (M) in
/-- **The sector projector**, in the compressed basis: `C diag(1_{secSet}) C`. -/
noncomputable def secProj (A : Finset Z) (h : Z → X) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  hwDecProj (secSet M A h)

theorem conjTranspose_secProj (A : Finset Z) (h : Z → X) :
    (secProj M A h)ᴴ = secProj M A h :=
  conjTranspose_hwDecProj _

theorem secProj_mul_self (A : Finset Z) (h : Z → X) :
    secProj M A h * secProj M A h = secProj M A h :=
  hwDecProj_mul_self _

theorem conjTranspose_one_kron_secProj (A : Finset Z) (h : Z → X) :
    ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h)ᴴ = (1 : Matrix n n ℂ) ⊗ₖ secProj M A h := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_secProj]

theorem one_kron_secProj_mul_self (A : Finset Z) (h : Z → X) :
    ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) * ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) =
      (1 : Matrix n n ℂ) ⊗ₖ secProj M A h := by
  rw [← mul_kronecker_mul, Matrix.one_mul, secProj_mul_self]

/-- The product of two decompressed projectors is the decompressed projector of the
intersection. -/
theorem hwDecProj_mul_hwDecProj (E E' E'' : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ E')] [DecidablePred (· ∈ E'')] (hE : ∀ s, s ∈ E'' ↔ s ∈ E ∧ s ∈ E') :
    hwDecProj E * hwDecProj E' = hwDecProj E'' := by
  have hCC := compressReg_mul_self (X := X) (Z := Z) (M := M)
  have hPP : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) *
      (diagonal fun s ↦ if s ∈ E' then 1 else 0) = diagonal fun s ↦ if s ∈ E'' then 1 else 0 := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases h₁ : s ∈ E <;> by_cases h₂ : s ∈ E' <;> simp [h₁, h₂, hE s]
  unfold hwDecProj
  rw [← hPP]
  generalize compressReg X Z M = C at hCC ⊢
  generalize (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) = P
  generalize (diagonal fun s : HwReg X Z M ↦ if s ∈ E' then (1 : ℂ) else 0) = P'
  rw [show C * P * C * (C * P' * C) = C * P * (C * C) * P' * C by simp only [Matrix.mul_assoc],
    hCC, Matrix.mul_one, Matrix.mul_assoc C P P']

/-- The decompressed projector of the full event is the identity. -/
theorem hwDecProj_of_forall (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E) :
    hwDecProj E = 1 := by
  have hP : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) = 1 := by
    rw [← diagonal_one]
    congr 1
    funext s
    simp [hE s]
  rw [hwDecProj, hP, Matrix.mul_one, compressReg_mul_self]

theorem secProj_empty (h : Z → X) : secProj M ∅ h = 1 :=
  hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z)

/-- The decompressed projector of the empty event is zero. -/
theorem hwDecProj_of_forall_not (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (hE : ∀ s, s ∉ E) : hwDecProj E = 0 := by
  have hP : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) = 0 := by
    rw [← diagonal_zero]
    congr 1
    funext s
    simp [hE s]
  rw [hwDecProj, hP, Matrix.mul_zero, Matrix.zero_mul]

/-- The decompressed projector depends only on the event. -/
theorem hwDecProj_congr {E E' : Set (HwReg X Z M)} [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ E')] (hE : ∀ s, s ∈ E ↔ s ∈ E') : hwDecProj E = hwDecProj E' := by
  have hP : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) =
      diagonal fun s ↦ if s ∈ E' then 1 else 0 := by
    congr 1
    funext s
    exact if_congr (hE s) rfl rfl
  rw [hwDecProj, hwDecProj, hP]

/-- **Sectors of tables differing on `A` are orthogonal.** -/
theorem secProj_mul_secProj_of_ne (A : Finset Z) {h h' : Z → X} {z : Z} (hz : z ∈ A)
    (hne : h z ≠ h' z) : secProj M A h * secProj M A h' = 0 := by
  rw [secProj, secProj, hwDecProj_mul_hwDecProj _ _ (∅ : Set (HwReg X Z M)) fun s ↦ ?_,
    hwDecProj_of_forall_not _ fun _ hs ↦ hs]
  refine ⟨fun hs ↦ hs.elim, fun ⟨hs, hs'⟩ ↦ hne ?_⟩
  exact Option.some_injective _ ((hs z hz).symm.trans (hs' z hz))

/-! ### Locality -/

variable (M) in
/-- The registers whose `h` cells in `A` hold the pattern `o`. -/
def patSet (A : Finset Z) (o : Z → Option X) : Set (HwReg X Z M) :=
  {s | ∀ z ∈ A, s.1.1 z = o z}

instance patSet.instDecidablePred (A : Finset Z) (o : Z → Option X) :
    DecidablePred (· ∈ patSet M A o) :=
  fun s ↦ inferInstanceAs (Decidable (∀ z ∈ A, s.1.1 z = o z))

/-- The pattern on `insert a A` is the pattern on the cell `a` within the pattern on `A`. -/
theorem hwDecProj_patSet_insert (a : Z) (A : Finset Z) (o : Z → Option X) :
    hwDecProj (patSet M (insert a A) o) =
      hwDecProj {s : HwReg X Z M | (fun x : Option X ↦ x = o a) (s.1.1 a)} *
        hwDecProj (patSet M A o) := by
  refine (hwDecProj_mul_hwDecProj _ _ _ fun s ↦ ?_).symm
  simp [patSet]

/-- The decompressed projector of an event on cell `z` of `h` keeps the register off `{z}`. -/
theorem keepsOff_cellProj (z : Z) (g : Option X → Prop) [DecidablePred g] :
    KeepsOff {z} ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | g (s.1.1 z)}) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensH n M z) (fun s ↦ s.1.1 z)
    (fun _ ↦ rfl) fun o ↦ if g o then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.1 z) g, hG, conj_lensH]
  exact keepsOff_liftCell_lensH z _

/-- **Locality of a pattern projector**: a product of one-cell operators at the cells of `A`. -/
theorem keepsOff_patProj (A : Finset Z) (o : Z → Option X) :
    KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patSet M A o)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z), one_kronecker_one]
    exact keepsOff_one ∅
  | insert a A _ ih =>
    rw [hwDecProj_patSet_insert]
    have hsplit : (1 : Matrix n n ℂ) ⊗ₖ
        (hwDecProj {s : HwReg X Z M | (fun x : Option X ↦ x = o a) (s.1.1 a)} *
          hwDecProj (patSet M A o)) =
        ((1 : Matrix n n ℂ) ⊗ₖ
          hwDecProj {s : HwReg X Z M | (fun x : Option X ↦ x = o a) (s.1.1 a)}) *
          ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (patSet M A o)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [hsplit]
    exact ((keepsOff_cellProj a (fun x : Option X ↦ x = o a)).mono
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a A))).mul
      (ih.mono (Finset.subset_insert a A))

/-- **Locality of the sector projector**: `1 ⊗ secProj M A h` keeps the register off `A`. -/
theorem keepsOff_secProj (A : Finset Z) (h : Z → X) :
    KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) := by
  rw [secProj, hwDecProj_congr (E := secSet M A h) (E' := patSet M A fun z ↦ some (h z))
    fun _ ↦ Iff.rfl]
  exact keepsOff_patProj A _

open scoped Classical in
/-- **An event on the cells of `A` is a combination of patterns on `A`.** -/
theorem hwDecProj_eq_sum_patSet {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1) :
    hwDecProj E = ∑ o ∈ Finset.univ.filter (fun o : Z → Option X ↦ ∀ z ∉ A, o z = none),
      (if F (o, Database.empty, Database.empty) then (1 : ℂ) else 0) • hwDecProj (patSet M A o) := by
  set T := Finset.univ.filter (fun o : Z → Option X ↦ ∀ z ∉ A, o z = none)
  have hdiag : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) =
      ∑ o ∈ T, (if F (o, Database.empty, Database.empty) then (1 : ℂ) else 0) •
        diagonal fun s : HwReg X Z M ↦ if s ∈ patSet M A o then (1 : ℂ) else 0 := by
    ext s s'
    rw [Matrix.sum_apply]
    by_cases hss : s = s'
    · subst hss
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
      set o₀ : Z → Option X := fun z ↦ if z ∈ A then s.1.1 z else none
      have hA₀ : ∀ z ∈ A, o₀ z = s.1.1 z := fun z hz ↦ by simp [o₀, hz]
      have hN₀ : ∀ z ∉ A, o₀ z = none := fun z hz ↦ by simp [o₀, hz]
      have ho₀ : o₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN₀⟩
      rw [Finset.sum_eq_single o₀]
      · have hpat : s ∈ patSet M A o₀ := fun z hz ↦ (hA₀ z hz).symm
        have hF₀ : F (o₀, Database.empty, Database.empty) ↔ s ∈ E :=
          (hF _ _ hA₀).trans (hE s).symm
        by_cases hsE : s ∈ E
        · simp [hsE, hpat, hF₀.mpr hsE]
        · have hnF : ¬ F (o₀, Database.empty, Database.empty) := fun h ↦ hsE (hF₀.mp h)
          simp [hsE, hnF]
      · intro o ho hne
        have hnot : s ∉ patSet M A o := fun hs ↦ hne (funext fun z ↦ by
          by_cases hz : z ∈ A
          · exact (hs z hz).symm.trans (hA₀ z hz).symm
          · exact ((Finset.mem_filter.mp ho).2 z hz).trans (hN₀ z hz).symm)
        simp [hnot]
      · exact fun h ↦ absurd ho₀ h
    · rw [diagonal_apply_ne _ hss]
      refine (Finset.sum_eq_zero fun o _ ↦ ?_).symm
      rw [Matrix.smul_apply, diagonal_apply_ne _ hss, smul_zero]
  unfold hwDecProj
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Locality of the decompressed projector of an event on the cells of `A`.** -/
theorem keepsOff_hwDecProj_onA {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1) :
    KeepsOff A ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) := by
  classical
  rw [hwDecProj_eq_sum_patSet hF E hE]
  exact KeepsOffR.one_kron (keepsOffR_sum _ _ _ fun o _ ↦
    keepsOffR_of_keepsOff (keepsOff_patProj A o))

/-- **The projector of a set invariant off `A` commutes with the decompressed projector of an
event on the cells of `A`.** -/
theorem setProj_mul_hwDecProj_onA {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (n × HwReg X Z M)} (hG : SecInvariant A G) :
    setProj G * ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) =
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) * setProj G := by
  refine diagonal_mul_of_keepsOff (keepsOff_hwDecProj_onA hF E hE) _ fun a b hab ↦ ?_
  by_cases ha : a ∈ G
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hG a b hab).mp ha)]
    rfl
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun hb ↦ ha ((hG a b hab).mpr hb)]

/-- **Pushing the decompressed projector of an event on the cells of `A` through a classical
projection of a set invariant off `A`** (the `retain` of a cut). -/
theorem conj_setProj_conj_hwDecProj_onA {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (n × HwReg X Z M)} (hG : SecInvariant A G)
    (ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) :
    MatrixMap.conj (setProj G) (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) ρ) =
      MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) (MatrixMap.conj (setProj G) ρ) := by
  rw [← LinearMap.comp_apply (MatrixMap.conj (setProj G)), ← MatrixMap.conj_mul,
    setProj_mul_hwDecProj_onA hF E hE hG, MatrixMap.conj_mul, LinearMap.comp_apply]

/-- **A diagonal operator invariant off `A` commutes with the sector projector.** -/
theorem diagonal_mul_secProj (A : Finset Z) (h : Z → X) (d : n × HwReg X Z M → ℂ)
    (hd : ∀ a b, FAgreeOff A a b → d a = d b) :
    diagonal d * ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) =
      ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) * diagonal d :=
  diagonal_mul_of_keepsOff (keepsOff_secProj A h) d hd

/-- **The projector of a set invariant off `A` commutes with the sector projector.** -/
theorem setProj_mul_secProj (A : Finset Z) (h : Z → X) {G : Set (n × HwReg X Z M)}
    (hG : SecInvariant A G) :
    setProj G * ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) =
      ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) * setProj G :=
  setProj_mul_hwDecProj_onA (onA_secEvent A h) (secSet M A h) (fun _ ↦ Iff.rfl) hG

/-- **Pushing the sector through a classical projection** (the `retain` of a cut). -/
theorem conj_setProj_conj_secProj (A : Finset Z) (h : Z → X) {G : Set (n × HwReg X Z M)}
    (hG : SecInvariant A G) (ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) :
    MatrixMap.conj (setProj G) (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) ρ) =
      MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) (MatrixMap.conj (setProj G) ρ) :=
  conj_setProj_conj_hwDecProj_onA (onA_secEvent A h) (secSet M A h) (fun _ ↦ Iff.rfl) hG ρ

/-- A projector does not increase the trace of a positive semidefinite operator. -/
theorem trace_re_conj_proj_le {N : Type} [Fintype N] [DecidableEq N] {P σ : Matrix N N ℂ}
    (hP : Pᴴ = P) (hPP : P * P = P) (hσ : σ.PosSemidef) :
    (MatrixMap.conj P σ).trace.re ≤ σ.trace.re := by
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPP]
    abel
  have h₁ := (hσ.mul_mul_conjTranspose_same (1 - P)).trace_re_nonneg
  have e₁ : ((1 - P) * σ * (1 - P)ᴴ).trace = σ.trace - (P * σ).trace := by
    rw [← MatrixMap.conj_apply, MatrixMap.trace_conj_apply, hQ, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub]
  have e₂ : (MatrixMap.conj P σ).trace = (P * σ).trace := by
    rw [MatrixMap.trace_conj_apply, hP, hPP]
  rw [e₁, Complex.sub_re] at h₁
  rw [e₂]
  linarith

/-- The sector does not increase the trace. -/
theorem trace_re_conj_secProj_le (A : Finset Z) (h : Z → X)
    {σ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ secProj M A h) σ).trace.re ≤ σ.trace.re :=
  trace_re_conj_proj_le (conjTranspose_one_kron_secProj A h) (one_kron_secProj_mul_self A h) hσ

/-! ## The initial mass -/

omit [AddCommGroup X] [AddCommGroup Z] in
/-- Counting the functions fixed to `h` on `A`. -/
theorem card_fix_mul_pow (A : Finset Z) (h : Z → X) :
    Fintype.card {f : Z → X // ∀ z ∈ A, f z = h z} * Fintype.card X ^ A.card =
      Fintype.card X ^ Fintype.card Z := by
  have hc : ∀ z, Fintype.card {x : X // z ∈ A → x = h z} =
      if z ∈ A then 1 else Fintype.card X := fun z ↦ by
    by_cases hz : z ∈ A
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦
        (show (z ∈ A → x = h z) ↔ x = h z from ⟨fun f ↦ f hz, fun e _ ↦ e⟩)),
        Fintype.card_subtype_eq]
      simp [hz]
    · rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun x e ↦ absurd e hz)]
      simp [hz]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun z x ↦ z ∈ A → x = h z)),
    Fintype.card_pi]
  simp_rw [hc]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← pow_add]
  congr 1
  have hA : (Finset.univ.filter fun z ↦ ¬ z ∈ A) = Aᶜ := by
    ext z
    simp
  rw [hA, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ A)]

omit [AddCommGroup X] [AddCommGroup Z] in
/-- **The sector event has uniform probability `|X|⁻¹ ^ #A` over the total tables.** -/
theorem uniform_secEvent [Nonempty X] [Nonempty Z] (A : Finset Z) (h : Z → X)
    [DecidablePred fun t : (Z → X) × (X → Z) × (X → Z) ↦ SecEvent A h (ofFunDbs t)] :
    ((Finset.univ.filter fun t : (Z → X) × (X → Z) × (X → Z) ↦
        SecEvent A h (ofFunDbs t)).card : ℝ) / Fintype.card ((Z → X) × (X → Z) × (X → Z)) =
      ((Fintype.card X : ℝ)⁻¹) ^ A.card := by
  have hfilt : (Finset.univ.filter fun t : (Z → X) × (X → Z) × (X → Z) ↦
      SecEvent A h (ofFunDbs t)) =
      (Finset.univ.filter fun f : Z → X ↦ ∀ z ∈ A, f z = h z) ×ˢ Finset.univ := by
    ext t
    simp [SecEvent, ofFunDbs, Database.ofFun]
  have hcard := card_fix_mul_pow A h
  rw [Fintype.card_subtype] at hcard
  have : Nonempty {f : Z → X // ∀ z ∈ A, f z = h z} := ⟨⟨h, fun _ _ ↦ rfl⟩⟩
  have h₁ : ((Finset.univ.filter fun f : Z → X ↦ ∀ z ∈ A, f z = h z).card : ℝ) ≠ 0 := by
    rw [← Fintype.card_subtype]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₂ : (Fintype.card ((X → Z) × (X → Z)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₃ : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : Fintype.card ((Z → X) × (X → Z) × (X → Z)) =
      Fintype.card X ^ Fintype.card Z * Fintype.card ((X → Z) × (X → Z)) := by
    rw [Fintype.card_prod, Fintype.card_fun]
  rw [hfilt, Finset.card_product, Finset.card_univ, hden, ← hcard]
  push_cast
  rw [inv_pow]
  field_simp

open scoped Classical in
/-- **The initial sector mass is uniform**: from the empty databases, the weight of the sector is
`|X|⁻¹ ^ #A` times the trace. -/
theorem trace_conj_secProj_basis [Nonempty X] [Nonempty Z] (A : Finset Z) (h : Z → X)
    (b : Hw X Z × M) {B : Type} [Fintype B] [DecidableEq B] (ρ : Matrix B B ℂ) :
    (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj M A h)
      (ρ ⊗ₖ Matrix.single (((Database.empty, Database.empty, Database.empty), b) : HwReg X Z M)
        ((Database.empty, Database.empty, Database.empty), b) 1)).trace.re =
      ρ.trace.re * ((Fintype.card X : ℝ)⁻¹) ^ A.card := by
  rw [secProj, trace_conj_hwDecProj_basis _ (SecEvent A h) (fun _ ↦ Iff.rfl) b ρ,
    uniform_secEvent]

/-! ## Reads of the cells of `A` on the sector -/

omit [Fintype n] [DecidableEq n] in
/-- **A read of a free cell `z ∈ A` is deterministic on the sector** (sector first): from an
operator on which cell `z` is not hardwired, the sector followed by a read of `z` with an outcome
other than `some (h z)` is zero. -/
theorem secProj_readKrausH_eq_zero (A : Finset Z) (h : Z → X) {z : Z} (hz : z ∈ A)
    (upd : M → Option X → M) (r : Option X × M) (hr : r.1 ≠ some (h z)) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ secProj M A h) * hwReadKraus (.readH z upd) r *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦
        if (HwRead.readH z upd : HwRead X Z M).Free s.2 then 1 else 0) = 0 :=
  hwDecProj_mul_hwReadKraus_mul_eq_zero _ (SecEvent A h) (fun _ ↦ Iff.rfl) (.readH z upd) r
    fun _ hD hs ↦ hr (hD.symm.trans (hs z hz))

/-- **A read commutes with the sector**. -/
theorem secProj_mul_hwReadKraus (A : Finset Z) (h : Z → X) (c : HwRead X Z M) (r : c.Result) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ secProj M A h) * hwReadKraus c r =
      hwReadKraus c r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ secProj M A h) :=
  hwReadKraus_commute_hwDecProj _ (SecEvent A h) (fun _ ↦ Iff.rfl) c r

/-- **A read of a free cell `z ∈ A` is deterministic on the sector** (read first). -/
theorem readKrausH_secProj_eq_zero (A : Finset Z) (h : Z → X) {z : Z} (hz : z ∈ A)
    (upd : M → Option X → M) (r : Option X × M) (hr : r.1 ≠ some (h z)) :
    hwReadKraus (.readH z upd) r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ secProj M A h) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ diagonal fun s : HwReg X Z M ↦
        if (HwRead.readH z upd : HwRead X Z M).Free s.2 then 1 else 0) = 0 := by
  rw [← secProj_mul_hwReadKraus]
  exact secProj_readKrausH_eq_zero A h hz upd r hr

end proj

end leanSphincs.QuantumGame.StaticWave.Sector

end
