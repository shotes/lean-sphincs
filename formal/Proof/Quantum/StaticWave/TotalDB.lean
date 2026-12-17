module

public import Proof.Quantum.StaticWave.Triple
public import Proof.Quantum.Read.NoBot

@[expose] public section

/-!
# No empty decompressed cell, preserved by the cuts of the pruned games

`DecNoBot ρ` says that `ρ`, in the basis where every database cell is decompressed, is supported on
registers whose three databases have no empty cell (`Quantum.Sponge.NoBot`). Equivalently
(`decNoBot_iff`), `ρ` is fixed by the decompressed no-bottom projector
`noBotProj = 1 ⊗ hwDecProj (noBotSet M)`.

* **Clear projections** (`commute_setProj_noBotProj`, `decNoBot_conj_setProj`, `decNoBot_retain`):
  the projector of any set `G` whose membership depends only on the frame, on which cells of
  `h, k, k'` hold a value (the *shape*, not the values), and on the classical data
  (`ShapeInvariant`) commutes with `noBotProj`. One cell at a time: the decompressed projector on
  "the cell holds a value" is `C Π C = 1 - |u⟩⟨u|`, which joins only `⊥` with `⊥` and values with
  values (`cellCompress_someProj_entry`), so it commutes with every shape-invariant diagonal; the
  no-bottom projector is the product over all cells.
* **Decompressed events** (`decNoBot_ecut`): every `Sector.ecut E` (diagonal projectors in the
  same decompressed basis commute).
* **Local operations, calls, runs** (`decNoBot_frame`, `runtimeR_queryStep_decNoBot`,
  `runtimeR_run₂_decNoBot`), with substate forms, and **the initial state** (`decNoBot_init`).
-/

open Matrix IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.StaticWave.TotalDB

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

/-! ## One cell -/

section cell

variable {Y : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem cellCompress_someProj_none_some (y' : Y) :
    (cellCompress Y * cellSomeProj Y * cellCompress Y) none (some y') = 0 := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [cellSomeProj, mul_diagonal, cellCompress_none_none, zero_mul, zero_add,
    cellCompress_none_some, Option.isSome_some, ↓reduceIte, mul_one, cellCompress_some_some]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN, sub_self, mul_zero]

theorem cellCompress_someProj_some_none (y : Y) :
    (cellCompress Y * cellSomeProj Y * cellCompress Y) (some y) none = 0 := by
  have hN : (Fintype.card Y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [cellSomeProj, mul_diagonal, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_mul, zero_add, Option.isSome_some, mul_one, cellCompress_some_some,
    cellCompress_some_none]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN, sub_self, zero_mul]

/-- **The decompressed projector on "the cell holds a value" keeps the shape**: it joins `⊥` only
with `⊥` and values only with values. -/
theorem cellCompress_someProj_entry {o o' : Option Y}
    (h : (cellCompress Y * cellSomeProj Y * cellCompress Y) o o' ≠ 0) : o.isSome = o'.isSome := by
  rcases o with _ | y <;> rcases o' with _ | y'
  · rfl
  · exact absurd (cellCompress_someProj_none_some y') h
  · exact absurd (cellCompress_someProj_some_none y) h
  · rfl

end cell

/-! ## Shapes -/

section shape

variable {X Z : Type} {M : Type}

/-- **The shape** of a database triple: which cells hold a value. -/
def shape (D : DbReg X Z) : (Z → Bool) × (X → Bool) × (X → Bool) :=
  (fun z ↦ (D.1 z).isSome, fun x ↦ (D.2.1 x).isSome, fun x ↦ (D.2.2 x).isSome)

/-- A set of framed basis states **depending only on the frame, the shape and the classical
data** (not on the database values). -/
def ShapeInvariant {n : Type} (G : Set (n × HwReg X Z M)) : Prop :=
  ∀ a b, a.1 = b.1 → shape a.2.1 = shape b.2.1 → a.2.2 = b.2.2 → (a ∈ G ↔ b ∈ G)

/-- A diagonal operator commutes with an operator whose nonzero entries join basis states where
the diagonal agrees. -/
theorem diagonal_mul_of_entries {N : Type} [Fintype N] [DecidableEq N] (d : N → ℂ)
    (K : Matrix N N ℂ) (h : ∀ a b, K a b ≠ 0 → d a = d b) :
    diagonal d * K = K * diagonal d := by
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases hab : K a b = 0
  · rw [hab, mul_zero, zero_mul]
  · rw [h a b hab, mul_comm]

theorem indicator_eq_of_shapeInvariant {n : Type} {G : Set (n × HwReg X Z M)}
    (hG : ShapeInvariant G) {a b : n × HwReg X Z M} (h₁ : a.1 = b.1)
    (h₂ : shape a.2.1 = shape b.2.1) (h₃ : a.2.2 = b.2.2) :
    G.indicator (1 : n × HwReg X Z M → ℂ) a = G.indicator 1 b := by
  by_cases ha : a ∈ G
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hG a b h₁ h₂ h₃).mp ha)]
    rfl
  · rw [Set.indicator_of_notMem ha,
      Set.indicator_of_notMem fun hb ↦ ha ((hG a b h₁ h₂ h₃).mpr hb)]

end shape

/-! ## The no-bottom projector commutes with shape-invariant diagonals -/

section commute

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {n : Type} [Fintype n] [DecidableEq n]

theorem one_kron_someH (z : Z) :
    (1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | (fun o : Option X ↦ o.isSome = true)
      (s.1.1 z)} = liftCell (lensH n M z) (cellCompress X * cellSomeProj X * cellCompress X) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensH n M z) (fun s ↦ s.1.1 z)
    (fun _ ↦ rfl) fun o : Option X ↦ if o.isSome = true then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.1 z) (fun o : Option X ↦ o.isSome = true), hG,
    conj_lensH]
  rfl

theorem one_kron_someK (x : X) :
    (1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | (fun o : Option Z ↦ o.isSome = true)
      (s.1.2.1 x)} = liftCell (lensK n M x) (cellCompress Z * cellSomeProj Z * cellCompress Z) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensK n M x) (fun s ↦ s.1.2.1 x)
    (fun _ ↦ rfl) fun o : Option Z ↦ if o.isSome = true then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.2.1 x) (fun o : Option Z ↦ o.isSome = true), hG,
    conj_lensK]
  rfl

theorem one_kron_someK' (x : X) :
    (1 : Matrix n n ℂ) ⊗ₖ hwDecProj {s : HwReg X Z M | (fun o : Option Z ↦ o.isSome = true)
      (s.1.2.2 x)} =
      liftCell (lensK' n M x) (cellCompress Z * cellSomeProj Z * cellCompress Z) := by
  have hG := one_kron_diagonal_eq_liftCell (n := n) (lensK' n M x) (fun s ↦ s.1.2.2 x)
    (fun _ ↦ rfl) fun o : Option Z ↦ if o.isSome = true then 1 else 0
  rw [one_kron_hwDecProj_eq (fun s ↦ s.1.2.2 x) (fun o : Option Z ↦ o.isSome = true), hG,
    conj_lensK']
  rfl

variable {G : Set (n × HwReg X Z M)}

theorem commute_liftCell_lensH (hG : ShapeInvariant G) (z : Z) :
    Commute (setProj G) (liftCell (lensH n M z) (cellCompress X * cellSomeProj X * cellCompress X)) :=
  diagonal_mul_of_entries _ _ fun a b hab ↦ by
    have h₂ := Sector.liftCell_ne_zero _ _ hab
    have h₁ := cellCompress_someProj_entry (by
      rw [liftCell_apply] at hab
      exact left_ne_zero_of_mul hab)
    obtain ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ := a
    obtain ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ := b
    simp only [lensH, lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at h₁ h₂
    obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := h₂
    refine indicator_eq_of_shapeInvariant hG hpq ?_ hw
    refine Prod.ext (funext fun z' ↦ ?_) (Prod.ext ?_ ?_)
    · show (d₁ z').isSome = (e₁ z').isSome
      by_cases hz : z' = z
      · subst hz
        exact h₁
      · exact congrArg Option.isSome (congrFun hd₁ ⟨z', hz⟩)
    · show (fun x ↦ (d₂ x).isSome) = fun x ↦ (e₂ x).isSome
      rw [hd₂]
    · show (fun x ↦ (d₃ x).isSome) = fun x ↦ (e₃ x).isSome
      rw [hd₃]

theorem commute_liftCell_lensK (hG : ShapeInvariant G) (x : X) :
    Commute (setProj G) (liftCell (lensK n M x) (cellCompress Z * cellSomeProj Z * cellCompress Z)) :=
  diagonal_mul_of_entries _ _ fun a b hab ↦ by
    have h₂ := Sector.liftCell_ne_zero _ _ hab
    have h₁ := cellCompress_someProj_entry (by
      rw [liftCell_apply] at hab
      exact left_ne_zero_of_mul hab)
    obtain ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ := a
    obtain ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ := b
    simp only [lensK, lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at h₁ h₂
    obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := h₂
    refine indicator_eq_of_shapeInvariant hG hpq ?_ hw
    refine Prod.ext ?_ (Prod.ext (funext fun x' ↦ ?_) ?_)
    · show (fun z ↦ (d₁ z).isSome) = fun z ↦ (e₁ z).isSome
      rw [hd₁]
    · show (d₂ x').isSome = (e₂ x').isSome
      by_cases hx : x' = x
      · subst hx
        exact h₁
      · exact congrArg Option.isSome (congrFun hd₂ ⟨x', hx⟩)
    · show (fun y ↦ (d₃ y).isSome) = fun y ↦ (e₃ y).isSome
      rw [hd₃]

theorem commute_liftCell_lensK' (hG : ShapeInvariant G) (x : X) :
    Commute (setProj G)
      (liftCell (lensK' n M x) (cellCompress Z * cellSomeProj Z * cellCompress Z)) :=
  diagonal_mul_of_entries _ _ fun a b hab ↦ by
    have h₂ := Sector.liftCell_ne_zero _ _ hab
    have h₁ := cellCompress_someProj_entry (by
      rw [liftCell_apply] at hab
      exact left_ne_zero_of_mul hab)
    obtain ⟨p, ⟨d₁, d₂, d₃⟩, w⟩ := a
    obtain ⟨q, ⟨e₁, e₂, e₃⟩, w'⟩ := b
    simp only [lensK', lensL_apply, lensR_apply, Equiv.funSplitAt_apply, Prod.mk.injEq] at h₁ h₂
    obtain ⟨hpq, ⟨hd₁, hd₂, hd₃⟩, hw⟩ := h₂
    refine indicator_eq_of_shapeInvariant hG hpq ?_ hw
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun x' ↦ ?_))
    · show (fun z ↦ (d₁ z).isSome) = fun z ↦ (e₁ z).isSome
      rw [hd₁]
    · show (fun y ↦ (d₂ y).isSome) = fun y ↦ (e₂ y).isSome
      rw [hd₂]
    · show (d₃ x').isSome = (e₃ x').isSome
      by_cases hx : x' = x
      · subst hx
        exact h₁
      · exact congrArg Option.isSome (congrFun hd₃ ⟨x', hx⟩)

variable (M) in
/-- The registers whose `h` cells in `T` hold values. -/
def someH (T : Finset Z) : Set (HwReg X Z M) := {s | ∀ z ∈ T, (s.1.1 z).isSome}

variable (M) in
/-- The registers whose `k` cells in `T` hold values. -/
def someK (T : Finset X) : Set (HwReg X Z M) := {s | ∀ x ∈ T, (s.1.2.1 x).isSome}

variable (M) in
/-- The registers whose `k'` cells in `T` hold values. -/
def someK' (T : Finset X) : Set (HwReg X Z M) := {s | ∀ x ∈ T, (s.1.2.2 x).isSome}

instance someH.instDecidablePred (T : Finset Z) : DecidablePred (· ∈ someH (X := X) M T) :=
  fun s ↦ inferInstanceAs (Decidable (∀ z ∈ T, (s.1.1 z).isSome))

instance someK.instDecidablePred (T : Finset X) : DecidablePred (· ∈ someK (Z := Z) M T) :=
  fun s ↦ inferInstanceAs (Decidable (∀ x ∈ T, (s.1.2.1 x).isSome))

instance someK'.instDecidablePred (T : Finset X) : DecidablePred (· ∈ someK' (Z := Z) M T) :=
  fun s ↦ inferInstanceAs (Decidable (∀ x ∈ T, (s.1.2.2 x).isSome))

theorem commute_someH (hG : ShapeInvariant G) (T : Finset Z) :
    Commute (setProj G) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (someH M T)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact Commute.one_right _
  | insert a T _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun o : Option X ↦ o.isSome = true) (s.1.1 a)} (someH M T)
      (someH M (insert a T)) fun s ↦ by simp [someH], Triple.one_kron_mul, one_kron_someH]
    exact (commute_liftCell_lensH hG a).mul_right ih

theorem commute_someK (hG : ShapeInvariant G) (T : Finset X) :
    Commute (setProj G) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (someK M T)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact Commute.one_right _
  | insert a T _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun o : Option Z ↦ o.isSome = true) (s.1.2.1 a)} (someK M T)
      (someK M (insert a T)) fun s ↦ by simp [someK], Triple.one_kron_mul, one_kron_someK]
    exact (commute_liftCell_lensK hG a).mul_right ih

theorem commute_someK' (hG : ShapeInvariant G) (T : Finset X) :
    Commute (setProj G) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (someK' M T)) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Sector.hwDecProj_of_forall _ fun _ z hz ↦ absurd hz (Finset.notMem_empty z),
      one_kronecker_one]
    exact Commute.one_right _
  | insert a T _ ih =>
    rw [← Sector.hwDecProj_mul_hwDecProj
      {s : HwReg X Z M | (fun o : Option Z ↦ o.isSome = true) (s.1.2.2 a)} (someK' M T)
      (someK' M (insert a T)) fun s ↦ by simp [someK'], Triple.one_kron_mul, one_kron_someK']
    exact (commute_liftCell_lensK' hG a).mul_right ih

variable (M) in
/-- The registers whose databases have no empty cell. -/
def noBotSet : Set (HwReg X Z M) := {s | NoBotDb s.1}

instance noBotSet.instDecidablePred : DecidablePred (· ∈ noBotSet (X := X) (Z := Z) M) :=
  fun s ↦ inferInstanceAs (Decidable ((∀ z, (s.1.1 z).isSome) ∧ (∀ x, (s.1.2.1 x).isSome) ∧
    ∀ x, (s.1.2.2 x).isSome))

/-- The decompressed no-bottom projector is the product over the three databases. -/
theorem hwDecProj_noBotSet :
    hwDecProj (noBotSet (X := X) (Z := Z) M) = hwDecProj (someH M Finset.univ) *
      (hwDecProj (someK M Finset.univ) * hwDecProj (someK' M Finset.univ)) := by
  rw [Sector.hwDecProj_mul_hwDecProj (someK M Finset.univ) (someK' M Finset.univ)
      {s : HwReg X Z M | s ∈ someK M Finset.univ ∧ s ∈ someK' M Finset.univ} fun _ ↦ Iff.rfl,
    Sector.hwDecProj_mul_hwDecProj _ _ (noBotSet M) fun s ↦ by
      simp [noBotSet, NoBotDb, someH, someK, someK']]

/-- **The decompressed no-bottom projector commutes with every shape-invariant clear
projection.** -/
theorem commute_setProj_noBotProj (hG : ShapeInvariant G) :
    Commute (setProj G) ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M)) := by
  rw [hwDecProj_noBotSet, Triple.one_kron_mul, Triple.one_kron_mul]
  exact (commute_someH hG _).mul_right ((commute_someK hG _).mul_right (commute_someK' hG _))

/-- **The decompressed no-bottom projector commutes with every decompressed event.** -/
theorem commute_hwDecProj_noBotProj (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] :
    Commute ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E)
      ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M)) := by
  show _ * _ = _ * _
  rw [← Triple.one_kron_mul, ← Triple.one_kron_mul,
    Sector.hwDecProj_mul_hwDecProj E (noBotSet M) {s | s ∈ E ∧ s ∈ noBotSet M} fun _ ↦ Iff.rfl,
    Sector.hwDecProj_mul_hwDecProj (noBotSet M) E {s | s ∈ E ∧ s ∈ noBotSet M}
      fun _ ↦ And.comm]

end commute

/-! ## No empty decompressed cell -/

section total

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {n : Type} [Fintype n] [DecidableEq n]

/-- **No empty decompressed cell**: in the decompressed basis, `ρ` is supported on registers
whose databases have no empty cell. -/
def DecNoBot (ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) : Prop :=
  QuerySupportedOn (fun m : n × HwReg X Z M ↦ m.2) {s | NoBot s}
    (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M) ρ)

theorem conj_conj {N N' N'' : Type} [Fintype N] [Fintype N'] (K : Matrix N'' N' ℂ)
    (L : Matrix N' N ℂ) (ρ : Matrix N N ℂ) :
    MatrixMap.conj K (MatrixMap.conj L ρ) = MatrixMap.conj (K * L) ρ := by
  rw [MatrixMap.conj_mul]
  rfl

/-- **No empty decompressed cell, as a fixed point** of the decompressed no-bottom projector. -/
theorem decNoBot_iff (ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ) :
    DecNoBot ρ ↔ MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M))
      ρ = ρ := by
  set C₁ := (1 : Matrix n n ℂ) ⊗ₖ compressReg X Z M with hC₁
  set Nd : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ :=
    diagonal fun a ↦ if a.2 ∈ noBotSet (X := X) (Z := Z) M then 1 else 0 with hNd
  have hCC : C₁ * C₁ = 1 := one_kron_compressReg_mul_self
  have hN : (1 : Matrix n n ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M) = C₁ * Nd * C₁ := by
    rw [hC₁, hNd, hwDecProj, show (diagonal fun a : n × HwReg X Z M ↦
        if a.2 ∈ noBotSet (X := X) (Z := Z) M then (1 : ℂ) else 0) =
        (1 : Matrix n n ℂ) ⊗ₖ diagonal (fun s : HwReg X Z M ↦
          if s ∈ noBotSet (X := X) (Z := Z) M then (1 : ℂ) else 0) from
        (one_kron_diagonal_snd (n := n) fun s : HwReg X Z M ↦
          if s ∈ noBotSet (X := X) (Z := Z) M then (1 : ℂ) else 0).symm, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul]
  rw [hN]
  constructor
  · intro h
    have hfix : MatrixMap.conj Nd (MatrixMap.conj C₁ ρ) = MatrixMap.conj C₁ ρ :=
      Sector.conj_diagonal_eq_of_support (fun a : n × HwReg X Z M ↦ a.2 ∈ noBotSet M) h
    calc MatrixMap.conj (C₁ * Nd * C₁) ρ
        = MatrixMap.conj C₁ (MatrixMap.conj Nd (MatrixMap.conj C₁ ρ)) := by
          rw [conj_conj, conj_conj, Matrix.mul_assoc]
      _ = ρ := by rw [hfix, conj_conj, hCC, MatrixMap.conj_one, LinearMap.id_apply]
  · intro h
    show QuerySupportedOn _ _ (MatrixMap.conj C₁ ρ)
    rw [← h, conj_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul,
      ← conj_conj]
    refine (querySupportedOn_univ (fun m : n × HwReg X Z M ↦ m.2)
      (MatrixMap.conj C₁ ρ)).conj fun m' m hK _ ↦ ?_
    by_cases he : m' = m
    · subst he
      rw [hNd, diagonal_apply_eq] at hK
      by_contra hm
      exact hK (ite_eq_right_iff.mpr fun h ↦ absurd h hm)
    · exact absurd (diagonal_apply_ne _ he) hK

/-- **A map commuting with the no-bottom projector keeps `DecNoBot`.** -/
theorem decNoBot_of_comm {n' : Type} [Fintype n'] [DecidableEq n']
    (Φ : MatrixMap (n × HwReg X Z M) (n' × HwReg X Z M))
    (hΦ : ∀ σ, Φ (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M))
      σ) = MatrixMap.conj ((1 : Matrix n' n' ℂ) ⊗ₖ hwDecProj (noBotSet (X := X) (Z := Z) M)) (Φ σ))
    {ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hρ : DecNoBot ρ) : DecNoBot (Φ ρ) := by
  rw [decNoBot_iff] at hρ ⊢
  rw [← hΦ, hρ]

/-- **A shape-invariant clear projection keeps `DecNoBot`.** -/
theorem decNoBot_conj_setProj {G : Set (n × HwReg X Z M)} (hG : ShapeInvariant G)
    {ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hρ : DecNoBot ρ) :
    DecNoBot (MatrixMap.conj (setProj G) ρ) :=
  decNoBot_of_comm (MatrixMap.conj (setProj G)) (fun σ ↦ by
    rw [conj_conj, conj_conj, commute_setProj_noBotProj hG]) hρ

/-- **A decompressed event keeps `DecNoBot`.** -/
theorem decNoBot_conj_hwDecProj (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    {ρ : Matrix (n × HwReg X Z M) (n × HwReg X Z M) ℂ} (hρ : DecNoBot ρ) :
    DecNoBot (MatrixMap.conj ((1 : Matrix n n ℂ) ⊗ₖ hwDecProj E) ρ) :=
  decNoBot_of_comm _ (fun σ ↦ by
    rw [conj_conj, conj_conj, (commute_hwDecProj_noBotProj E).eq]) hρ

/-- **`Cut.retain` of a shape-invariant set keeps `DecNoBot`.** -/
theorem decNoBot_retain {G : Set (n × HwReg X Z M)} (hG : ShapeInvariant G)
    {ρ : SubState (n × HwReg X Z M)} (hρ : DecNoBot ρ.matrix) :
    DecNoBot (Cut.retain G ρ).matrix :=
  decNoBot_conj_setProj hG hρ

/-- **`Sector.ecut` keeps `DecNoBot`.** -/
theorem decNoBot_ecut (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    {ρ : SubState (n × HwReg X Z M)} (hρ : DecNoBot ρ.matrix) :
    DecNoBot (Sector.ecut E ρ).matrix :=
  decNoBot_conj_hwDecProj E hρ

/-- **A framed local operation keeps `DecNoBot`.** -/
theorem decNoBot_frame {L : LocalSig.{u, v}} (I : L.Interp) {A : QReg} (o : L.Op A)
    (b : L.Outcome o) {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ} (hρ : DecNoBot ρ) :
    DecNoBot (((I o).frame (QReg.of (HwReg X Z M))).branch b ρ) :=
  decNoBot_of_comm _ (fun σ ↦ Sector.frame_branch_conj I o
    (D := QReg.of (HwReg X Z M)) (hwDecProj (noBotSet M)) b σ) hρ

/-- **A framed local operation keeps `DecNoBot`, on substates.** -/
theorem decNoBot_frame_post {L : LocalSig.{u, v}} (I : L.Interp) {A : QReg} (o : L.Op A)
    (b : L.Outcome o) {ρ : SubState (A × HwReg X Z M)} (hρ : DecNoBot ρ.matrix) :
    DecNoBot (((I o).frame (QReg.of (HwReg X Z M))).post ρ b).matrix :=
  decNoBot_frame I o b hρ

end total

/-! ## Support invariants in the decompressed basis, for any runtime -/

section generic

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) (C : Matrix R.D R.D ℂ)
  (hC : C * C = 1) (hCh : Cᴴ = C)

theorem conjReg_step_comm (i : spec.Port) (r : spec.Result i) :
    ((conjReg R C hC hCh).step i).branch r ∘ₗ (MatrixMap.conj C).amplifyLeft (spec.In i) =
      (MatrixMap.conj C).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r := by
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, conjReg_branch R C hC hCh,
    LinearMap.comp_assoc, LinearMap.comp_assoc, conj_one_kronecker_comp_self R C hC,
    LinearMap.comp_id]

/-- A call in the conjugated basis is the conjugated call. -/
theorem queryStep_conjReg (i : spec.Port) {A : QReg} (E : QReg) (ℓ : A ≃ spec.In i × E)
    (r : spec.Result i) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    ((conjReg R C hC hCh).queryStep i E ℓ).branch r (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ) =
      MatrixMap.conj ((1 : Matrix (spec.Out i × E) (spec.Out i × E) ℂ) ⊗ₖ C)
        ((R.queryStep i E ℓ).branch r ρ) := by
  have e := LinearMap.congr_fun (intertwines_queryStep (R₁ := R) (R₂ := conjReg R C hC hCh)
    (V := MatrixMap.conj C) (conjReg_step_comm R C hC hCh i) E ℓ r) ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj] at e
  exact e

variable (P : Set R.D)
  (hR : ∀ i r (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
    QuerySupportedOn (fun m : spec.In i × R.D ↦ m.2) P σ →
      QuerySupportedOn (fun m : spec.Out i × R.D ↦ m.2) P (((conjReg R C hC hCh).step i).branch r σ))

include hR in
/-- **A call keeps a support invariant of the conjugated basis** when every conjugated step
does. -/
theorem supportedOn_dec_queryStep (i : spec.Port) {A : QReg} (E : QReg) (ℓ : A ≃ spec.In i × E)
    (r : spec.Result i) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) P (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ)) :
    QuerySupportedOn (fun m : (spec.Out i × E) × R.D ↦ m.2) P
      (MatrixMap.conj ((1 : Matrix (spec.Out i × E) (spec.Out i × E) ℂ) ⊗ₖ C)
        ((R.queryStep i E ℓ).branch r ρ)) := by
  rw [← queryStep_conjReg R C hC hCh]
  exact supportedOn_queryStep_of_step (conjReg R C hC hCh) id P P i (hR i) E ℓ r hρ

include hR in
/-- **A whole two-register run keeps a support invariant of the conjugated basis.** -/
theorem supportedOn_dec_run₂ {L : LocalSig.{u, v}} (I : L.Interp) {A B : QReg} {α : Type w}
    (x : QuantumComp₂ L spec A B α) (a : α) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) P (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ)) :
    QuerySupportedOn (fun m : B × R.D ↦ m.2) P
      (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ C) ((R.run₂ I x).branch a ρ)) := by
  have h := supportedOn_run_of_steps (conjReg R C hC hCh) P hR I x hρ ⟨B, rfl, a⟩
  rw [run_conjReg R C hC hCh I x] at h
  rw [branch_run₂]
  exact h

end generic

/-! ## Runtime 2 with record ports -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]

/-- **The initial state of `runtimeR` has no empty decompressed cell.** -/
theorem decNoBot_init (m₀ : Finset S × M) {A : Type} [Fintype A] [DecidableEq A]
    (σ : Matrix A A ℂ) : DecNoBot (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) :=
  noBot_init (hwEmpty X Z) m₀ σ

/-- The record ports keep `NoBot` in the decompressed basis. -/
theorem stepsKeepNoBot_recStep :
    StepsKeepNoBot (X := X) (Z := Z) (M' := Finset S × M) (spec := recSpec S M) recStep :=
  stepsKeepNoBot_of_kraus _ (fun T r ↦ recKraus T r) (fun _ _ ↦ rfl) fun _ _ m' m h hm ↦
    noBot_of_clsKraus _ _ _ (fun _ ↦ keepsNoBot_one) m' m h hm

/-- **Every step of `runtimeR` keeps `NoBot` in the decompressed basis** (the per-step support
form). -/
theorem stepsKeepNoBot_runtimeR (m₀ : Finset S × M) :
    StepsKeepNoBot (runtimeR (X := X) (Z := Z) m₀).step := by
  rintro (i | T) r σ hσ
  · exact stepsKeepNoBot_spongeHardwiredRuntime (hwEmpty X Z) m₀ i r σ hσ
  · exact stepsKeepNoBot_recStep T r σ hσ

/-- **A call of `runtimeR` keeps `DecNoBot`.** -/
theorem runtimeR_queryStep_decNoBot (m₀ : Finset S × M) (i : (recHwSpec X Z S M).Port)
    {A : QReg} (E : QReg) (ℓ : A ≃ (recHwSpec X Z S M).In i × E)
    (r : (recHwSpec X Z S M).Result i)
    {ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ}
    (hρ : DecNoBot ρ) : DecNoBot (((runtimeR m₀).queryStep i E ℓ).branch r ρ) :=
  supportedOn_dec_queryStep (runtimeR m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self conjTranspose_compressReg {s | NoBot s}
    (fun i r σ hσ ↦ stepsKeepNoBot_runtimeR m₀ i r σ hσ) i E ℓ r hρ

/-- **A call of `runtimeR` keeps `DecNoBot`, on substates.** -/
theorem runtimeR_queryStep_post_decNoBot (m₀ : Finset S × M) (i : (recHwSpec X Z S M).Port)
    {A : QReg} (E : QReg) (ℓ : A ≃ (recHwSpec X Z S M).In i × E)
    (r : (recHwSpec X Z S M).Result i) {ρ : SubState (A × HwReg X Z (Finset S × M))}
    (hρ : DecNoBot ρ.matrix) : DecNoBot (((runtimeR m₀).queryStep i E ℓ).post ρ r).matrix :=
  runtimeR_queryStep_decNoBot m₀ i E ℓ r hρ

/-- **A whole two-register run of `runtimeR` keeps `DecNoBot`.** -/
theorem runtimeR_run₂_decNoBot (m₀ : Finset S × M) {L : LocalSig.{u, v}} (I : L.Interp)
    {A B : QReg} {α : Type w} (x : QuantumComp₂ L (recHwSpec X Z S M) A B α) (a : α)
    {ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ}
    (hρ : DecNoBot ρ) : DecNoBot (((runtimeR m₀).run₂ I x).branch a ρ) :=
  supportedOn_dec_run₂ (runtimeR m₀) (compressReg X Z (Finset S × M))
    compressReg_mul_self conjTranspose_compressReg {s | NoBot s}
    (fun i r σ hσ ↦ stepsKeepNoBot_runtimeR m₀ i r σ hσ) I x a hρ

/-- **A whole two-register run of `runtimeR` keeps `DecNoBot`, on substates.** -/
theorem runtimeR_run₂_post_decNoBot (m₀ : Finset S × M) {A B : QReg} {α : Type}
    (x : QComp (recHwSpec X Z S M) A B α) (a : α)
    {ρ : SubState (A × HwReg X Z (Finset S × M))} (hρ : DecNoBot ρ.matrix) :
    DecNoBot (((runtimeR m₀).run₂ .instruments x).post ρ a).matrix :=
  runtimeR_run₂_decNoBot m₀ _ x a hρ

end runtime

end leanSphincs.QuantumGame.StaticWave.TotalDB

end
