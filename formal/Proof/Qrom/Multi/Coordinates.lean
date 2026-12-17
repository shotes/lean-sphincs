module

public import Proof.Qrom.Multi.Graph

@[expose] public section

/-!
# Tagged coordinates and one source per global cell

The hidden values of all users are indexed by `Coordₙ n = Fin n × Coord` with values
`Valₙ (u, j) = Val j`: one structural response or private word per user and local coordinate.
A global value `v` restricts to user `u` (`restrict v u`); the cell of `(u, s)` is the local cell
`Coordinates.cellOf (A u) (restrict v u) s` (`cellOfₙ`). The read set of `(u, s)` is the local
read set tagged by `u` (`rdₙ`), the value set of `(u, j)` at a cell is the local `Coordinates.F`
(`Fₙ`).

* `pos_cellOfₙ`: the tagged position inverse reads `(u, s)` off the cell, whatever the values,
  for distinct public fields.
* `mem_Fₙ_cellOfₙ`, `frac_Fₙ_le`: each tagged read lies in the set the cell fixes, of weight at
  most `2^-160`.
* `sourcesₙ`: `Mass.oneSources` at `κ = hiddenRate` for the global field: the address fixes one
  row before the undisclosed value is sampled, with no union over users or children.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
open scoped ENNReal

section params

variable [Params] {n : ℕ}

/-- The tagged hidden coordinates. -/
abbrev Coordₙ (n : ℕ) := Fin n × Coord

/-- The values of the tagged coordinates. -/
abbrev Valₙ {n : ℕ} (c : Coordₙ n) : Type := Val c.2

/-- A global value of the hidden coordinates. -/
abbrev Worldₙ (n : ℕ) := (c : Coordₙ n) → Valₙ c

/-- The local value of one user. -/
def restrict (v : Worldₙ n) (u : Fin n) : (j : Coord) → Val j := fun j ↦ v (u, j)

/-- **Currying** a global value by user. -/
def curryₙ : Worldₙ n ≃ (Fin n → (j : Coord) → Val j) where
  toFun v u := restrict v u
  invFun f c := f c.1 c.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The structural responses of a global value, tagged by user. -/
def rowsₙ (v : Worldₙ n) : Fin n × Act → DigestResponse := fun us ↦ v (us.1, .inl us.2)

/-- The global cell of a tagged position: the local cell of its user. -/
noncomputable def cellOfₙ (A : Fin n → Word) (v : Worldₙ n) (us : Fin n × Act) : Address :=
  cellOf (A us.1) (restrict v us.1) us.2

variable (hsb : shakeBytes = 20480)

/-- **The tagged read set**: the local read set of the user. -/
noncomputable def rdₙ (us : Fin n × Act) : Finset (Coordₙ n) :=
  (rd hsb us.2).map (Tagged.tag us.1)

theorem mem_rdₙ {us : Fin n × Act} {c : Coordₙ n} :
    c ∈ rdₙ hsb us ↔ c.1 = us.1 ∧ c.2 ∈ rd hsb us.2 := by
  obtain ⟨u', j⟩ := c
  simp only [rdₙ, Finset.mem_map, Tagged.tag, Function.Embedding.coeFn_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, rfl, rfl⟩
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, h⟩
    exact ⟨j, h, rfl, rfl⟩

/-- The values of a tagged coordinate the cell `z` fixes. -/
noncomputable def Fₙ (z : Address) (c : Coordₙ n) : Finset (Valₙ c) := Coordinates.F z c.2

/-- **Each tagged read lies in the set its cell fixes.** -/
theorem mem_Fₙ_cellOfₙ (A : Fin n → Word) (v : Worldₙ n) (us : Fin n × Act) :
    ∀ c ∈ rdₙ hsb us, v c ∈ Fₙ (cellOfₙ A v us) c := by
  rintro ⟨u', j⟩ hc
  obtain ⟨rfl, hj⟩ := (mem_rdₙ hsb).mp hc
  exact mem_F_cellOf (A us.1) hsb (restrict v us.1) us.2 j hj

/-- **Each tagged read set weighs `2^-160`** of its coordinate. -/
theorem frac_Fₙ_le (z : Address) (c : Coordₙ n) :
    ((Fₙ z c).card : ℝ≥0∞) * (Fintype.card (Valₙ c) : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate :=
  frac_F_le z c.2

end params

/-! ## The global sources -/

variable (p : Profile) {n : ℕ} {A : Fin n → Word}

/-- **The left inverse at every global cell**, for every global value. -/
theorem pos_cellOfₙ (hA : Function.Injective A) (v : @Worldₙ p.params n)
    (us : Fin n × @Act p.params) :
    letI := p.params
    pos A (cellOfₙ A v us) = some us := by
  let _ := p.params
  exact pos_cellOf p hA us.1 (restrict v us.1) us.2

/-- The global cells are the cells of the global table `tableₙ` at the users' private tables. -/
theorem cellOfₙ_eq_tableₙ (hA : Function.Injective A) (v : @Worldₙ p.params n)
    (us : Fin n × @Act p.params) :
    letI := p.params
    cellOfₙ A v us = (tableₙ p hA fun u ↦ tab (restrict v u)).cell us (rowsₙ v) := rfl

theorem owner_cellOfₙ (hA : Function.Injective A) (v : @Worldₙ p.params n)
    (us : Fin n × @Act p.params) :
    letI := p.params
    owner A (cellOfₙ A v us) = some us.1 := by
  let _ := p.params
  exact owner_cellOf p hA us.1 (restrict v us.1) us.2

section sources

variable {X S M' : Type}

/-- **The one-source conditions for the global structural table**: with the hidden cells covered
by global cells (`hH`) and, on the invariant, a global cell that is not hardwired having an
undisclosed tagged read (`hinv`), the hidden cells have sources of weight `2^-160` per call. -/
noncomputable def sourcesₙ (hsb : @shakeBytes p.params = 20480) (hA : Function.Injective A)
    (lab : HwReg X Address (Finset S × M') → Finset (@Coordₙ p.params n))
    (Inv : @Worldₙ p.params n → HwReg X Address (Finset S × M') → Prop)
    (Hhv : @Worldₙ p.params n → Set Address)
    (hH : ∀ v z, z ∈ Hhv v → ∃ us, @cellOfₙ p.params n A v us = z)
    (hinv : ∀ v r us, Inv v r → r.2.1.1 (@cellOfₙ p.params n A v us) = none →
      ∃ t ∈ @rdₙ p.params n hsb us, t ∉ lab r) :
    Mass.Sources X Address S M' (@Coordₙ p.params n) (@Valₙ p.params n) lab Inv Hhv
      (fun _ ↦ ∅) (fun _ ↦ ∅) Mass.hiddenRate :=
  letI := p.params
  Mass.oneSources X Address S M' (Coordₙ n) Valₙ lab Inv Hhv Mass.hiddenRate (cellOfₙ A)
    (pos A) (rdₙ hsb) Fₙ hH (pos_cellOfₙ p hA) (mem_Fₙ_cellOfₙ hsb A) hinv frac_Fₙ_le

end sources

end leanSphincs.QuantumGame.Multi.Shared

end
