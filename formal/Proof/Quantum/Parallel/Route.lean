module

public import Proof.Quantum.Routing.Block

@[expose] public section

/-!
# Routing a layer lane by lane

`Quantum.Routing` routes a whole register through one query port by a single active/inactive
classification. A layer of `P` simultaneous slots needs that decision separately on every lane:
in one basis state some lanes may be answered by the port and others locally, and a superposition
may mix every pattern. The routing matrix of the layer is the product of the one-lane matrices,
reindexed so that the port wires and the workspace labels form two separate tuples:

    ⟨(t, o)| V |s⟩ = ∏ j, cell (d j) (t j, o j) (f j (s j)).

* `prepare`, `unprepare`, `route`, `route_frame`: the routing argument of
  `Quantum.Routing.route` for an arbitrary isometry `V` and an arbitrary intertwining
  `basisMatrix τ * V = V * basisMatrix σ`. Undoing applies the subisometry `V†`; nothing is
  measured or discarded.
* `embedPi_isometry`: the product matrix is an isometry, by the product-of-sums identity and the
  one-lane orthonormality `Quantum.Routing.sum_star_cell_mul_cell`. No lane is assumed distinct
  from another, and an empty layer is the one-point register.
* `basisMatrix_mul_embedPi`: lane-wise intertwining by `Quantum.Routing.cell_symm`.
-/

open Matrix
open scoped ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Route

open _root_.Quantum _root_.Quantum.Routing SubInstrument DSubInstrument

/-! ## The routing argument for an arbitrary isometry -/

section iso

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {V : Matrix B A ℂ}

/-- The adjoint of an isometry is a contraction. -/
theorem posSemidef_one_sub (hV : Vᴴ * V = 1) : (1 - (Vᴴ)ᴴ * Vᴴ).PosSemidef := by
  have hI : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have hP : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hI, sub_self, sub_zero]
  rw [conjTranspose_conjTranspose, ← hP]
  exact posSemidef_conjTranspose_mul_self _

variable (V)

/-- Prepare the routed form: the lossless gate of the isometry. -/
noncomputable def prepare (hV : Vᴴ * V = 1) : SubInstrument A B Unit :=
  ofIsometry V hV

/-- Undo the routing: the one-outcome subinstrument of the subisometry `V†`. -/
noncomputable def unprepare (hV : Vᴴ * V = 1) : SubInstrument B A Unit :=
  ofMap (MatrixMap.conj Vᴴ) (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (posSemidef_one_sub hV))

variable {V} (hV : Vᴴ * V = 1)

theorem branch_prepare (u : Unit) : (prepare V hV).branch u = MatrixMap.conj V :=
  rfl

theorem branch_unprepare (u : Unit) : (unprepare V hV).branch u = MatrixMap.conj Vᴴ :=
  rfl

theorem lossless_prepare : (prepare V hV).Lossless :=
  lossless_ofIsometry _ _

/-- Undoing a preparation returns the original state exactly. -/
theorem prepare_bind_unprepare :
    ((prepare V hV).bind fun _ ↦ unprepare V hV) = SubInstrument.pure () :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    rw [branch_bind_unit, branch_prepare, branch_unprepare, ← MatrixMap.conj_mul, hV,
      MatrixMap.conj_one, branch_pure_self]

/-- Prepare, permute the routed form by `τ`, and undo: exactly the relabelling `σ` of the
source, whenever `V` intertwines `σ` with `τ`. -/
theorem route {τ : Equiv.Perm B} {σ : Equiv.Perm A}
    (h : basisMatrix τ * V = V * basisMatrix σ) :
    ((prepare V hV).bind fun _ ↦ (relabel τ).bind fun _ ↦ unprepare V hV) = relabel σ :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    rw [branch_bind_unit, branch_bind_unit, branch_prepare, branch_relabel, branch_unprepare,
      branch_relabel, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul, Matrix.mul_assoc, h,
      ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- `route` on an arbitrary right frame `F`, which may be entangled with the source. -/
theorem route_frame {τ : Equiv.Perm B} {σ : Equiv.Perm A}
    (h : basisMatrix τ * V = V * basisMatrix σ) (F : Type*) [Fintype F] [DecidableEq F] :
    (((prepare V hV).frame F).bind fun _ ↦
        (relabel (τ.prodCongr (Equiv.refl F))).bind fun _ ↦ (unprepare V hV).frame F) =
      (relabel σ).frame F := by
  rw [← SubInstrument.frame_relabel, ← SubInstrument.frame_bind, ← SubInstrument.frame_bind,
    route hV h]

end iso

/-! ## The lane-wise routing matrix -/

section pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T N : ι → Type*}
  [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]
  [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)]

/-- The routing matrix of a layer: lane `j` is classified by `f j`, an inactive lane holds the
dummy `d j` on its port wire and its label in its own workspace slot. -/
def embedPi (f : ∀ j, S j → T j ⊕ N j) (d : ∀ j, T j → ℂ) :
    Matrix ((∀ j, T j) × (∀ j, Option (N j))) (∀ j, S j) ℂ :=
  Matrix.of fun x s ↦ ∏ j, cell (d j) (x.1 j, x.2 j) (f j (s j))

@[simp]
theorem embedPi_apply (f : ∀ j, S j → T j ⊕ N j) (d : ∀ j, T j → ℂ)
    (x : (∀ j, T j) × (∀ j, Option (N j))) (s : ∀ j, S j) :
    embedPi f d x s = ∏ j, cell (d j) (x.1 j, x.2 j) (f j (s j)) :=
  rfl

variable {f : ∀ j, S j → T j ⊕ N j} {d : ∀ j, T j → ℂ}

/-- The lane-wise routing matrix is an isometry. -/
theorem embedPi_isometry (hf : ∀ j, Function.Injective (f j))
    (hd : ∀ j, ∑ t, star (d j t) * d j t = 1) : (embedPi f d)ᴴ * embedPi f d = 1 := by
  refine Matrix.ext fun s s' ↦ ?_
  have hlane : ∀ (a b : ∀ j, T j ⊕ N j),
      ∑ x : (∀ j, T j) × (∀ j, Option (N j)),
        star (∏ j, cell (d j) (x.1 j, x.2 j) (a j)) * ∏ j, cell (d j) (x.1 j, x.2 j) (b j) =
      ∏ j, if a j = b j then 1 else 0 := by
    intro a b
    calc _ = ∑ x : (∀ j, T j) × (∀ j, Option (N j)), ∏ j,
          star (cell (d j) (x.1 j, x.2 j) (a j)) * cell (d j) (x.1 j, x.2 j) (b j) := by
            simp only [star_prod, Finset.prod_mul_distrib]
      _ = ∑ t : ∀ j, T j, ∏ j, ∑ o : Option (N j),
          star (cell (d j) (t j, o) (a j)) * cell (d j) (t j, o) (b j) := by
            rw [Fintype.sum_prod_type]
            exact Fintype.sum_congr _ _ fun t ↦ (Fintype.prod_sum fun j (o : Option (N j)) ↦
              star (cell (d j) (t j, o) (a j)) * cell (d j) (t j, o) (b j)).symm
      _ = ∏ j, ∑ t : T j, ∑ o : Option (N j),
          star (cell (d j) (t, o) (a j)) * cell (d j) (t, o) (b j) :=
            (Fintype.prod_sum fun j (t : T j) ↦ ∑ o : Option (N j),
              star (cell (d j) (t, o) (a j)) * cell (d j) (t, o) (b j)).symm
      _ = _ := Fintype.prod_congr _ _ fun j ↦
            (Fintype.sum_prod_type _).symm.trans (sum_star_cell_mul_cell (hd j) (a j) (b j))
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, embedPi_apply]
  rw [hlane, Fintype.prod_boole]
  exact if_congr ⟨fun h ↦ funext fun j ↦ hf j (h j), fun h j ↦ by rw [h]⟩ rfl rfl

/-- The lane-wise routing matrix intertwines a lane-wise relabelling `σ` of the source with the
lane-wise port permutations `π` on the wires and `g` on the workspace labels. -/
theorem basisMatrix_mul_embedPi {π : ∀ j, Equiv.Perm (T j)} {g : ∀ j, Equiv.Perm (N j)}
    {σ : Equiv.Perm (∀ j, S j)} (hπ : ∀ j t, d j (π j t) = d j t)
    (hσ : ∀ s j, f j (σ s j) = Sum.map (π j) (g j) (f j (s j))) :
    basisMatrix ((Equiv.piCongrRight π).prodCongr
        (Equiv.piCongrRight fun j ↦ (g j).optionCongr)) * embedPi f d =
      embedPi f d * basisMatrix σ := by
  ext x s
  rw [basisMatrix_equiv_mul_apply, mul_basisMatrix_apply, embedPi_apply, embedPi_apply]
  refine Fintype.prod_congr _ _ fun j ↦ ?_
  rw [hσ, ← cell_symm (hπ j)]
  rfl

end pi

end leanSphincs.QuantumGame.Parallel.Route

end
