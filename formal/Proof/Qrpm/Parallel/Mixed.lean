module

public import Proof.Quantum.Parallel.AddressBlocks
public import Proof.Qrpm.Parallel.Round

@[expose] public section

/-!
# The mixed sublayer of the three sponge ports, split into port groups

A sublayer of the parallel simulator is one port vector `b : Fin P → SpongePort` on the register
`Round.Lane X Z b` (address tuple and response tuple, with factors depending on the port of each
wire), next to the shared table register `S`. Its operator is the port

`portOp C (layerRead read b) = (1 ⊗ C) · T · (1 ⊗ C)`,

`T` adding to every response the lookup of its own address in its own port (for runtime 2 this is
`Round.layerKraus2`, `C = compressReg`).

For each port `p` the wires of `p` form a homogeneous group: `groupEquiv b p` splits the register
into the `cnt b p` wires of `p`, as a `Quantum.Parallel.Lane` of addresses `Addr X Z p` and
responses `Resp X Z p`, and a spectator holding the other wires. Through it the group's
translation is `layerOp C (allRead (read p))` (`groupOp`, `groupOp_eq`), and the sublayer is the
product of the three groups, `h` first (`portOp_layerRead_eq_groups`):

`portOp C (layerRead read b) = G_{k'} · G_k · G_h`.

Equal numeric keys in different ports are different addresses: they lie in different groups.
-/

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel Round

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {P : ℕ}

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem cast_add_read (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) {q p : SpongePort}
    (h : q = p) (s : S) (a : Addr X Z q) (y : Resp X Z q) :
    cast (congrArg (Resp X Z) h) (y + read q s a) =
      cast (congrArg (Resp X Z) h) y + read p s (cast (congrArg (Addr X Z) h) a) := by
  subst h
  rfl

/-! ## The translation of one group -/

/-- The wires of port `p` add their lookups; the other wires are kept. -/
def groupFun (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) (b : Fin P → SpongePort)
    (p : SpongePort) (ω : Round.Lane X Z b × S) : Round.Lane X Z b × S :=
  ((ω.1.1, fun j ↦ if b j = p then ω.1.2 j + read (b j) ω.2 (ω.1.1 j) else ω.1.2 j), ω.2)

omit [Fintype X] [Fintype Z] [Fintype S] [DecidableEq S] in
theorem tableOracleEquiv_eq_groupFun (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (b : Fin P → SpongePort) :
    ⇑(tableOracleEquiv (layerRead read b)) =
      groupFun read b .k' ∘ groupFun read b .k ∘ groupFun read b .h := by
  funext ω
  refine Prod.ext (Prod.ext rfl (funext fun j ↦ ?_)) rfl
  show ω.1.2 j + read (b j) ω.2 (ω.1.1 j) = _
  simp only [groupFun, Function.comp_apply]
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
    first
    | rfl
    | exact absurd (h1.symm.trans h2) (by decide)
    | exact absurd (h1.symm.trans h3) (by decide)
    | exact absurd (h2.symm.trans h3) (by decide)
    | (exfalso; cases hb : b j <;> simp_all)

/-! ## The group of one port -/

/-- The wires of port `p`. -/
abbrev Sub (b : Fin P → SpongePort) (p : SpongePort) := {j : Fin P // b j = p}

/-- The number of wires of port `p`. -/
def cnt (b : Fin P → SpongePort) (p : SpongePort) : ℕ := Fintype.card (Sub b p)

variable (X Z) in
/-- The spectator of the group of `p`: the addresses and responses of the other wires. -/
abbrev Rest (b : Fin P → SpongePort) (p : SpongePort) :=
  ((j : {j : Fin P // ¬ b j = p}) → Addr X Z (b j)) ×
    ((j : {j : Fin P // ¬ b j = p}) → Resp X Z (b j))

instance instDecidableEqRest (b : Fin P → SpongePort) (p : SpongePort) :
    DecidableEq (Rest X Z b p) :=
  inferInstance

instance instFintypeRest (b : Fin P → SpongePort) (p : SpongePort) : Fintype (Rest X Z b p) :=
  inferInstance

instance instDecidableEqGroupLane (b : Fin P → SpongePort) (p : SpongePort) :
    DecidableEq
      (_root_.Quantum.Parallel.Lane (cnt b p) (Addr X Z p) (Resp X Z p) (Rest X Z b p)) :=
  inferInstance

instance instFintypeGroupLane (b : Fin P → SpongePort) (p : SpongePort) :
    Fintype (_root_.Quantum.Parallel.Lane (cnt b p) (Addr X Z p) (Resp X Z p) (Rest X Z b p)) :=
  inferInstance

/-- The wires of `p`, as a homogeneous tuple. -/
noncomputable def subWires (b : Fin P → SpongePort) (p : SpongePort) :
    ((j : Sub b p) → Addr X Z (b j)) × ((j : Sub b p) → Resp X Z (b j)) ≃
      (Fin (cnt b p) → Addr X Z p × Resp X Z p) :=
  ((Equiv.piCongrRight fun j : Sub b p ↦ Equiv.cast (congrArg (Addr X Z) j.2)).prodCongr
    (Equiv.piCongrRight fun j : Sub b p ↦ Equiv.cast (congrArg (Resp X Z) j.2))).trans
    ((Equiv.arrowProdEquivProdArrow (Sub b p) (fun _ ↦ Addr X Z p) (fun _ ↦ Resp X Z p)).symm.trans
      (Equiv.arrowCongr (Fintype.equivFin (Sub b p)) (Equiv.refl _)))

/-- The register of a sublayer split into the group of `p` and its spectator. -/
noncomputable def laneEquiv (b : Fin P → SpongePort) (p : SpongePort) :
    Round.Lane X Z b ≃
      _root_.Quantum.Parallel.Lane (cnt b p) (Addr X Z p) (Resp X Z p) (Rest X Z b p) :=
  ((Equiv.piEquivPiSubtypeProd (fun j ↦ b j = p) _).prodCongr
    (Equiv.piEquivPiSubtypeProd (fun j ↦ b j = p) _)).trans
    ((Equiv.prodProdProdComm _ _ _ _).trans ((subWires b p).prodCongr (Equiv.refl _)))

/-- **The group equivalence of port `p`**, keeping the table register. -/
noncomputable def groupEquiv (b : Fin P → SpongePort) (p : SpongePort) :
    Round.Lane X Z b × S ≃
      _root_.Quantum.Parallel.Lane (cnt b p) (Addr X Z p) (Resp X Z p) (Rest X Z b p) × S :=
  (laneEquiv b p).prodCongr (Equiv.refl S)

omit [Fintype X] [Fintype Z] in
theorem groupEquiv_groupFun (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (b : Fin P → SpongePort) (p : SpongePort) (ω : Round.Lane X Z b × S) :
    groupEquiv b p (groupFun read b p ω) =
      shiftFun (allRead (read p)) (groupEquiv b p ω) := by
  refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext rfl (funext fun j ↦ ?_))) rfl
  · have hj : b ((Fintype.equivFin (Sub b p)).symm i).1 = p :=
      ((Fintype.equivFin (Sub b p)).symm i).2
    have e1 : (groupEquiv b p (groupFun read b p ω)).1.1 i =
        (cast (congrArg (Addr X Z) hj) (ω.1.1 ((Fintype.equivFin (Sub b p)).symm i).1),
          cast (congrArg (Resp X Z) hj)
            (if b ((Fintype.equivFin (Sub b p)).symm i).1 = p then
              ω.1.2 ((Fintype.equivFin (Sub b p)).symm i).1 +
                read _ ω.2 (ω.1.1 ((Fintype.equivFin (Sub b p)).symm i).1)
            else ω.1.2 ((Fintype.equivFin (Sub b p)).symm i).1)) := rfl
    rw [e1, ite_eq_left_of_eq_true _ _ (eq_true hj)]
    exact Prod.ext rfl (cast_add_read read hj ω.2 _ _)
  · show (if b j.1 = p then ω.1.2 j.1 + read (b j.1) ω.2 (ω.1.1 j.1) else ω.1.2 j.1) = ω.1.2 j.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false j.2)]

/-- The table involution on the register of a sublayer. -/
def liftR (b : Fin P → SpongePort) (C : Matrix S S ℂ) :
    Matrix (Round.Lane X Z b × S) (Round.Lane X Z b × S) ℂ :=
  (1 : Matrix (Round.Lane X Z b) (Round.Lane X Z b) ℂ) ⊗ₖ C

omit [AddCommGroup X] [AddCommGroup Z] in
theorem submatrix_liftC (b : Fin P → SpongePort) (p : SpongePort) (C : Matrix S S ℂ) :
    (liftC (P := cnt b p) (A := Addr X Z p) (Y := Resp X Z p) (E := Rest X Z b p) C).submatrix
      (groupEquiv b p) (groupEquiv b p) = liftR b C := by
  ext ω' ω
  simp only [submatrix_apply, liftC, liftR, kroneckerMap_apply, Matrix.one_apply, groupEquiv,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
    (laneEquiv b p).injective.eq_iff]

theorem submatrix_shiftOp (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (b : Fin P → SpongePort) (p : SpongePort) :
    (shiftOp (E := Rest X Z b p) (allRead (P := cnt b p) (read p))).submatrix
      (groupEquiv b p) (groupEquiv b p) = basisMatrix (groupFun read b p) := by
  ext ω' ω
  simp only [submatrix_apply, shiftOp, basisMatrix_apply, ← groupEquiv_groupFun,
    (groupEquiv b p).injective.eq_iff]

/-- **The group operator of port `p`** on the register of a sublayer. -/
noncomputable def groupOp (C : Matrix S S ℂ) (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (b : Fin P → SpongePort) (p : SpongePort) :
    Matrix (Round.Lane X Z b × S) (Round.Lane X Z b × S) ℂ :=
  (layerOp C (allRead (P := cnt b p) (read p))).submatrix (groupEquiv b p) (groupEquiv b p)

theorem groupOp_eq (C : Matrix S S ℂ) (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i)
    (b : Fin P → SpongePort) (p : SpongePort) :
    groupOp C read b p = liftR b C * basisMatrix (groupFun read b p) * liftR b C := by
  rw [groupOp, layerOp, ← submatrix_mul_equiv _ _ _ (groupEquiv b p),
    ← submatrix_mul_equiv _ _ _ (groupEquiv b p), submatrix_liftC, submatrix_shiftOp]

omit [AddCommGroup X] [AddCommGroup Z] in
theorem liftR_mul_self (b : Fin P → SpongePort) {C : Matrix S S ℂ} (hC : C * C = 1) :
    liftR (X := X) (Z := Z) b C * liftR b C = 1 := by
  rw [liftR, ← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one]

/-- **The sublayer is the product of its three port groups**, `h` first. -/
theorem portOp_layerRead_eq_groups (b : Fin P → SpongePort) {C : Matrix S S ℂ} (hC : C * C = 1)
    (read : (i : SpongePort) → S → Addr X Z i → Resp X Z i) :
    portOp C (layerRead read b) =
      groupOp C read b .k' * groupOp C read b .k * groupOp C read b .h := by
  rw [groupOp_eq, groupOp_eq, groupOp_eq, portOp, tableOracle, tableOracleEquiv_eq_groupFun,
    basisMatrix_comp, basisMatrix_comp]
  have h1 := liftR_mul_self (X := X) (Z := Z) b hC
  change liftR b C * _ * liftR b C = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (liftR b C) (liftR b C), h1, Matrix.one_mul,
    ← Matrix.mul_assoc (liftR b C) (liftR b C), h1, Matrix.one_mul]

end leanSphincs.QuantumGame.Parallel.Qrpm

end
