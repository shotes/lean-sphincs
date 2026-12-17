module

public import Proof.Quantum.Parallel.AddressBlocks
public import Proof.Quantum.Parallel.Batch
public import Proof.Quantum.Parallel.Serial

@[expose] public section

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.QuantumRuntime

private theorem reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (M : Matrix B B ℂ) (ρ : Matrix A A ℂ) :
    (MatrixMap.conj M (ρ.submatrix e.symm e.symm)).submatrix e e =
      MatrixMap.conj (M.submatrix e e) ρ := by
  have h : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by
    ext; simp
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, ← submatrix_mul_equiv _ _ _ e,
    ← submatrix_mul_equiv _ _ _ e, h, conjTranspose_submatrix]

private theorem unframe {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]
    (e : A ≃ B × E) (M : Matrix (B × D) (B × D) ℂ) (ρ : Matrix (A × D) (A × D) ℂ) :
    let f := (queryEquivOut B D E).symm
    (((SubInstrument.relabel (queryEquivOut B D E)).branch () ∘ₗ
        MatrixMap.conj (M ⊗ₖ (1 : Matrix E E ℂ))) ∘ₗ
      (SubInstrument.relabel (liftEquiv e D)).branch ()) ρ =
    MatrixMap.conj ((M ⊗ₖ (1 : Matrix E E ℂ)).submatrix f f)
      (ρ.submatrix (e.prodCongr (Equiv.refl D)).symm (e.prodCongr (Equiv.refl D)).symm) := by
  dsimp only
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SubInstrument.relabel_branch_apply,
    SubInstrument.relabel_branch_apply, ← reindex, submatrix_submatrix]
  rfl

section layer

variable {Z X : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] {P : ℕ}

abbrev wiresOf (Z X : Type) [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X] : Unit → QReg :=
  fun _ ↦ QReg.of (Z × X)

variable (O : QuantumRuntime (directSpec (wiresOf Z X))) (i : Fin P → Unit)
  (M : Matrix ((Z × X) × O.D) ((Z × X) × O.D) ℂ)

private def place (j : Fin P) : Matrix ((Fin P → Z × X) × O.D) ((Fin P → Z × X) × O.D) ℂ :=
  let e := queryEquivIn (split (wiresOf Z X) i j) O.D
  (M ⊗ₖ (1 : Matrix (others (wiresOf Z X) i j) _ ℂ)).submatrix e e

private def productOp : ℕ → Matrix ((Fin P → Z × X) × O.D) ((Fin P → Z × X) × O.D) ℂ
  | 0 => 1
  | k+1 => (if hk : k < P then place O i M ⟨k,hk⟩ else 1) * productOp k

private theorem frame_product (E : QReg) (k : ℕ) (hk : k ≤ P) :
    let f := (queryEquivOut (Fin P → Z × X) O.D E).symm
    (productOp O i M k ⊗ₖ (1 : Matrix E E ℂ)).submatrix f f = serialOp (P := P) (E := E) M k := by
  dsimp only
  induction k with
  | zero => rw [productOp, one_kronecker_one, submatrix_one_equiv, serialOp]
  | succ k ih =>
    rw [productOp, serialOp, dite_eq_left (show k < P from hk), dite_eq_left (show k < P from hk),
      ← Matrix.one_mul (1 : Matrix E E ℂ), mul_kronecker_mul, ← submatrix_mul_equiv _ _ _
        (queryEquivOut (Fin P → Z × X) O.D E).symm, ih (Nat.le_of_succ_le hk)]
    congr 1
    ext x y
    simp only [place, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, wireOp,
      wireEquiv_apply, Prod.mk.injEq, queryEquivIn_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_and]
    split_ifs <;> first | rfl | tauto

variable (hM : ∀ j, (O.step j).branch () = MatrixMap.conj M)
include hM

private theorem wire_branch (j : Fin P) :
    (O.run₂ .instruments (wireCall (wiresOf Z X) i j)).branch () = MatrixMap.conj (place O i M j) := by
  rw [run₂_wireCall, SubInstrument.bind, DSubInstrument.branch_bind_unit, SubInstrument.frame_relabel]
  apply LinearMap.ext
  intro ρ
  rw [LinearMap.comp_apply, queryStep_branch_apply, DSubInstrument.branch_frame_apply, hM,
    MatrixMap.amplify_conj, SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    SubInstrument.relabel_branch_apply, submatrix_submatrix]
  exact reindex (queryEquivIn (split (wiresOf Z X) i j) O.D) _ _

private theorem prefix_branch (k : ℕ) (hk : k ≤ P) :
    (O.run₂ .instruments (serialPrefix (wiresOf Z X) i k hk)).branch () =
      MatrixMap.conj (productOp O i M k) := by
  induction k with
  | zero => rw [serialPrefix_zero, run₂_pure, SubInstrument.branch_pure_self, productOp,
      MatrixMap.conj_one]
  | succ k ih =>
    rw [run₂_serialPrefix_succ, SubInstrument.bind, DSubInstrument.branch_bind_unit,
      wire_branch O i M hM, ih, ← MatrixMap.conj_mul, productOp, dite_eq_left (show k < P from hk)]

/-- A framed parallel command is one conjugation on all query wires and the shared
runtime register. The initial relabelling keeps the caller's entire spectator. -/
theorem layer_matrix {A : QReg} (E : QReg) (e : A ≃ reg P (wiresOf Z X) i × E)
    (ρ : SubState (A × O.D)) :
    (((runtimeOf O fun _ ↦ none).run₂ .instruments (callMacro i E e)).post ρ ()).matrix =
      MatrixMap.conj (serialOp (P := P) (E := E) M P)
        (((SubInstrument.relabel e).frame O.D).post ρ ()).matrix := by
  erw [run₂_callMacro, DSubInstrument.matrix_post, DSubInstrument.matrix_post,
    SubInstrument.frame_relabel]
  simp only [SubInstrument.bind, DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self,
    LinearMap.id_comp, DSubInstrument.branch_frame_apply,
    prefix_branch O i M hM, MatrixMap.amplify_conj, SubInstrument.relabel_branch_apply]
  rw [← frame_product O i M E P le_rfl]
  exact unframe e (productOp O i M P) ρ.matrix

end layer

open _root_.Quantum.Sponge

section hw

variable {Z X T : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
  [AddCommGroup X] [AddCommGroup Z] [Fintype T] [DecidableEq T] {P : ℕ}

def tupleEquiv (P : ℕ) (Z X S : Type) :
    ((Fin P → Z × X) × S) ≃ (((Fin P → Z) × (Fin P → X)) × S) :=
  (Equiv.arrowProdEquivProdArrow (Fin P) (fun _ ↦ Z) (fun _ ↦ X)).prodCongr (Equiv.refl S)

def hardware (init : SubState (HwReg X Z T))
    (step : Unit → SubInstrument ((Z × X) × HwReg X Z T) ((Z × X) × HwReg X Z T) Unit) :
    QuantumRuntime (directSpec (wiresOf Z X)) where
  D := QReg.of (HwReg X Z T)
  init := init
  step := step

variable (init : SubState (HwReg X Z T))
  (step : Unit → SubInstrument ((Z × X) × HwReg X Z T) ((Z × X) × HwReg X Z T) Unit)
  (i : Fin P → Unit) (read : HwReg X Z T → Z → X)

private theorem place_hardware (j : Fin P) :
    let e := tupleEquiv P Z X (HwReg X Z T)
    place (hardware init step) i (hwPort read) j = (hwPort (laneRead read j)).submatrix e e := by
  exact congrArg (fun a ↦ a.submatrix (tupleEquiv P Z X (HwReg X Z T))
    (tupleEquiv P Z X (HwReg X Z T))) (submatrix_lane read j)

private theorem product_hardware (k : ℕ) (hk : k ≤ P) :
    let e := tupleEquiv P Z X (HwReg X Z T)
    productOp (hardware init step) i (hwPort read) k =
      (hwPort (prefixRead read P k)).submatrix e e := by
  dsimp only
  induction k with
  | zero => rw [hwPort_prefixRead_zero, submatrix_one_equiv]; rfl
  | succ k ih =>
    rw [hwPort_prefixRead_succ read hk,
      ← submatrix_mul_equiv _ _ _ (tupleEquiv P Z X (HwReg X Z T))]
    erw [productOp.eq_2, dite_eq_left (show k < P from hk)]
    exact congrArg₂ (· * ·) (place_hardware init step i read ⟨k,hk⟩) (ih (Nat.le_of_succ_le hk))

theorem hardware_serialPrefix (k : ℕ) (hk : k ≤ P)
    (h : ∀ t, (step t).branch () = MatrixMap.conj (hwPort read)) :
    let e := tupleEquiv P Z X (HwReg X Z T)
    ((hardware init step).run₂ .instruments (serialPrefix (wiresOf Z X) i k hk)).branch () =
      MatrixMap.conj ((hwPort (prefixRead read P k)).submatrix e e) :=
  (prefix_branch (hardware init step) i (hwPort read) h k hk).trans
    (congrArg MatrixMap.conj (product_hardware init step i read k hk))

theorem hardware_prefix (h : ∀ t, (step t).branch () = MatrixMap.conj (hwPort read)) :
    let e := tupleEquiv P Z X (HwReg X Z T)
    ((hardware init step).run₂ .instruments (serialPrefix (wiresOf Z X) i P le_rfl)).branch () =
      MatrixMap.conj ((hwPort (batchRead read P)).submatrix e e) := by
  simpa only [prefixRead_of_le read (le_refl P)] using
    hardware_serialPrefix init step i read P le_rfl h

end hw
end leanSphincs.QuantumGame.Parallel
