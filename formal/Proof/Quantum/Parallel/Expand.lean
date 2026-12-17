module

public import Proof.Quantum.Parallel.Labels
public import Proof.Quantum.Parallel.Operator

@[expose] public section

/-!
# The scalar expansion of a grouped program

A grouped program over `roundSpec X Z S M' P` calls the old ports of runtime 2 with record ports
and the batch port. `seqBatch` replaces each batch call by **exactly** the serialized scalar
layer of `Parallel.Serial`: the fixed-register prefix `serialPrefix` of all `P` wires of `h`, framed by
the caller's remainder (`frameBlock`), with every scalar call sent to the `h` port of
`recHwSpec` (`hLift`). The batch register `(Fin P → Z) × (Fin P → X)` is moved to the wire
register `Fin P → Z × X` before the layer and back after it (`tupEquiv`). Every other command is
kept.

* `seqBatch` is a command substitution; it unfolds command by command (`seqBatch_pure`,
  `seqBatch_primBind`, `seqBatch_queryBind_inl`, `seqBatch_queryBind_inr`), commutes with
  sequencing (`seqBatch_bind`) and is a left inverse of the left injection (`seqBatch_liftL`).
* `run_seqBatch`: against any runtime of `recHwSpec` whose batch layer runs as the step of an
  extension, the expansion runs as the grouped program against that extension.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal

universe u v w

namespace Quantum.Parallel

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly
open leanSphincs.QuantumGame (frameBlock run₂_frameBlock run_bind_leaf)
open leanSphincs.QuantumGame.Parallel (serialPrefix wiresOf tupleEquiv hardware
  hardware_serialPrefix hardware_prefix)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M'] {P : ℕ}

/-! ## The scalar `h` port and the batch register -/

variable (X Z S M') in
/-- The scalar `h` port of runtime 2 with record ports. -/
abbrev hQ : (recHwSpec X Z S M').Port := .inl (.inl (.inl .h))

variable (X Z S M') in
/-- Scalar direct calls are calls of the `h` port; local operations are kept. -/
def hLens {L : LocalSig.{u, v}} :
    Lens (QuantumComp.toIPFunctor L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)))
      (QuantumComp.toIPFunctor L (recHwSpec X Z S M')) where
  toFunA _
    | .prim o => .prim o
    | .query _ E ℓ => .query (hQ X Z S M') E ℓ
  toFunB _ c := by
    rcases c with o | ⟨_, E, ℓ⟩
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨_, E, ℓ⟩
    · rfl
    · rfl

variable (X Z S M') in
/-- A program over the scalar direct interface, with every call made at the `h` port. -/
def hLift {L : LocalSig.{u, v}} {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ω A) :
    QuantumComp L (recHwSpec X Z S M') Ω A :=
  IFreeM.mapLens (hLens X Z S M') y

/-- The left injection of the ports of `s` into those of `s.sum t`; local operations are kept. -/
def inlLens {L : LocalSig.{u, v}} {s t : QuantumOracleSpec.{0, 0}} :
    Lens (QuantumComp.toIPFunctor L s) (QuantumComp.toIPFunctor L (s.sum t)) where
  toFunA _
    | .prim o => .prim o
    | .query i E ℓ => .query (.inl i) E ℓ
  toFunB _ c := by
    rcases c with o | ⟨i, E, ℓ⟩
    · exact id
    · exact id
  src_eq _ c _ := by
    rcases c with o | ⟨i, E, ℓ⟩
    · rfl
    · rfl

/-- A program over `s`, as a program over `s.sum t`. -/
def liftL {L : LocalSig.{u, v}} {s t : QuantumOracleSpec.{0, 0}} {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L s Ω A) : QuantumComp L (s.sum t) Ω A :=
  IFreeM.mapLens inlLens y

variable (X Z) in
/-- The wire register of a layer as the batch register: address tuple and response tuple. -/
def tupEquiv (P : ℕ) :
    leanSphincs.QuantumGame.Parallel.reg P (wiresOf Z X) (fun _ ↦ ()) ≃
      (Fin P → Z) × (Fin P → X) :=
  Equiv.arrowProdEquivProdArrow (Fin P) (fun _ ↦ Z) (fun _ ↦ X)

theorem tupleEquiv_eq (P : ℕ) (D : Type) :
    tupleEquiv P Z X D = (tupEquiv X Z P).prodCongr (Equiv.refl D) :=
  rfl

/-! ## The batch command and the expansion -/

variable (S M') in
/-- **The expansion of one batch call**: the serialized scalar layer of `Parallel.Serial` on the wire
register, framed by the remainder `E` and made at the `h` port, between the moves of the batch
register to the wire register and back. -/
noncomputable def batchCmd {A : QReg} (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E) :
    QComp (recHwSpec X Z S M') A (QReg.of ((batchSpec X Z P).Out () × E)) Unit :=
  QuantumComp₂.bind
    (hLift X Z S M' (frameBlock (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl) E
      (ℓ.trans ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E)))))
    fun _ ↦ QComp.act (SubInstrument.relabel ((tupEquiv X Z P).prodCongr (Equiv.refl E)))

variable (X Z S M' P) in
/-- Each command of a grouped program: itself on the old ports, `batchCmd` at the batch. -/
noncomputable def seqSubst :
    CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} (roundSpec X Z S M' P))
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (recHwSpec X Z S M'))
  | _, .prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, .query (.inl i) E ℓ =>
    QuantumComp.queryBind (spec := recHwSpec X Z S M') i E ℓ fun b ↦
      QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, .query (.inr ()) E ℓ =>
    QuantumComp.bind (batchCmd S M' E ℓ) fun _ l ↦ QuantumComp.pure ⟨⟨()⟩, l.1.symm⟩

/-- **The scalar expansion of a grouped program**: every batch call becomes its serialized scalar
layer, every other command is kept. -/
noncomputable def seqBatch {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) :
    QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M') Ω A :=
  IFreeM.substitute (seqSubst X Z S M' P) x

section unfold

variable {Ω Ψ : QReg → Type} {A B : QReg} {α : Type}

theorem seqBatch_pure (y : Ω A) :
    seqBatch (QuantumComp.pure (L := LocalSig.instruments.{0}) (spec := roundSpec X Z S M' P) y) =
      QuantumComp.pure y :=
  rfl

theorem seqBatch_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω
        (LocalSig.instruments.{0}.next o c)) :
    seqBatch (QuantumComp.primBind o k) = QuantumComp.primBind o fun c ↦ seqBatch (k c) :=
  rfl

theorem seqBatch_queryBind_inl (i : (recHwSpec X Z S M').Port) (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M').In i × E)
    (k : (recHwSpec X Z S M').Result i →
      QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω
        (QReg.of ((recHwSpec X Z S M').Out i × E))) :
    seqBatch (QuantumComp.queryBind (spec := roundSpec X Z S M' P) (.inl i) E ℓ k) =
      QuantumComp.queryBind (spec := recHwSpec X Z S M') i E ℓ fun r ↦ seqBatch (k r) :=
  rfl

/-- A batch call becomes its layer, then the expansion of the continuation. -/
theorem seqBatch_queryBind_inr (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E)
    (k : Unit → QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω
      (QReg.of ((batchSpec X Z P).Out () × E))) :
    seqBatch (QuantumComp.queryBind (spec := roundSpec X Z S M' P) (.inr ()) E ℓ k) =
      QuantumComp.bind (batchCmd S M' E ℓ) fun _ l ↦ l.1 ▸ seqBatch (k ()) := by
  refine (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ ?_))
  obtain ⟨h, ⟨⟩⟩ := l
  subst h
  rfl

/-- A batch call with a fixed final register becomes its layer, then the expansion of the
continuation. -/
theorem seqBatch_queryBind_inr₂ (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E)
    (k : Unit → QComp (roundSpec X Z S M' P) (QReg.of ((batchSpec X Z P).Out () × E)) B α) :
    seqBatch (QuantumComp₂.queryBind (spec := roundSpec X Z S M' P) (.inr ()) E ℓ k) =
      QuantumComp₂.bind (batchCmd S M' E ℓ) fun _ ↦ seqBatch (k ()) := by
  refine (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ ?_))
  obtain ⟨h, ⟨⟩⟩ := l
  subst h
  rfl

/-- The expansion commutes with sequencing. -/
theorem seqBatch_bind (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A)
    (g : ∀ u, Ω u → QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ψ u) :
    seqBatch (x.bind g) = (seqBatch x).bind fun u y ↦ seqBatch (g u y) :=
  IFreeM.substitute_bind _ x g

/-- The expansion of a fixed-register program commutes with sequencing. -/
theorem seqBatch_bind₂ {C : QReg} {β : Type} (x : QComp (roundSpec X Z S M' P) A B α)
    (g : α → QComp (roundSpec X Z S M' P) B C β) :
    seqBatch (x.bind g) = QuantumComp₂.bind (seqBatch x) fun a ↦ seqBatch (g a) := by
  refine (IFreeM.substitute_bind _ x _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun l ↦ ?_))
  obtain ⟨h, a⟩ := l
  subst h
  rfl

/-- **The left injection is undone.** A program over the old ports, read over the grouped ports,
expands to itself. -/
theorem seqBatch_liftL (y : QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M') Ω A) :
    seqBatch (liftL (t := batchSpec X Z P) y) = y := by
  induction y using QuantumComp.inductionOn with
  | pure _ _ => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)

end unfold

/-! ## Running the expansion -/

section run

variable (X Z S M') in
/-- The `h` steps of a runtime of `recHwSpec`, as a runtime of the scalar direct interface. -/
@[reducible]
def hOf (Rt : QuantumRuntime (recHwSpec X Z S M')) :
    QuantumRuntime (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) where
  D := Rt.D
  init := Rt.init
  step _ := Rt.step (hQ X Z S M')

/-- A program lifted to the `h` port runs as the program against the `h` steps. -/
theorem run_hLift (Rt : QuantumRuntime (recHwSpec X Z S M')) {L : LocalSig.{u, v}}
    (I : L.Interp) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ω A) :
    Rt.run I (hLift X Z S M' y) = (hOf X Z S M' Rt).run I y := by
  induction y using QuantumComp.inductionOn with
  | pure _ x => exact (run_pure Rt I x).trans (run_pure (hOf X Z S M' Rt) I x).symm
  | primBind _ o k ih =>
    change Rt.run I (QuantumComp.primBind o fun b ↦ hLift X Z S M' (k b)) = _
    rw [run_primBind, run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    refine (run_queryBind Rt I (hQ X Z S M') E ℓ fun b ↦ hLift X Z S M' (k b)).trans ?_
    rw [run_queryBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)

theorem run₂_hLift (Rt : QuantumRuntime (recHwSpec X Z S M')) {L : LocalSig.{u, v}}
    (I : L.Interp) {A B : QReg} {α : Type w}
    (y : QuantumComp₂ L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) A B α) :
    Rt.run₂ I (hLift X Z S M' y) = (hOf X Z S M' Rt).run₂ I y :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective) (run_hLift Rt I y)

/-- **Running the expansion.** If every batch layer runs, against `Rt`, as the call of the batch
port of the extension of `Rt` by `step'`, the expansion runs as the grouped program against that
extension. -/
theorem run_seqBatch (Rt : QuantumRuntime (recHwSpec X Z S M'))
    (step' : ∀ j : (batchSpec X Z P).Port, SubInstrument ((batchSpec X Z P).In j × Rt.D)
      ((batchSpec X Z P).Out j × Rt.D) ((batchSpec X Z P).Result j))
    (h : ∀ {A : QReg} (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E),
      Rt.run₂ .instruments (batchCmd S M' E ℓ) = (Rt.extend step').queryStep (.inr ()) E ℓ)
    {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) :
    Rt.run .instruments (seqBatch x) = (Rt.extend step').run .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y => exact (run_pure Rt _ y).trans (run_pure (Rt.extend step') _ y).symm
  | primBind _ o k ih =>
    rw [seqBatch_primBind, run_primBind, run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    rcases i with i | u
    · refine (run_queryBind Rt _ i E ℓ fun r ↦ seqBatch (k r)).trans ?_
      rw [run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    · cases u
      refine ((congrArg (Rt.run _) (seqBatch_queryBind_inr E ℓ k)).trans
        (run_bind_leaf Rt _ _ _)).trans ?_
      refine (congrArg (fun d ↦ DSubInstrument.bind d _) (h E ℓ)).trans ?_
      exact (congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih ())).trans
        (run_queryBind (Rt.extend step') _ (.inr ()) E ℓ k).symm

end run

/-! ## A batch layer is the batched operator -/

section layer

private theorem conj_submatrix_eq {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) (ρ : Matrix α α ℂ) :
    MatrixMap.conj (M.submatrix e e) ρ =
      (MatrixMap.conj M (ρ.submatrix e.symm e.symm)).submatrix e e := by
  have h : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by
    ext; simp
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, ← submatrix_mul_equiv _ _ _ e,
    ← submatrix_mul_equiv _ _ _ e, h, conjTranspose_submatrix]

/-- **The matrix identity of a layer.** Moving the batch register to the wire register, applying
an operator conjugated by that move with the remainder `E` framed, and moving back, is applying
the operator to the batch register with `E` framed, between the relabellings of a call. -/
theorem layer_conj {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq E] (t : C ≃ B) (ℓ : A ≃ B × E) (U : Matrix (B × D) (B × D) ℂ)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    let k := t.prodCongr (Equiv.refl D)
    let ℓ' := ℓ.trans (t.symm.prodCongr (Equiv.refl E))
    (((MatrixMap.conj (U.submatrix k k ⊗ₖ (1 : Matrix E E ℂ))
        (ρ.submatrix (liftEquiv ℓ' D).symm (liftEquiv ℓ' D).symm)).submatrix
          (queryEquivOut C D E).symm (queryEquivOut C D E).symm).submatrix
        ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D)).symm
        ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D)).symm) =
      (MatrixMap.conj (U ⊗ₖ (1 : Matrix E E ℂ))
        (ρ.submatrix (queryEquivIn ℓ D).symm (queryEquivIn ℓ D).symm)).submatrix
          (queryEquivOut B D E).symm (queryEquivOut B D E).symm := by
  intro k ℓ'
  have hk : U.submatrix k k ⊗ₖ (1 : Matrix E E ℂ) =
      (U ⊗ₖ (1 : Matrix E E ℂ)).submatrix (k.prodCongr (Equiv.refl E))
        (k.prodCongr (Equiv.refl E)) := by
    ext ⟨p, e⟩ ⟨p', e'⟩
    simp
  rw [hk, conj_submatrix_eq]
  simp only [submatrix_submatrix]
  congr 1
  · congr 1
    congr 1 <;> funext ⟨⟨b, d⟩, e⟩ <;> simp [ℓ', k, liftEquiv, queryEquivIn]
  · funext ⟨⟨b, e⟩, d⟩
    simp [k, queryEquivOut]
  · funext ⟨⟨b, e⟩, d⟩
    simp [k, queryEquivOut]

/-- `layer_conj` with the relabellings written as relabelling instruments. -/
theorem layer_relabel {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (t : C ≃ B) (ℓ : A ≃ B × E) (U : Matrix (B × D) (B × D) ℂ) (ρ : Matrix (A × D) (A × D) ℂ) :
    (SubInstrument.relabel ((t.prodCongr (Equiv.refl E)).prodCongr (Equiv.refl D))).branch ()
        ((SubInstrument.relabel (queryEquivOut C D E)).branch ()
          (MatrixMap.conj (U.submatrix (t.prodCongr (Equiv.refl D)) (t.prodCongr (Equiv.refl D))
              ⊗ₖ (1 : Matrix E E ℂ))
            ((SubInstrument.relabel
              (liftEquiv (ℓ.trans (t.symm.prodCongr (Equiv.refl E))) D)).branch () ρ))) =
      (SubInstrument.relabel (queryEquivOut B D E)).branch ()
        ((MatrixMap.conj U).amplify E ((SubInstrument.relabel (queryEquivIn ℓ D)).branch () ρ)) := by
  simp only [SubInstrument.relabel_branch_apply, MatrixMap.amplify_conj]
  exact layer_conj t ℓ U ρ

variable [AddCommGroup X] [AddCommGroup Z]

variable (X Z S M') in
/-- A runtime of `recHwSpec` on the hardwired register. -/
@[reducible]
def hwRt (init : SubState (HwReg X Z (Finset S × M')))
    (step : ∀ i, SubInstrument ((recHwSpec X Z S M').In i × HwReg X Z (Finset S × M'))
      ((recHwSpec X Z S M').Out i × HwReg X Z (Finset S × M')) ((recHwSpec X Z S M').Result i)) :
    QuantumRuntime (recHwSpec X Z S M') where
  D := QReg.of (HwReg X Z (Finset S × M'))
  init := init
  step := step

/-- **A batch layer is the batched operator.** Against a runtime on the hardwired register whose
`h` step is the port of `read`, the expansion of a batch call is the call of the batch port whose
step is the port of the batched read `batchRead read P`. -/
theorem run₂_batchCmd_hwRt (init : SubState (HwReg X Z (Finset S × M')))
    (step : ∀ i, SubInstrument ((recHwSpec X Z S M').In i × HwReg X Z (Finset S × M'))
      ((recHwSpec X Z S M').Out i × HwReg X Z (Finset S × M')) ((recHwSpec X Z S M').Result i))
    (read : HwReg X Z (Finset S × M') → Z → X)
    (hread : ∀ r, (step (hQ X Z S M')).branch r = MatrixMap.conj (hwPort read))
    (step' : ∀ j : (batchSpec X Z P).Port,
      SubInstrument ((batchSpec X Z P).In j × HwReg X Z (Finset S × M'))
        ((batchSpec X Z P).Out j × HwReg X Z (Finset S × M')) ((batchSpec X Z P).Result j))
    (hstep' : ∀ r, (step' ()).branch r = MatrixMap.conj (hwPort (batchRead read P)))
    {A : QReg} (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E) :
    (hwRt X Z S M' init step).run₂ .instruments (batchCmd S M' E ℓ) =
      ((hwRt X Z S M' init step).extend step').queryStep (.inr ()) E ℓ := by
  have hp : ((hOf X Z S M' (hwRt X Z S M' init step)).run₂ .instruments
      (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl)).branch () =
        MatrixMap.conj ((hwPort (batchRead read P)).submatrix (tupleEquiv P Z X _)
          (tupleEquiv P Z X _)) :=
    hardware_prefix init (fun _ ↦ step (hQ X Z S M')) (fun _ ↦ ()) read fun _ ↦ hread ()
  refine DSubInstrument.ext (funext fun u ↦ LinearMap.ext fun ρ ↦ ?_)
  cases u
  refine Eq.trans ?_ (queryStep_branch_apply (R := (hwRt X Z S M' init step).extend step')
    (.inr ()) E ℓ () ρ).symm
  erw [DSubInstrument.branch_frame_apply, hstep' ()]
  rw [batchCmd]
  erw [run₂_bind, run₂_hLift, run₂_act, run₂_frameBlock]
  simp only [SubInstrument.bind, DSubInstrument.branch_bind_unit, SubInstrument.branch_pure_self,
    LinearMap.id_comp, LinearMap.comp_apply, DSubInstrument.branch_frame_apply,
    SubInstrument.frame_relabel]
  rw [hp, MatrixMap.amplify_conj]
  exact layer_relabel (tupEquiv X Z P) ℓ _ ρ

end layer

/-! ## The two runtimes -/

section runtimes

variable [AddCommGroup X] [AddCommGroup Z]

/-- The observed laws of the expansion are those of the grouped program against the extension. -/
theorem evalDistMap_seqBatch (Rt : QuantumRuntime (recHwSpec X Z S M'))
    (step' : ∀ j : (batchSpec X Z P).Port, SubInstrument ((batchSpec X Z P).In j × Rt.D)
      ((batchSpec X Z P).Out j × Rt.D) ((batchSpec X Z P).Result j))
    (h : ∀ {A : QReg} (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E),
      Rt.run₂ .instruments (batchCmd S M' E ℓ) = (Rt.extend step').queryStep (.inr ()) E ℓ)
    {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, Ω u) → γ) :
    Rt.evalDistMap .instruments (seqBatch x) ρ f =
      (Rt.extend step').evalDistMap .instruments x ρ f := by
  unfold QuantumRuntime.evalDistMap QuantumRuntime.jointPost
  rw [run_seqBatch Rt step' h x]
  rfl

variable [Nonempty X] [Nonempty Z]

/-- **Runtime 2.** A batch layer against `runtimeR` is the batched `h` call of `roundR`. -/
theorem run₂_batchCmd_runtimeR (m₀ : Finset S × M') {A : QReg} (E : QReg)
    (ℓ : A ≃ (batchSpec X Z P).In () × E) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (batchCmd S M' E ℓ) =
      (roundR X Z P m₀).queryStep (.inr ()) E ℓ :=
  run₂_batchCmd_hwRt (runtimeR (X := X) (Z := Z) m₀).init (runtimeR (X := X) (Z := Z) m₀).step
    readH2 (fun r ↦ runtime2_branch m₀ (.inl (.inl .h)) r)
    (batchStep2 X Z (Finset S × M') P) (fun r ↦ batchStep2_branch P () r) E ℓ

/-- **Runtime 1.** A batch layer against `runtime1R` is the batched `h` call of `round1R`. -/
theorem run₂_batchCmd_runtime1R (L : Hw X Z) (m₀ : Finset S × M') {A : QReg} (E : QReg)
    (ℓ : A ≃ (batchSpec X Z P).In () × E) :
    (runtime1R X Z L m₀).run₂ .instruments (batchCmd S M' E ℓ) =
      (round1R X Z P L m₀).queryStep (.inr ()) E ℓ :=
  run₂_batchCmd_hwRt (runtime1R X Z L m₀).init (runtime1R X Z L m₀).step
    (readH1 L) (fun r ↦ runtime1_branch L m₀ (.inl (.inl .h)) r)
    (batchStep1 X Z (Finset S × M') L P) (fun r ↦ batchStep1_branch L P () r) E ℓ

/-- **The expansion runs against runtime 2 as the grouped program against `roundR`.** -/
theorem run_seqBatch_runtimeR (m₀ : Finset S × M') {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) :
    (runtimeR (X := X) (Z := Z) m₀).run .instruments (seqBatch x) =
      (roundR X Z P m₀).run .instruments x :=
  run_seqBatch (runtimeR (X := X) (Z := Z) m₀) (batchStep2 X Z (Finset S × M') P)
    (fun E ℓ ↦ run₂_batchCmd_runtimeR m₀ E ℓ) x

/-- **The expansion runs against runtime 1 as the grouped program against `round1R`.** -/
theorem run_seqBatch_runtime1R (L : Hw X Z) (m₀ : Finset S × M') {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) :
    (runtime1R X Z L m₀).run .instruments (seqBatch x) =
      (round1R X Z P L m₀).run .instruments x :=
  run_seqBatch (runtime1R X Z L m₀) (batchStep1 X Z (Finset S × M') L P)
    (fun E ℓ ↦ run₂_batchCmd_runtime1R L m₀ E ℓ) x

theorem evalDistMap_seqBatch_runtimeR (m₀ : Finset S × M') {Ω : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A) (ρ : SubState A)
    {γ : Type*} [MeasurableSpace γ] (f : (Σ u, Ω u) → γ) :
    (runtimeR (X := X) (Z := Z) m₀).evalDistMap .instruments (seqBatch x) ρ f =
      (roundR X Z P m₀).evalDistMap .instruments x ρ f :=
  evalDistMap_seqBatch (runtimeR (X := X) (Z := Z) m₀) (batchStep2 X Z (Finset S × M') P)
    (fun E ℓ ↦ run₂_batchCmd_runtimeR m₀ E ℓ) x ρ f

theorem evalDistMap_seqBatch_runtime1R (L : Hw X Z) (m₀ : Finset S × M') {Ω : QReg → Type}
    {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (roundSpec X Z S M' P) Ω A)
    (ρ : SubState A) {γ : Type*} [MeasurableSpace γ] (f : (Σ u, Ω u) → γ) :
    (runtime1R X Z L m₀).evalDistMap .instruments (seqBatch x) ρ f =
      (round1R X Z P L m₀).evalDistMap .instruments x ρ f :=
  evalDistMap_seqBatch (runtime1R X Z L m₀) (batchStep1 X Z (Finset S × M') L P)
    (fun E ℓ ↦ run₂_batchCmd_runtime1R L m₀ E ℓ) x ρ f

end runtimes

end Quantum.Parallel

end
