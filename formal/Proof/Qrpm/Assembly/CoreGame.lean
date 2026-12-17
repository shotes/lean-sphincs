module

public import Proof.Qrpm.Assembly.CoreRead
public import Proof.Quantum.Games.Direct

@[expose] public section

/-! # The whole game as a program over runtime 1's ports

A game adversary over the direct ports of the three functions (`spongeIn X Z`) and the classical
signing port is translated into a program over `hwReadSpec X Z M` (`readSigns`): a direct call of
`h`, `k` or `k'` is the sponge port on the same register, and a signing request for `m` is a
read-port program followed by the relabelling of the request.

* `intertwines_readSigns`: against `spongeFnReadRuntime t W₀ m₀`, if every request program
  returns the honest reply with certainty and keeps the block (`Stopped.ReadsFrom`), the
  translation runs exactly as the original against the oracles of `overwrite W₀ t` and that
  signer, through the embedding `blockAt W₀ m₀` of the trivial register as the block
  `((), W₀, m₀)`. Arbitrary adversary, entangled workspace, aborting branches and failed
  requests included.
* `ReadsFrom.run₂_bind`: a program with a certain result is replaced by its result.
* `evalDist₂_eq_of_intertwines`: intertwining runs, a trace-preserving `V` and matching initial
  states give equal outcome laws, for different programs over different signatures. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom IPFunctor Matrix Stopped
open scoped Kronecker

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- A signing request for `m`, as a read-port program beside the workspace followed by the
relabelling `ℓ` of the request register. -/
noncomputable def signCallQ (sgn : Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp) (m : Req)
    (E : QReg) {A : QReg} (ℓ : A ≃ (spec (spongeIn X Z)).In (.sign m) × E) :
    QComp (hwReadSpec X Z M) A (QReg.of ((spec (spongeIn X Z)).Out (.sign m) × E)) Resp :=
  (sgn m A).bind fun r ↦
    (QComp.act (A := A) (B := QReg.of ((spec (spongeIn X Z)).Out (.sign m) × E))
      (SubInstrument.relabel ℓ)).bind fun _ ↦ QuantumComp₂.pure r

/-- **The translated adversary.** -/
noncomputable def readSigns (sgn : Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    {α : Type} {B : QReg} : {A : QReg} →
      IFreeM (SignTree (spec (spongeIn X Z))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (hwReadSpec X Z M)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inl i) E e) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (signCallQ sgn m E e) fun r ↦ readSigns sgn (k (ULift.up r))

/-! ## The sponge ports on the block -/

/-- The table oracle on the block `((), W, m)` is the oracle unitary of the function there. -/
theorem tableOracle_mul_blockCol {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : Unit × Hw X Z × M → A → Y) (W : Hw X Z) (m : M) :
    tableOracle f * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ blockCol W m) =
      ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ blockCol W m) *
        (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hr := oracleUnitary_kronecker_one_mul_one_kronecker_rowAt f ((), W, m)
  have hc := congrArg conjTranspose hr
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at hc
  have hT : tableOracle f * (tableOracle f)ᴴ = 1 :=
    mul_eq_one_comm.mp (conjTranspose_tableOracle_mul_self f)
  have hU : ((oracleUnitary (f ((), W, m)))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 1 := by
    rw [← mul_kronecker_mul, conjTranspose_oracleUnitary_mul_self, Matrix.one_mul,
      one_kronecker_one]
  unfold blockCol
  calc tableOracle f * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ
        (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ)
      = tableOracle f * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ
        (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ) *
          (((oracleUnitary (f ((), W, m)))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
            (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
        rw [hU, Matrix.mul_one]
    _ = tableOracle f * (((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ
        (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ) *
          ((oracleUnitary (f ((), W, m)))ᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
            (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = tableOracle f * ((tableOracle f)ᴴ * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ
          (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ)) *
            (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
        rw [hc]
    _ = (tableOracle f * (tableOracle f)ᴴ) * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ
          (rowAt (((), W, m) : Unit × Hw X Z × M))ᴴ) *
            (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT, Matrix.one_mul]

variable [AddCommGroup X] [AddCommGroup Z]
variable (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M)

/-- The oracles of fixed functions, as a direct oracle. -/
noncomputable abbrev fnOracle' (u : (Z → X) × (X → Z) × (X → Z)) :
    QuantumRuntime (directSpec (spongeIn X Z)) :=
  spongeFnRuntime u.1 u.2.1 u.2.2

theorem branch_frame_oracleQuery' {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (f : A → Y) (r : Unit) :
    ((oracleQuery f).frame Unit).branch r =
      MatrixMap.conj (oracleUnitary f ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  rw [DSubInstrument.branch_frame_apply, branch_oracleQuery_apply, MatrixMap.amplify_conj]

/-- **A direct call on the block** is a call of the oracle of `overwrite W₀ t`. -/
theorem intertwines_step (i : SpongePort) (r : Unit) :
    ((spongeFnReadRuntime X Z t W₀ m₀).step (.inl i)).branch r ∘ₗ
        (blockAt W₀ m₀).amplifyLeft (spongeIn X Z i) =
      (blockAt W₀ m₀).amplifyLeft (spongeIn X Z i) ∘ₗ
        ((fnOracle' (overwrite W₀ t)).step i).branch r := by
  cases i
  · change MatrixMap.conj (tableOracle fun u : Unit × Hw X Z × M ↦
        (overwrite u.2.1 t).1) ∘ₗ (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ =
      (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ ∘ₗ
        ((oracleQuery (overwrite W₀ t).1).frame Unit).branch r
    rw [branch_frame_oracleQuery', MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, tableOracle_mul_blockCol]
  · change MatrixMap.conj (tableOracle fun u : Unit × Hw X Z × M ↦
        (overwrite u.2.1 t).2.1) ∘ₗ (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ =
      (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ ∘ₗ
        ((oracleQuery (overwrite W₀ t).2.1).frame Unit).branch r
    rw [branch_frame_oracleQuery', MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, tableOracle_mul_blockCol]
  · change MatrixMap.conj (tableOracle fun u : Unit × Hw X Z × M ↦
        (overwrite u.2.1 t).2.2) ∘ₗ (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ =
      (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft _ ∘ₗ
        ((oracleQuery (overwrite W₀ t).2.2).frame Unit).branch r
    rw [branch_frame_oracleQuery', MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, tableOracle_mul_blockCol]

/-- A read-port program with a certain result on the block intertwines with returning it. -/
theorem ReadsFrom.intertwines {B : QReg} {α : Type} {x : QComp (hwReadSpec X Z M) B B α} {a₀ : α}
    (hx : ReadsFrom t W₀ m₀ W₀ m₀ m₀ x a₀) :
    DSubInstrument.Intertwines ((blockAt W₀ m₀).amplifyLeft B)
      (fun _ ↦ (blockAt W₀ m₀).amplifyLeft B)
      (SubInstrument.pure a₀ : SubInstrument (B × Unit) (B × Unit) α)
      ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x) := fun a ↦ by
  classical
  rw [branch_pure_eq_ite]
  by_cases ha : a = a₀
  · subst ha
    rw [ite_eq_left rfl, LinearMap.comp_id]
    exact hx.1
  · rw [ite_eq_right ha, LinearMap.comp_zero]
    exact hx.2 a ha

/-- **The translated adversary runs as the original against fixed functions.** -/
theorem intertwines_readSigns (sign : Req → Resp)
    (sgn : Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    (hsgn : ∀ m B, ReadsFrom t W₀ m₀ W₀ m₀ m₀ (sgn m B) (sign m)) {α : Type} {A B : QReg}
    (x : QComp (spec (spongeIn X Z)) A B α) :
    DSubInstrument.Intertwines ((blockAt W₀ m₀).amplifyLeft A)
      (fun _ ↦ (blockAt W₀ m₀).amplifyLeft B)
      ((runtimeOf (fnOracle' (overwrite W₀ t)) sign).run₂ .instruments x)
      ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (readSigns sgn x)) := by
  set O := fnOracle' (overwrite W₀ t)
  set Rr := spongeFnReadRuntime X Z t W₀ m₀
  set V := blockAt (M := M) W₀ m₀
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments (QuantumComp₂.pure a))
    rw [QuantumRuntime.run₂_pure, QuantumRuntime.run₂_pure]
    exact DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft A) a
  | primBind A B o k ih =>
    change DSubInstrument.Intertwines _ _ _
      (Rr.run₂ .instruments (QuantumComp₂.primBind o fun b ↦ readSigns sgn (k b)))
    erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    exact (DSubInstrument.Intertwines.frame_amplifyLeft _ V).bind ih
  | queryBind A B i E ℓ k ih =>
    cases i with
    | direct i =>
      change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments
        (QuantumComp₂.queryBind (.inl i) E ℓ fun b ↦ readSigns sgn (k b)))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      have hq : DSubInstrument.Intertwines (V.amplifyLeft A)
          (fun _ ↦ V.amplifyLeft (QReg.of ((spec (spongeIn X Z)).Out (.direct i) × E)))
          ((runtimeOf O sign).queryStep (.direct i) E ℓ) (Rr.queryStep (.inl i) E ℓ) := by
        unfold QuantumRuntime.queryStep
        exact (QuantumRuntime.intertwines_relabel_queryEquivIn V ℓ).bind fun _ ↦
          ((show DSubInstrument.Intertwines (V.amplifyLeft (spongeIn X Z i))
              (fun _ ↦ V.amplifyLeft (spongeIn X Z i))
              ((runtimeOf O sign).step (.direct i)) (Rr.step (.inl i)) from
            fun r ↦ intertwines_step t W₀ m₀ i r).frame E).bind fun r ↦
          (QuantumRuntime.intertwines_relabel_queryEquivOut V _ E).bind fun _ ↦
            DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r
      exact hq.bind ih
    | sign m =>
      change DSubInstrument.Intertwines _ _ _ (Rr.run₂ .instruments
        (QuantumComp₂.bind (signCallQ sgn m E ℓ) fun r ↦ readSigns sgn (k r)))
      erw [QuantumRuntime.run₂_queryBind, sign_step, QuantumRuntime.run₂_bind]
      refine DSubInstrument.Intertwines.bind ?_ ih
      have he : (reply ℓ (sign m)).frame O.D =
          (SubInstrument.pure (sign m) : SubInstrument (A × Unit) (A × Unit) Resp).bind fun r ↦
            ((SubInstrument.relabel ℓ).frame Unit).bind fun _ ↦ SubInstrument.pure r := by
        rw [SubInstrument.pure_bind, reply, SubInstrument.frame_bind, SubInstrument.frame_pure]
        rfl
      rw [he, signCallQ, QuantumRuntime.run₂_bind]
      simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_pure]
      exact (ReadsFrom.intertwines t W₀ m₀ (hsgn m A)).bind fun r ↦
        (DSubInstrument.Intertwines.frame_amplifyLeft (SubInstrument.relabel ℓ) V).bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r

end leanSphincs.QuantumGame.Qrpm.Core
