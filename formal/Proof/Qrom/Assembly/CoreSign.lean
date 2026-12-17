module

public import Proof.Qrom.Simulate
public import Proof.Quantum.Games.Direct
public import Proof.Quantum.Stopped.PortRead

@[expose] public section

/-! # Signing requests as read-port programs against fixed functions

The adversary of the private interface (`Qrom.privateWin`, direct port `H` on
`Address × DigestResponse` and classical signing requests) is translated into a program over
runtime 1's ports (`hwReadSpec DigestResponse Address M`): a direct call becomes a call of the
sponge port `h` on the same register, and a signing request for `m` becomes a read-port program
`sgn m` followed by the relabelling of the request (`readSigns`).

Against `spongeFnReadRuntime t W₀ m₀` (the functions `overwrite W₀ t`, classical data `(W₀, m₀)`),
if every `sgn m` returns `sign m` with certainty and keeps the block (`Stopped.ReadsFrom`), then the
translated program runs exactly as the original against `runtimeOf (unitaryOracle (hAct H)) sign`,
`H = (overwrite W₀ t).1`, through the embedding `blockAt W₀ m₀` of the trivial register as the
block `((), W₀, m₀)` (`intertwines_readSigns`). No assumption on the adversary; aborting branches
and failed requests included. -/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge IPFunctor Matrix Stopped
open scoped Kronecker

/-- The signature of runtime 1 for the random oracle `H : Address → DigestResponse`. -/
abbrev Rd (M : Type) [Fintype M] [DecidableEq M] := hwReadSpec DigestResponse Address M

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Decidable equality of the hardwired cells, named so that instance search stays small. -/
instance hwDecEq : DecidableEq (Hw DigestResponse Address) := DbReg.instDecidableEq

/-- Decidable equality of the classical register of runtime 1. -/
instance hwRegDecEq : DecidableEq (Unit × Hw DigestResponse Address × M) :=
  @instDecidableEqProd _ _ _ (@instDecidableEqProd _ _ hwDecEq _)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Keep the domain abstract during kernel checking of the hardwired register. -/
abbrev DigestPort (D : Type) [Fintype D] [DecidableEq D] : Unit → QReg :=
  fun _ ↦ QReg.of (D × DigestResponse)

def digestAct (H : D → DigestResponse) : Action (DigestPort D) := fun _ ↦ oracleEquiv H

/-- A signing request for `m`, as a read-port program `sgn m` beside the workspace followed by
the relabelling `ℓ` of the request register. -/
noncomputable def signCallQ
    (sgn : Req → ∀ B : QReg, QComp (hwReadSpec DigestResponse D M) B B Resp) (m : Req) (E : QReg)
    {A : QReg} (ℓ : A ≃ (spec (DigestPort D)).In (.sign m) × E) :
    QComp (hwReadSpec DigestResponse D M) A (QReg.of ((spec (DigestPort D)).Out (.sign m) × E)) Resp :=
  (sgn m A).bind fun r ↦
    (QComp.act (A := A) (B := QReg.of ((spec (DigestPort D)).Out (.sign m) × E))
      (SubInstrument.relabel ℓ)).bind fun _ ↦ QuantumComp₂.pure r

/-- **The translated adversary.** Direct calls go to the sponge port `h`, signing requests to the
read-port programs `sgn`. -/
noncomputable def readSigns (sgn : Req → ∀ B : QReg, QComp (hwReadSpec DigestResponse D M) B B Resp)
    {α : Type} {B : QReg} : {A : QReg} → IFreeM (SignTree (spec (DigestPort D))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (hwReadSpec DigestResponse D M)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.direct _) E e) k =>
    .liftBind (.query (.inl .h) E e) fun b ↦ readSigns sgn (k b)
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (signCallQ sgn m E e) fun r ↦ readSigns sgn (k (ULift.up r))

/-! ## The sponge port `h` on the block -/

/-- The identity beside a basis matrix is the basis matrix of the product map. -/
theorem one_kronecker_basisMatrix {l m n : Type*} [DecidableEq l] [DecidableEq n] (g : m → n) :
    (1 : Matrix l l ℂ) ⊗ₖ basisMatrix g = basisMatrix (Prod.map id g) := by
  ext ⟨a, c⟩ ⟨b, d⟩
  by_cases h1 : a = b <;> by_cases h2 : c = g d <;> simp [h1, h2]

omit [Fintype M] in
/-- The column of the block `((), W, m)` is the basis matrix of the constant map. -/
theorem blockCol_eq (W : Hw DigestResponse D) (m : M) :
    blockCol W m = basisMatrix fun _ : Unit ↦ (((), W, m) : Unit × Hw DigestResponse D × M) := by
  ext s ⟨⟩
  by_cases h : s = ((), W, m) <;> simp [blockCol, rowAt, h, conjTranspose_apply]

/-- The table oracle on the block `((), W, m)` is the oracle unitary of the function there. -/
theorem tableOracle_mul_blockCol (f : Unit × Hw DigestResponse D × M → D → DigestResponse)
    (W : Hw DigestResponse D) (m : M) :
    tableOracle f * ((1 : Matrix (D × DigestResponse) (D × DigestResponse) ℂ) ⊗ₖ
        blockCol W m) =
      ((1 : Matrix (D × DigestResponse) (D × DigestResponse) ℂ) ⊗ₖ blockCol W m) *
        (oracleUnitary (f ((), W, m)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  let _ : DecidableEq (Hw DigestResponse D) := DbReg.instDecidableEq
  rw [blockCol_eq, one_kronecker_basisMatrix, tableOracle, oracleUnitary, basisMatrix_kronecker_one,
    ← basisMatrix_comp, ← basisMatrix_comp]
  rfl

variable [AddCommGroup D] (t : (D → DigestResponse) × (DigestResponse → D) × (DigestResponse → D))
  (W₀ : Hw DigestResponse D) (m₀ : M)

/-- **A direct call on the block** is a call of the oracle of `(overwrite W₀ t).1`. -/
theorem intertwines_step_h (r : Unit) :
    ((spongeFnReadRuntime DigestResponse D t W₀ m₀).step (.inl .h)).branch r ∘ₗ
        (blockAt W₀ m₀).amplifyLeft (D × DigestResponse) =
      (blockAt W₀ m₀).amplifyLeft (D × DigestResponse) ∘ₗ
        ((unitaryOracle (digestAct (overwrite W₀ t).1)).step ()).branch r := by
  cases r
  have step (act : Action (DigestPort D)) :
      ((unitaryOracle act).step ()).branch () =
        MatrixMap.conj (basisMatrix (act ()) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change ((SubInstrument.relabel (act ())).frame Unit).branch () = _
    rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj]
  rw [step]
  change MatrixMap.conj (tableOracle fun u : Unit × Hw DigestResponse D × M ↦
      (overwrite u.2.1 t).1) ∘ₗ
        (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft (D × DigestResponse) =
      (MatrixMap.conj (blockCol W₀ m₀)).amplifyLeft (D × DigestResponse) ∘ₗ
        MatrixMap.conj (oracleUnitary (overwrite W₀ t).1 ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rw [MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, ← MatrixMap.conj_mul,
    tableOracle_mul_blockCol]

/-- A read-port program with a certain result on the block intertwines with returning it. -/
theorem ReadsFrom.intertwines {B : QReg} {α : Type} {x : QComp (hwReadSpec DigestResponse D M) B B α} {a₀ : α}
    (hx : ReadsFrom t W₀ m₀ W₀ m₀ m₀ x a₀) :
    DSubInstrument.Intertwines ((blockAt W₀ m₀).amplifyLeft B)
      (fun _ ↦ (blockAt W₀ m₀).amplifyLeft B)
      (SubInstrument.pure a₀ : SubInstrument (B × Unit) (B × Unit) α)
      ((spongeFnReadRuntime DigestResponse D t W₀ m₀).run₂ .instruments x) := fun a ↦ by
  classical
  rw [branch_pure_eq_ite]
  by_cases ha : a = a₀
  · subst ha
    rw [ite_eq_left rfl, LinearMap.comp_id]
    exact hx.1
  · rw [ite_eq_right ha, LinearMap.comp_zero]
    exact hx.2 a ha

/-- **The translated adversary runs as the original against fixed functions.** If every `sgn m`
returns `sign m` with certainty on the block `((), W₀, m₀)` and keeps it, the translated program
against `spongeFnReadRuntime t W₀ m₀` intertwines, through `blockAt W₀ m₀`, with the original
against `runtimeOf (unitaryOracle (digestAct (overwrite W₀ t).1)) sign`. -/
theorem intertwines_readSigns (sign : Req → Resp)
    (sgn : Req → ∀ B : QReg, QComp (hwReadSpec DigestResponse D M) B B Resp)
    (hsgn : ∀ m B, ReadsFrom t W₀ m₀ W₀ m₀ m₀ (sgn m B) (sign m)) {α : Type} {A B : QReg}
    (x : QComp (spec (DigestPort D)) A B α) :
    DSubInstrument.Intertwines ((blockAt W₀ m₀).amplifyLeft A)
      (fun _ ↦ (blockAt W₀ m₀).amplifyLeft B)
      ((runtimeOf (unitaryOracle (digestAct (overwrite W₀ t).1)) sign).run₂ .instruments x)
      ((spongeFnReadRuntime DigestResponse D t W₀ m₀).run₂ .instruments
        (readSigns sgn x)) := by
  set O := unitaryOracle (digestAct (overwrite W₀ t).1)
  set Rr := spongeFnReadRuntime DigestResponse D t W₀ m₀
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
        (QuantumComp₂.queryBind (.inl .h) E ℓ fun b ↦ readSigns sgn (k b)))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      have hq : DSubInstrument.Intertwines (V.amplifyLeft A)
          (fun _ ↦ V.amplifyLeft (QReg.of ((spec (DigestPort D)).Out (.direct i) × E)))
          ((runtimeOf O sign).queryStep (.direct i) E ℓ) (Rr.queryStep (.inl .h) E ℓ) := by
        unfold QuantumRuntime.queryStep
        exact (QuantumRuntime.intertwines_relabel_queryEquivIn V ℓ).bind fun _ ↦
          ((show DSubInstrument.Intertwines (V.amplifyLeft (D × DigestResponse))
              (fun _ ↦ V.amplifyLeft (D × DigestResponse))
              ((runtimeOf O sign).step (.direct i)) (Rr.step (.inl .h)) from
            fun r ↦ intertwines_step_h t W₀ m₀ r).frame E).bind fun r ↦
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

end leanSphincs.QuantumGame.Qrom.Assembly
