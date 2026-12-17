module

public import Proof.Qrpm.Multi.RequestLift
public import Proof.Qrpm.Assembly.DeployTrialSign

@[expose] public section

/-!
# The lifted read port of a user is the read port at the lifted mark

A read program of user `u` (on the inner memory `M`) runs in the joint machine with its memory
updates applied to `u`'s slot of the vector of inner memories (`liftC`, `liftMark` of
`RequestLift`).

* `markLens`: a read program of `u` with its reads `liftC u` (its updates on `u`'s slot,
  `RequestLift.liftUpd`) and results read back at `u`.
* `liftₙ_readLift`: **the lane lift of a read template is the read template of the marked
  program**, for every read program.
* `markLens_chain`, `liftₙ_ask`: the user's call `Staged.ask π mk` in the joint machine is the
  call `Staged.ask π (liftMark u mk)` of the joint memory, syntactically. Hence every generic
  statement on calls (`DeployTrial.ask_branch_eq`, `keeps3_ask`, `runStage_branch_eq`,
  `pubCont_branch_eq`) applies to the lifted calls.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open leanSphincs.QuantumGame.Qrpm QuantumBridge Core _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly StaticWave.GraphSigner
  GraphRuntime.Staged Stopped
open scoped Classical

universe u₀ v₀

variable {n : ℕ} {M : Type}

section lens

variable {L : LocalSig.{u₀, v₀}}

/-- **The read programs of user `u` in the joint inner memories.** -/
def markLens (u : Fin n) :
    IPFunctor.Lens (QuantumComp.toIPFunctor L (hwReadSpec X Z M))
      (QuantumComp.toIPFunctor L (hwReadSpec X Z (Fin n → M))) where
  toFunA _
    | .prim o => .prim o
    | .query (.inl i) E ℓ => .query (.inl i) E ℓ
    | .query (.inr c) E ℓ => .query (.inr (liftC u c)) E (by cases c <;> exact ℓ)
  toFunB _ c := by
    rcases c with o | ⟨i | c, E, ℓ⟩
    · exact id
    · exact id
    · cases c <;> exact fun b ↦ ULift.up (b.down.1, b.down.2 u)
  src_eq _ c _ := by
    rcases c with o | ⟨i | c, E, ℓ⟩
    · rfl
    · rfl
    · cases c <;> rfl

end lens

variable [Params] [Fintype M] [DecidableEq M]

/-- **The lane lift of a read template is the read template of the marked program.** -/
theorem liftₙ_readLift (u : Fin n) {A : QReg} {Ω : QReg → Type}
    (y : QuantumComp LocalSig.instruments.{0} (hwReadSpec X Z M) Ω A) :
    (lane u).liftT (good' := fun _ ↦ True) (fun _ _ ↦ trivial)
        (readLift (S := Paths.Joint.Coord) (D := StaticWave.GraphSigner.Field Paths.Val) (fun _ ↦ True) y) =
      readLift (S := Coord n) (D := fun s : Coord n ↦ Field s) (fun _ ↦ True)
        (IPFunctor.IFreeM.mapLens (markLens u) y) := by
  induction y using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind A c next ih =>
    rcases c with o | ⟨i | c, F, ℓ⟩
    · exact congrArg (IPFunctor.IFreeM.liftBind _) (funext fun b ↦ ih _)
    · exact congrArg (IPFunctor.IFreeM.liftBind _) (funext fun b ↦ ih _)
    · have e := read_liftRead (M := M) u c
      show IPFunctor.IFreeM.liftBind _ _ = IPFunctor.IFreeM.liftBind _ _
      cases c <;>
      · congr 1
        · show QuantumComp.Cmd.query _ F _ = QuantumComp.Cmd.query _ F _
          congr 1
          exact congrArg (fun c ↦ Sum.inl (Sum.inl (Sum.inr c))) (Subtype.ext e)
        · funext b
          exact ih _

/-- **The marked reads of a call are the call at the lifted mark.** -/
theorem markLens_chain (u : Fin n) (π : Equiv.Perm (X × Z)) (u' : X × Z → M → Option X → M)
    (s : X × Z) {A : QReg} :
    IPFunctor.IFreeM.mapLens (markLens (L := LocalSig.instruments.{0}) u)
        (DeployTrial.chain π (A := A) u' s) =
      DeployTrial.chain π (A := A) (fun st ↦ liftUpd u (u' st)) s := by
  unfold DeployTrial.chain DeployTrial.kont2 DeployTrial.kont3
  conv_rhs => rw [← liftUpd_keepR (M := M) u]
  rfl

/-- **The user's call in the joint machine is the call at the lifted mark.** -/
theorem liftₙ_ask (u : Fin n) (π : Equiv.Perm (X × Z)) (mk : Mark M) (A : QReg) (x : Input) :
    liftₙ u (GraphRuntime.Staged.ask (D := StaticWave.GraphSigner.Field Paths.Val) π mk A x) =
      GraphRuntime.Staged.ask (D := fun s : Coord n ↦ Field s) π (liftMark u mk) A x := by
  rw [DeployTrial.ask_eq, DeployTrial.ask_eq]
  exact (liftₙ_readLift (M := M) u _).trans (congrArg _ (markLens_chain u π (mk x) _))

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
