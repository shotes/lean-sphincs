module

public import Proof.Qrom.Multi.Entry
public import Proof.Quantum.Multi.Lift

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec QuantumGame.Qrom
  QuantumGame.Qrom.Assembly Coordinates _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

section
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type}
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}

/-- Resolving classical returns at a fixed world keeps all physical operations in order. -/
theorem realize_seqUsers (v : ∀ s, D s) {n : ℕ}
    (f : Fin n → QComp (tmplSpec X Z S D M good) B B α)
    (g : Fin n → QComp (recHwSpec X Z S M) B B Unit) (a : Fin n → α)
    (h : ∀ u, realizeT v (f u) = (g u).bind fun _ ↦ QuantumComp₂.pure (a u)) :
    realizeT v (seqUsers n f) = (seqUnit n g).bind fun _ ↦ QuantumComp₂.pure a := by
  induction n with
  | zero =>
    have he : a = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [he, seqUsers, seqUnit]
    rfl
  | succ n ih =>
    rw [seqUsers, seqUnit]
    erw [realizeT_bind₂, h, QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
    erw [QuantumComp₂.pure_bind, realizeT_bind₂,
      ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ a i.succ) (fun i ↦ h i.succ),
      QuantumComp₂.bind_assoc]
    refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
    have he : Fin.cons (a 0) (fun i ↦ a i.succ) = a := by
      funext i
      cases i using Fin.cases <;> simp
    erw [QuantumComp₂.pure_bind, he]
    rfl

end

end leanSphincs.QuantumGame.Multi.Shared
