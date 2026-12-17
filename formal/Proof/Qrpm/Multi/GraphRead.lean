module

public import Proof.Qrpm.Multi.Static
public import Proof.Quantum.Multi.Lift

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge Stopped
  QuantumGame.Qrpm.Core
open scoped ENNReal

variable {n : ℕ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] (t : (Z → X) × (X → Z) × (X → Z)) (W : Hw X Z)

/-- The same fixed function block is preserved by all tagged requests. -/
theorem intertwines_tagged (sign : Fin n → Req → Resp) (sgn : Fin n → Answer (hwReadSpec X Z Unit))
    (hs : ∀ i m B, ReadsFrom t W () W () () (sgn i m B) (sign i m))
    {A B : QReg} {α : Type} (x : QComp (taggedSpec n (wires id X Z)) A B α) :
    DSubInstrument.Intertwines ((blockAt W ()).amplifyLeft A)
      (fun _ ↦ (blockAt W ()).amplifyLeft B)
      ((runtimeOf (fnOracle' (overwrite W t)) sign).run₂ .instruments x)
      ((spongeFnReadRuntime X Z t W ()).run₂ .instruments (taggedErased id sgn x)) := by
  set O := fnOracle' (overwrite W t)
  set R := spongeFnReadRuntime X Z t W ()
  set V := blockAt W ()
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change DSubInstrument.Intertwines _ _ _ (R.run₂ .instruments (QuantumComp₂.pure a))
    rw [QuantumRuntime.run₂_pure, QuantumRuntime.run₂_pure]
    exact DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft A) a
  | primBind A B o k ih =>
    change DSubInstrument.Intertwines _ _ _
      (R.run₂ .instruments (QuantumComp₂.primBind o fun r ↦ taggedErased id sgn (k r)))
    erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    exact (DSubInstrument.Intertwines.frame_amplifyLeft _ V).bind ih
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      change DSubInstrument.Intertwines _ _ _ (R.run₂ .instruments
        (QuantumComp₂.queryBind (.inl i) E e fun r ↦ taggedErased id sgn (k r)))
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind]
      refine DSubInstrument.Intertwines.bind ?_ ih
      unfold QuantumRuntime.queryStep
      exact (QuantumRuntime.intertwines_relabel_queryEquivIn V e).bind fun _ ↦
        ((show DSubInstrument.Intertwines (V.amplifyLeft (spongeIn X Z i))
            (fun _ ↦ V.amplifyLeft (spongeIn X Z i))
            ((runtimeOf O sign).step (.direct i)) (R.step (.inl i)) from
          fun r ↦ intertwines_step t W () i r).frame E).bind fun r ↦
        (QuantumRuntime.intertwines_relabel_queryEquivOut V _ E).bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r
    | sign i m =>
      change DSubInstrument.Intertwines _ _ _ (R.run₂ .instruments
        (QuantumComp₂.bind (framed (sgn i) m E e) fun r ↦ taggedErased id sgn (k r)))
      have step : (runtimeOf O sign).queryStep (.sign i m) E e =
          (reply e (sign i m)).frame O.D := QuantumGame.sign_step O (sign i) m E e
      erw [QuantumRuntime.run₂_queryBind, step, QuantumRuntime.run₂_bind]
      refine DSubInstrument.Intertwines.bind ?_ ih
      have he : (reply e (sign i m)).frame O.D =
          (SubInstrument.pure (sign i m) : SubInstrument (A × Unit) (A × Unit) Resp).bind fun r ↦
            ((SubInstrument.relabel e).frame Unit).bind fun _ ↦ SubInstrument.pure r := by
        rw [SubInstrument.pure_bind, reply, SubInstrument.frame_bind, SubInstrument.frame_pure]
        rfl
      rw [he, framed, QuantumRuntime.run₂_bind]
      simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_pure]
      exact (ReadsFrom.intertwines t W () (hs i m A)).bind fun r ↦
        (DSubInstrument.Intertwines.frame_amplifyLeft (SubInstrument.relabel e) V).bind fun _ ↦
          DSubInstrument.Intertwines.ret (fun _ ↦ V.amplifyLeft _) r

/-- Perform exactly one verification, at the forged key. The log is not projected onto
successful calls and the freshness test retains all signature bytes. -/
theorem winOf_tagged (h : Honest n) (b : TaggedAdversary n (wires id X Z))
    (pk : Fin n → PK) (sgn : Fin n → Answer (hwReadSpec X Z Unit))
    (v : Forgery n → QComp (hwReadSpec X Z Unit) U U Bool)
    (hp : ∀ i, pk i = (h i).pk)
    (hs : ∀ i m B, ReadsFrom t W () W () () (sgn i m B) ((h i).sign m))
    (hv : ∀ g, ReadsFrom t W () W () () (v g) ((h g.1).verify g.2)) :
    letI : MeasurableSpace (Output n × Bool) := ⊤
    winOf (fnOracle' (overwrite W t)) h b =
      (spongeFnReadRuntime X Z t W ()).evalDist₂ .instruments
        (QuantumComp₂.bind (taggedErased id sgn (logged (b pk))) fun o ↦
          (v o.1).map fun r ↦ (o, r)) (SubState.basis ())
          {x | x.2 = true ∧ (x.1.1.1, x.1.1.2.1, some x.1.1.2.2) ∉ x.1.2} := by
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  let g : Output n → Output n × Bool := fun o ↦ (o, (h o.1.1).verify o.1.2)
  let O := fnOracle' (overwrite W t)
  let S : Set (Output n × Bool) := {x | x.2 = true ∧
    (x.1.1.1, x.1.1.2.1, some x.1.1.2.2) ∉ x.1.2}
  have hw : winOf O h b = (runtimeOf O (fun i ↦ (h i).sign)).evalDist₂ .instruments
      ((logged (b pk)).map g) (SubState.basis ()) S := by
    rw [evalDist₂_map_apply, show pk = fun i ↦ (h i).pk from funext hp]
    rfl
  rw [hw]
  refine congrArg (fun μ ↦ μ S) (evalDist₂_eq_of_intertwines
    (R₁ := runtimeOf O (fun i ↦ (h i).sign)) (R₂ := spongeFnReadRuntime X Z t W ())
    (blockAt W ()) (isTP_blockAt W ()) (blockAt_init W ()) _ _ ?_ _).symm
  rw [QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  erw [QuantumRuntime.run₂_bind]
  exact (intertwines_tagged t W _ sgn hs (logged (b pk))).bind fun o ↦
    ReadsFrom.intertwines t W () ((hv o.1).map fun r ↦ (o, r))

end leanSphincs.QuantumGame.Multi.Qrpm
