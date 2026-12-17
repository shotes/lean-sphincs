module

public import Proof.Quantum.Compat.Game
public import QuantumFoundations.SubInstrument.Relabel
public import VCVio.Quantum.Comp.TotalQueryBound

@[expose] public section

/-! Specializing a fixed game to a direct-only program. The transformed program can depend
on the honest replies; it is a proof device, not an adversary with advice. No signing port
is counted as a direct query, even on a branch of zero weight. -/

namespace leanSphincs.QuantumGame

open _root_.Quantum IPFunctor
open scoped ENNReal

variable {I : Type} {R : I → QReg} {A B : QReg} {α : Type}

noncomputable def reply {E : QReg} (e : A ≃ U × E) (y : Resp) :
    SubInstrument A (U × E) Resp :=
  (SubInstrument.relabel e).bind fun _ ↦ SubInstrument.pure y

theorem sign_step (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) (m : Req)
    (E : QReg) (e : A ≃ U × E) :
    (runtimeOf O sign).queryStep (.sign m) E e = (reply e (sign m)).frame O.D := by
  change (SubInstrument.relabel (QuantumRuntime.queryEquivIn e O.D)).bind (fun _ ↦
    (((SubInstrument.pure (sign m) : SubInstrument Unit Unit Resp).frame O.D).frame E).bind
      fun r ↦ (SubInstrument.relabel (QuantumRuntime.queryEquivOut U O.D E)).bind fun _ ↦
        SubInstrument.pure r) = _
  rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind,
    ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, reply,
    SubInstrument.frame_bind, SubInstrument.frame_relabel, SubInstrument.frame_pure]
  rfl

abbrev SignTree (S : QuantumOracleSpec.{0,0}) :=
  QuantumComp.toIPFunctor LocalSig.instruments.{0} S

noncomputable def inlineSigns (sign : Req → Resp) {X : QReg → Type} :
    {A : QReg} → IFreeM (SignTree (spec R)) X A → IFreeM (SignTree (directSpec R)) X A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ inlineSigns sign (k b)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query i E e) fun b ↦ inlineSigns sign (k b)
  | _, .liftBind (.query (.sign m) E e) k =>
    .liftBind (.prim ⟨Resp, fun _ ↦ QReg.of (U × E), reply e (sign m)⟩) fun b ↦
      inlineSigns sign (k b)

theorem run_inlineSigns (O : QuantumRuntime (directSpec R)) (sign : Req → Resp)
    (x : QComp (spec R) A B α) :
    O.run₂ .instruments (inlineSigns sign x) = (runtimeOf O sign).run₂ .instruments x := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change O.run₂ .instruments (QuantumComp₂.pure a) = _
    rw [QuantumRuntime.run₂_pure, QuantumRuntime.run₂_pure]
    rfl
  | primBind A B o k ih =>
    change O.run₂ .instruments (QuantumComp₂.primBind o fun b ↦ inlineSigns sign (k b)) = _
    erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind, funext ih]
    rfl
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      change O.run₂ .instruments (QuantumComp₂.queryBind i E e fun b ↦ inlineSigns sign (k b)) = _
      erw [QuantumRuntime.run₂_queryBind, QuantumRuntime.run₂_queryBind, funext ih]
      rfl
    | sign m =>
      change O.run₂ .instruments (QuantumComp₂.primBind
        ⟨Resp, fun _ ↦ QReg.of (U × E), reply e (sign m)⟩ fun b ↦ inlineSigns sign (k b)) = _
      erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_queryBind, sign_step, funext ih]
      rfl

private theorem charged {X : QReg → Type} {x : IFreeM (SignTree (spec R)) X A} {q : ℕ}
    (sign : Req → Resp) (hx : IFreeM.IsChargeBound x (charge direct) q) :
    IFreeM.IsChargeBound (inlineSigns sign x) (fun _ c ↦ c.queryCharge) q := by
  induction x using IFreeM.inductionOn generalizing q with
  | pure => trivial
  | liftBind A c k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    cases c with
    | prim o => exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b)⟩
    | query i E e =>
      cases i <;> exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b)⟩

theorem charge_logSigns {cost : Port I → ℕ} {X Y : QReg → Type}
    {x : IFreeM (SignTree (spec R)) X A} {q : ℕ}
    (leaf : ∀ u, X u → Log → Y u) (l : Log) (hx : IFreeM.IsChargeBound x (charge cost) q) :
    IFreeM.IsChargeBound (logSigns leaf x l) (charge cost) q := by
  induction x using IFreeM.inductionOn generalizing q l with
  | pure => trivial
  | liftBind A c k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b _ (hx.2 b)⟩

noncomputable def directProgram (h : Honest) (a : Adversary R) : QComp (directSpec R) U U Output :=
  inlineSigns h.sign (logged (a h.pk))

theorem directProgram_bound (h : Honest) {a : Adversary R} {q s : ℕ} (ha : Bounded a q s) :
    QuantumComp.IsTotalQueryBound (directProgram h a) q :=
  charged _ (charge_logSigns _ [] (ha h.pk).1)

theorem lawOf_eq (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) :
    lawOf O h a = (letI : MeasurableSpace Output := ⊤
      O.evalDist₂ .instruments (directProgram h a) (SubState.basis ())) := by
  unfold lawOf directProgram QuantumRuntime.evalDist₂
  erw [run_inlineSigns]
  rfl

end leanSphincs.QuantumGame
