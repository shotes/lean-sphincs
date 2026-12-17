module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.Games.Direct

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum IPFunctor

variable {I : Type} {R : I → QReg} {A B : QReg} {α : Type} {n : ℕ}

/-- The tagged replies are fixed only inside a comparison with common honest algorithms. -/
noncomputable def inlineSigns (sign : Fin n → Req → Resp) {X : QReg → Type} :
    {A : QReg} → IFreeM (SignTree (taggedSpec n R)) X A → IFreeM (SignTree (directSpec R)) X A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun b ↦ inlineSigns sign (k b)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query i E e) fun b ↦ inlineSigns sign (k b)
  | _, .liftBind (.query (.sign u m) E e) k =>
    .liftBind (.prim ⟨Resp, fun _ ↦ QReg.of (U × E), reply e (sign u m)⟩) fun b ↦
      inlineSigns sign (k b)

theorem run_inlineSigns (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp)
    (x : QComp (taggedSpec n R) A B α) :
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
    | sign u m =>
      change O.run₂ .instruments (QuantumComp₂.primBind
        ⟨Resp, fun _ ↦ QReg.of (U × E), reply e (sign u m)⟩ fun b ↦ inlineSigns sign (k b)) = _
      have step : (runtimeOf O sign).queryStep (.sign u m) E e = (reply e (sign u m)).frame O.D :=
        QuantumGame.sign_step O (sign u) m E e
      erw [QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_queryBind, step, funext ih]
      rfl

private theorem charged {X : QReg → Type} {x : IFreeM (SignTree (taggedSpec n R)) X A} {q : ℕ}
    (sign : Fin n → Req → Resp) (hx : IFreeM.IsChargeBound x (charge direct) q) :
    IFreeM.IsChargeBound (inlineSigns sign x) (fun _ c ↦ c.queryCharge) q := by
  induction x using IFreeM.inductionOn generalizing q with
  | pure => trivial
  | liftBind A c k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    cases c with
    | prim o => exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b)⟩
    | query i E e =>
      cases i <;> exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b (hx.2 b)⟩

theorem charge_logSigns {cost : TaggedPort n I → ℕ} {X Y : QReg → Type}
    {x : IFreeM (SignTree (taggedSpec n R)) X A} {q : ℕ}
    (leaf : ∀ u, X u → Log n → Y u) (l : Log n) (hx : IFreeM.IsChargeBound x (charge cost) q) :
    IFreeM.IsChargeBound (logSigns leaf x l) (charge cost) q := by
  induction x using IFreeM.inductionOn generalizing q l with
  | pure => trivial
  | liftBind A c k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hx
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hx.1, fun b ↦ ih b _ (hx.2 b)⟩

noncomputable def directProgram (h : Honest n) (a : TaggedAdversary n R) : QComp (directSpec R) U U (Output n) :=
  inlineSigns (fun u ↦ (h u).sign) (logged (a (fun u ↦ (h u).pk)))

theorem directProgram_bound (h : Honest n) {a : TaggedAdversary n R} {q : ℕ}
    (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q) :
    QuantumComp.IsTotalQueryBound (directProgram h a) q :=
  charged _ (charge_logSigns _ [] (ha _))

theorem lawOf_eq (O : QuantumRuntime (directSpec R)) (h : Honest n) (a : TaggedAdversary n R) :
    lawOf O h a = (letI : MeasurableSpace (Output n) := ⊤
      O.evalDist₂ .instruments (directProgram h a) (SubState.basis ())) := by
  unfold lawOf directProgram QuantumRuntime.evalDist₂
  erw [run_inlineSigns]
  rfl

end leanSphincs.QuantumGame.Multi
