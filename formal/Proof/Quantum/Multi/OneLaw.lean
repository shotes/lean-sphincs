module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.Budget.Game

@[expose] public section

/-!
# One user: the translations and their fixed-runtime laws

A one-user adversary of the multi-key game and a single-key adversary over the same direct
interface are the same strategy. Two command translations make that precise; both keep every
direct call (register, factorization and continuation), every local instrument and every signing
attempt, and change only the signing port:

* `OneUser.forget` drops the user tag of each signing request (`.sign u m ↦ .sign m`),
* `OneUser.tag u` attaches the user `u` (`.sign m ↦ .sign u m`).

Against a runtime whose direct oracle is an arbitrary stateful `QuantumRuntime` (with any private
register, preserved across signing requests) and a signer that answers every user alike,
`forget` runs as the tagged program (`OneUser.run_forget`); against any signer vector, `tag u` runs
as the scalar program answered by user `u`'s signer (`OneUser.run_tag`). Signing logs pass through
both translations, with the tag removed or attached in order (`OneUser.logSigns_forget`,
`OneUser.logSigns_tag`).

At one user, `toParallel` evaluates the public-key vector at the constant vector and forgets the
forgery user, and `ofParallel` reads the key at the unique index and returns its forgery at that
index. The fixed-runtime laws of the full outputs (forgery and chronological log) are pushed
forward along `oneOutput` and `tagOutput 0` (`lawOf_toParallel`, `lawOf_ofParallel`), and the
winning events correspond, so the winning masses are equal (`winOf_toParallel`,
`winOf_ofParallel`).

Counting passes through both translations (`OneUser.countFrom_forget`, `OneUser.countFrom_tag`),
so the counted laws are pushed forward the same way, with the counts unchanged
(`countLawOf_toParallel`, `countLawOf_ofParallel`). At one user every log entry belongs to the
unique user, and the signing count is the log length on almost every path, so the in-budget
winning mass with total cap `B` and target cap `s` is the single-key in-budget mass with cap
`min B s` (`winWithin_toParallel`, `winWithin_ofParallel`).
-/

open IPFunctor
open scoped ENNReal

universe u v w w₁

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.QuantumComp

variable {J : Type} {T : J → QReg} {n : ℕ}

namespace OneUser

/-! ## Forgetting the user tag -/

section forget

variable {L : LocalSig.{u, v}} {X : QReg → Type w}

/-- The recursion of `forget`. -/
def forgetAux : {A : QReg} → IFreeM (toIPFunctor L (taggedSpec n T)) X A →
    IFreeM (toIPFunctor L (QuantumGame.spec T)) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k => .liftBind (Cmd.prim o) fun b ↦ forgetAux (k b)
  | _, .liftBind (Cmd.query (.direct b) E ℓ) k =>
    .liftBind (Cmd.query (QuantumGame.Port.direct b) E ℓ) fun r ↦ forgetAux (k r)
  | _, .liftBind (Cmd.query (.sign _ m) E ℓ) k =>
    .liftBind (Cmd.query (QuantumGame.Port.sign m) E ℓ) fun r ↦ forgetAux (k r)

/-- A tagged program as a single-key program: each signing request loses its user tag. -/
def forget {A : QReg} (x : QuantumComp L (taggedSpec n T) X A) :
    QuantumComp L (QuantumGame.spec T) X A :=
  forgetAux x

theorem forget_primBind {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L (taggedSpec n T) X (L.next o b)) :
    forget (QuantumComp.primBind o k) = QuantumComp.primBind o fun b ↦ forget (k b) :=
  rfl

theorem forget_queryBind_direct {A : QReg} (b : J) (E : QReg) (ℓ : A ≃ T b × E)
    (k : Unit → QuantumComp L (taggedSpec n T) X (QReg.of (T b × E))) :
    forget (QuantumComp.queryBind (spec := taggedSpec n T) (.direct b) E ℓ k) =
      QuantumComp.queryBind (spec := QuantumGame.spec T) (.direct b) E ℓ fun r ↦ forget (k r) :=
  rfl

theorem forget_queryBind_sign {A : QReg} (u : Fin n) (m : Req) (E : QReg) (ℓ : A ≃ U × E)
    (k : Resp → QuantumComp L (taggedSpec n T) X (QReg.of (U × E))) :
    forget (QuantumComp.queryBind (spec := taggedSpec n T) (.sign u m) E ℓ k) =
      QuantumComp.queryBind (spec := QuantumGame.spec T) (.sign m) E ℓ fun r ↦ forget (k r) :=
  rfl

/-- **Forgetting the tag runs the same program** when every user has the same signer. The
direct oracle is an arbitrary runtime with its private register. -/
theorem run_forget (O : QuantumRuntime (directSpec T)) (sign : Req → Resp) (Iₗ : L.Interp)
    {A : QReg} (x : QuantumComp L (taggedSpec n T) X A) :
    (QuantumGame.runtimeOf O sign).run Iₗ (forget x) =
      (runtimeOf O fun _ : Fin n ↦ sign).run Iₗ x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (QuantumRuntime.run_pure (QuantumGame.runtimeOf O sign) Iₗ y).trans
      (QuantumRuntime.run_pure (runtimeOf O fun _ : Fin n ↦ sign) Iₗ y).symm
  | primBind _ o k ih =>
    rw [forget_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    cases i with
    | direct b =>
      rw [forget_queryBind_direct, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | sign u m =>
      rw [forget_queryBind_sign, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)

theorem run₂_forget (O : QuantumRuntime (directSpec T)) (sign : Req → Resp) (Iₗ : L.Interp)
    {A B : QReg} {α : Type w} (x : QuantumComp₂ L (taggedSpec n T) A B α) :
    (QuantumGame.runtimeOf O sign).run₂ Iₗ (forget x) =
      (runtimeOf O fun _ : Fin n ↦ sign).run₂ Iₗ x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (run_forget O sign Iₗ x)

end forget

/-! ## Attaching a user tag -/

section tag

variable {L : LocalSig.{u, v}} {X : QReg → Type w}

/-- The recursion of `tag`. -/
def tagAux (u : Fin n) : {A : QReg} → IFreeM (toIPFunctor L (QuantumGame.spec T)) X A →
    IFreeM (toIPFunctor L (taggedSpec n T)) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k => .liftBind (Cmd.prim o) fun b ↦ tagAux u (k b)
  | _, .liftBind (Cmd.query (.direct b) E ℓ) k =>
    .liftBind (Cmd.query (TaggedPort.direct b) E ℓ) fun r ↦ tagAux u (k r)
  | _, .liftBind (Cmd.query (.sign m) E ℓ) k =>
    .liftBind (Cmd.query (TaggedPort.sign u m) E ℓ) fun r ↦ tagAux u (k r)

/-- A single-key program as a tagged program: each signing request goes to the user `u`. -/
def tag (u : Fin n) {A : QReg} (x : QuantumComp L (QuantumGame.spec T) X A) :
    QuantumComp L (taggedSpec n T) X A :=
  tagAux u x

theorem tag_primBind (u : Fin n) {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L (QuantumGame.spec T) X (L.next o b)) :
    tag u (QuantumComp.primBind o k) = QuantumComp.primBind o fun b ↦ tag u (k b) :=
  rfl

theorem tag_queryBind_direct (u : Fin n) {A : QReg} (b : J) (E : QReg) (ℓ : A ≃ T b × E)
    (k : Unit → QuantumComp L (QuantumGame.spec T) X (QReg.of (T b × E))) :
    tag u (QuantumComp.queryBind (spec := QuantumGame.spec T) (.direct b) E ℓ k) =
      QuantumComp.queryBind (spec := taggedSpec n T) (.direct b) E ℓ fun r ↦ tag u (k r) :=
  rfl

theorem tag_queryBind_sign (u : Fin n) {A : QReg} (m : Req) (E : QReg) (ℓ : A ≃ U × E)
    (k : Resp → QuantumComp L (QuantumGame.spec T) X (QReg.of (U × E))) :
    tag u (QuantumComp.queryBind (spec := QuantumGame.spec T) (.sign m) E ℓ k) =
      QuantumComp.queryBind (spec := taggedSpec n T) (.sign u m) E ℓ fun r ↦ tag u (k r) :=
  rfl

/-- **A tagged program runs as the single-key program answered by its user's signer.** -/
theorem run_tag (O : QuantumRuntime (directSpec T)) (sign : Fin n → Req → Resp) (u : Fin n)
    (Iₗ : L.Interp) {A : QReg} (x : QuantumComp L (QuantumGame.spec T) X A) :
    (runtimeOf O sign).run Iₗ (tag u x) = (QuantumGame.runtimeOf O (sign u)).run Iₗ x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (QuantumRuntime.run_pure (runtimeOf O sign) Iₗ y).trans
      (QuantumRuntime.run_pure (QuantumGame.runtimeOf O (sign u)) Iₗ y).symm
  | primBind _ o k ih =>
    rw [tag_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    cases i with
    | direct b =>
      rw [tag_queryBind_direct, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | sign m =>
      rw [tag_queryBind_sign, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)

theorem run₂_tag (O : QuantumRuntime (directSpec T)) (sign : Fin n → Req → Resp) (u : Fin n)
    (Iₗ : L.Interp) {A B : QReg} {α : Type w} (x : QuantumComp₂ L (QuantumGame.spec T) A B α) :
    (runtimeOf O sign).run₂ Iₗ (tag u x) = (QuantumGame.runtimeOf O (sign u)).run₂ Iₗ x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (run_tag O sign u Iₗ x)

end tag

/-! ## Logs -/

/-- The tagged log without its tags, in order. -/
def untag (log : Log n) : QuantumGame.Log :=
  log.map Prod.snd

/-- The scalar log with every entry tagged by `u`, in order. -/
def tagLog (u : Fin n) (log : QuantumGame.Log) : Log n :=
  log.map (Prod.mk u)

theorem untag_append (log : Log n) (e : Fin n × Req × Resp) :
    untag (log ++ [e]) = untag log ++ [e.2] := by
  rw [untag, List.map_append]
  rfl

theorem tagLog_append (u : Fin n) (log : QuantumGame.Log) (e : Req × Resp) :
    tagLog u (log ++ [e]) = tagLog u log ++ [(u, e)] := by
  rw [tagLog, List.map_append]
  rfl

/-- At one user, an entry is in the untagged log iff it is in the log at the unique user. -/
theorem mem_untag_one (log : Log 1) (u : Fin 1) (e : Req × Resp) :
    e ∈ untag log ↔ (u, e) ∈ log := by
  rw [untag, List.mem_map]
  constructor
  · rintro ⟨⟨v, e'⟩, h, rfl⟩
    obtain rfl := Subsingleton.elim v u
    exact h
  · exact fun h ↦ ⟨(u, e), h, rfl⟩

/-- An entry tagged by `u` is in the tagged log iff it is in the scalar log. -/
theorem mem_tagLog (u : Fin n) (log : QuantumGame.Log) (e : Req × Resp) :
    (u, e) ∈ tagLog u log ↔ e ∈ log := by
  rw [tagLog, List.mem_map]
  constructor
  · rintro ⟨e', h, he⟩
    obtain rfl := (Prod.mk.inj he).2
    exact h
  · exact fun h ↦ ⟨e, h, rfl⟩

section logs

variable {X Y Z : QReg → Type}

/-- The signing log passes through `forget`, with its tags removed. -/
theorem logSigns_forget (leaf : ∀ A, X A → QuantumGame.Log → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (log : Log n) :
    QuantumGame.logSigns leaf (forget x) (untag log) =
      forget (logSigns (fun A y l ↦ leaf A y (untag l)) x log) := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down log)
  | queryBind _ i E ℓ k ih =>
    cases i with
    | direct b => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down log)
    | sign u m =>
      refine congrArg (IFreeM.liftBind _) (funext fun r ↦ ?_)
      have h := ih r.down (log ++ [(u, m, r.down)])
      rw [untag_append] at h
      exact h

/-- The signing log passes through `tag u`, with every entry tagged by `u`. -/
theorem logSigns_tag (u : Fin n) (leaf : ∀ A, X A → Log n → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (QuantumGame.spec T) X A) (log : QuantumGame.Log) :
    logSigns leaf (tag u x) (tagLog u log) =
      tag u (QuantumGame.logSigns (fun A y l ↦ leaf A y (tagLog u l)) x log) := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down log)
  | queryBind _ i E ℓ k ih =>
    cases i with
    | direct b => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down log)
    | sign m =>
      refine congrArg (IFreeM.liftBind _) (funext fun r ↦ ?_)
      have h := ih r.down (log ++ [(m, r.down)])
      rw [tagLog_append] at h
      exact h

/-- Relabelling the leaves before logging is logging with the relabelled leaf handler. -/
theorem logSigns_imap (f : ∀ A, X A → Y A) (leaf : ∀ A, Y A → Log n → Z A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (log : Log n) :
    logSigns leaf (x.imap f) log = logSigns (fun A y l ↦ leaf A (f A y) l) x log := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

/-- Relabelling the leaves after logging is logging with the relabelled leaf handler. -/
theorem imap_logSigns (leaf : ∀ A, X A → Log n → Y A) (g : ∀ A, Y A → Z A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (log : Log n) :
    (logSigns leaf x log).imap g = logSigns (fun A y l ↦ g A (leaf A y l)) x log := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

theorem scalar_logSigns_imap (f : ∀ A, X A → Y A) (leaf : ∀ A, Y A → QuantumGame.Log → Z A)
    {A : QReg} (x : QuantumComp LocalSig.instruments (QuantumGame.spec T) X A)
    (log : QuantumGame.Log) :
    QuantumGame.logSigns leaf (x.imap f) log =
      QuantumGame.logSigns (fun A y l ↦ leaf A (f A y) l) x log := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

theorem scalar_imap_logSigns (leaf : ∀ A, X A → QuantumGame.Log → Y A) (g : ∀ A, Y A → Z A)
    {A : QReg} (x : QuantumComp LocalSig.instruments (QuantumGame.spec T) X A)
    (log : QuantumGame.Log) :
    (QuantumGame.logSigns leaf x log).imap g =
      QuantumGame.logSigns (fun A y l ↦ g A (leaf A y l)) x log := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

end logs

/-! ## Counts -/

section counts

variable {X Y Z : QReg → Type}

/-- Counting passes through `forget`: every command keeps its direct and signing charge. -/
theorem countFrom_forget (leaf : ∀ A, X A → ℕ × ℕ → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (taggedSpec n T) X A) (k : ℕ × ℕ) :
    QuantumGame.countFrom (QuantumGame.charge (R := T) QuantumGame.direct)
        (QuantumGame.charge QuantumGame.signing) leaf (forget x) k =
      forget (QuantumGame.countFrom (charge direct) (charge signing) leaf x k) := by
  induction x using QuantumComp.inductionOn generalizing k with
  | pure _ y => rfl
  | primBind _ o f ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ f ih =>
    cases i with
    | direct b => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)
    | sign u m => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

/-- Counting passes through `tag u`: every command keeps its direct and signing charge. -/
theorem countFrom_tag (u : Fin n) (leaf : ∀ A, X A → ℕ × ℕ → Y A) {A : QReg}
    (x : QuantumComp LocalSig.instruments (QuantumGame.spec T) X A) (k : ℕ × ℕ) :
    QuantumGame.countFrom (charge (T := T) direct) (charge signing) leaf (tag u x) k =
      tag u (QuantumGame.countFrom (QuantumGame.charge QuantumGame.direct)
        (QuantumGame.charge QuantumGame.signing) leaf x k) := by
  induction x using QuantumComp.inductionOn generalizing k with
  | pure _ y => rfl
  | primBind _ o f ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ i E ℓ f ih =>
    cases i with
    | direct b => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)
    | sign m => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _)

/-- Relabelling the leaves before counting is counting with the relabelled leaf handler. -/
theorem countFrom_imap_leaf {spec : QuantumOracleSpec.{0, 0}} (c d : QuantumGame.Charge spec)
    (f : ∀ A, X A → Y A) (leaf : ∀ A, Y A → ℕ × ℕ → Z A) {A : QReg}
    (x : IFreeM (QuantumGame.Cmds spec) X A) (k : ℕ × ℕ) :
    QuantumGame.countFrom c d leaf (x.imap f) k =
      QuantumGame.countFrom c d (fun A y m ↦ leaf A (f A y) m) x k := by
  induction x using IFreeM.inductionOn generalizing k with
  | pure _ _ => rfl
  | liftBind _ a g ih => exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _)

/-- Relabelling the leaves after counting is counting with the relabelled leaf handler. -/
theorem imap_countFrom {spec : QuantumOracleSpec.{0, 0}} (c d : QuantumGame.Charge spec)
    (leaf : ∀ A, X A → ℕ × ℕ → Y A) (g : ∀ A, Y A → Z A) {A : QReg}
    (x : IFreeM (QuantumGame.Cmds spec) X A) (k : ℕ × ℕ) :
    (QuantumGame.countFrom c d leaf x k).imap g =
      QuantumGame.countFrom c d (fun A y m ↦ g A (leaf A y m)) x k := by
  induction x using IFreeM.inductionOn generalizing k with
  | pure _ _ => rfl
  | liftBind _ a f ih => exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _)

end counts

/-! ## Outputs -/

/-- The single-key output of a tagged output: the forged pair and the untagged log. -/
def oneOutput (o : Output n) : QuantumGame.Output :=
  (o.1.2, untag o.2)

/-- The tagged output of a single-key output at the user `u`. -/
def tagOutput (u : Fin n) (o : QuantumGame.Output) : Output n :=
  ((u, o.1), tagLog u o.2)

/-- At one user the tagged winning event is the single-key event of the projection. -/
theorem wins_oneOutput (h : QuantumGame.Honest) (o : Output 1) :
    QuantumGame.wins h (oneOutput o) ↔ wins (fun _ ↦ h) o := by
  rw [QuantumGame.wins, QuantumGame.fresh, wins, oneOutput]
  exact and_congr Iff.rfl (not_congr (mem_untag_one o.2 o.1.1 _))

/-- The tagged winning event at the output of user `u` is the event of `u`'s single-key game. -/
theorem wins_tagOutput (h : Honest n) (u : Fin n) (o : QuantumGame.Output) :
    wins h (tagOutput u o) ↔ QuantumGame.wins (h u) o := by
  rw [QuantumGame.wins, QuantumGame.fresh, wins, tagOutput]
  exact and_congr Iff.rfl (not_congr (mem_tagLog u o.2 _))

/-- At one user every log entry is a request to the unique user. -/
theorem userCount_one (u : Fin 1) (z : GameResult 1) : userCount u z = z.1.2.length := by
  rw [userCount, List.filter_eq_self.2 fun e _ ↦ decide_eq_true (Subsingleton.elim e.1 u)]

/-- At one user, a signing count within `min B s` is, on the paths where the count is the log
length, a count within `B` with at most `s` log entries. -/
theorem countLawOf_min (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (a : QuantumGame.Adversary T) (W : QuantumGame.Output → Prop) (q B s : ℕ) :
    QuantumGame.countLawOf O h a {y | W y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ min B s} =
      QuantumGame.countLawOf O h a {y | W y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ B ∧ y.1.2.length ≤ s} := by
  let _ : MeasurableSpace QuantumGame.GameResult := ⊤
  have hn : QuantumGame.countLawOf O h a {y | y.2.2 = y.1.2.length}ᶜ = 0 :=
    QuantumGame.countLawOf_signs_ne_length O h a
  rw [← MeasureTheory.measure_inter_conull hn,
    ← MeasureTheory.measure_inter_conull (s := {y | W y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ B ∧
      y.1.2.length ≤ s}) hn]
  refine congrArg _ (Set.ext fun y ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, le_min_iff]
  constructor
  · rintro ⟨⟨hw, hq, hB, hs⟩, he⟩
    exact ⟨⟨hw, hq, hB, he.symm.le.trans hs⟩, he⟩
  · rintro ⟨⟨hw, hq, hB, hs⟩, he⟩
    exact ⟨⟨hw, hq, hB, he.le.trans hs⟩, he⟩

end OneUser

open OneUser

/-! ## One-user adversaries -/

/-- **A one-user adversary as a single-key adversary**: the key vector is the constant vector,
signing requests lose their (unique) tag and the forgery loses its user. -/
def toParallel (a : TaggedAdversary 1 T) : QuantumGame.Adversary T :=
  fun pk ↦ forget (QuantumComp₂.map Prod.snd (a fun _ ↦ pk))

/-- **A single-key adversary as a one-user adversary**: the key is the entry at the unique user,
signing requests and the forgery are tagged by it. -/
def ofParallel (a : QuantumGame.Adversary T) : TaggedAdversary 1 T :=
  fun pk ↦ tag 0 (QuantumComp₂.map (Prod.mk 0) (a (pk 0)))

theorem logged_toParallel (a : TaggedAdversary 1 T) (pk : PK) :
    QuantumGame.logged (toParallel a pk) =
      forget (QuantumComp₂.map oneOutput (logged (a fun _ ↦ pk))) := by
  refine (logSigns_forget (n := 1) _ (QuantumComp₂.map Prod.snd (a fun _ ↦ pk)) []).trans ?_
  exact congrArg forget ((logSigns_imap _ _ _ []).trans
    (imap_logSigns (Y := QuantumComp₂.Leaf U (Output 1))
      (Z := QuantumComp₂.Leaf U QuantumGame.Output)
      (fun _ (l : QuantumComp₂.Leaf U (Forgery 1) _) log ↦ ⟨l.1, (l.2, log)⟩)
      (fun _ (p : QuantumComp₂.Leaf U (Output 1) _) ↦ ⟨p.1, oneOutput p.2⟩)
      (a fun _ ↦ pk) []).symm)

theorem logged_ofParallel (a : QuantumGame.Adversary T) (pk : Fin 1 → PK) :
    logged (ofParallel a pk) =
      tag 0 (QuantumComp₂.map (tagOutput 0) (QuantumGame.logged (a (pk 0)))) := by
  refine (logSigns_tag (n := 1) 0 _ (QuantumComp₂.map (Prod.mk 0) (a (pk 0))) []).trans ?_
  exact congrArg (tag 0)
    ((scalar_logSigns_imap _ _ _ []).trans
      (scalar_imap_logSigns (Y := QuantumComp₂.Leaf U QuantumGame.Output)
        (Z := QuantumComp₂.Leaf U (Output 1))
        (fun _ (l : QuantumComp₂.Leaf U F _) log ↦ ⟨l.1, (l.2, log)⟩)
        (fun _ (p : QuantumComp₂.Leaf U QuantumGame.Output _) ↦ ⟨p.1, tagOutput 0 p.2⟩)
        (a (pk 0)) []).symm)

theorem counted_logged_toParallel (a : TaggedAdversary 1 T) (pk : PK) :
    QuantumGame.counted (QuantumGame.logged (toParallel a pk)) =
      forget (QuantumComp₂.map (fun z : GameResult 1 ↦ (oneOutput z.1, z.2))
        (counted (logged (a fun _ ↦ pk)))) := by
  rw [logged_toParallel]
  exact (countFrom_forget _ _ _).trans (congrArg forget
    ((countFrom_imap_leaf _ _ _ _ _ _).trans (imap_countFrom (charge direct) (charge signing)
      QuantumGame.countLeaf (fun _ (p : QuantumComp₂.Leaf U (Output 1 × ℕ × ℕ) _) ↦
        (⟨p.1, (oneOutput p.2.1, p.2.2)⟩ : QuantumComp₂.Leaf U QuantumGame.GameResult _))
        (logged (a fun _ ↦ pk)) (0, 0)).symm))

theorem counted_logged_ofParallel (a : QuantumGame.Adversary T) (pk : Fin 1 → PK) :
    counted (logged (ofParallel a pk)) =
      tag 0 (QuantumComp₂.map (fun y : QuantumGame.GameResult ↦
        ((tagOutput 0 y.1, y.2) : GameResult 1))
          (QuantumGame.counted (QuantumGame.logged (a (pk 0))))) := by
  rw [logged_ofParallel]
  exact (countFrom_tag 0 _ _ _).trans (congrArg (tag 0)
    ((countFrom_imap_leaf _ _ _ _ _ _).trans (imap_countFrom (QuantumGame.charge
      QuantumGame.direct) (QuantumGame.charge QuantumGame.signing) QuantumGame.countLeaf
        (fun _ (p : QuantumComp₂.Leaf U (QuantumGame.Output × ℕ × ℕ) _) ↦
          (⟨p.1, (tagOutput 0 p.2.1, p.2.2)⟩ : QuantumComp₂.Leaf U (GameResult 1) _))
        (QuantumGame.logged (a (pk 0))) (0, 0)).symm))

/-- **Fixed-runtime law, one user to single key.** Against any direct runtime, with its private
register, the single-key law of `toParallel a` is the one-user law of `a` pushed forward along
`oneOutput`. -/
theorem lawOf_toParallel (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (a : TaggedAdversary 1 T) :
    QuantumGame.lawOf O h (toParallel a) =
      @MeasureTheory.Measure.map _ _ ⊤ ⊤ oneOutput (lawOf O (fun _ ↦ h) a) := by
  let _ : MeasurableSpace (Output 1) := ⊤
  let _ : MeasurableSpace QuantumGame.Output := ⊤
  have hr : (QuantumGame.runtimeOf O h.sign).run₂ .instruments (QuantumGame.logged
      (toParallel a h.pk)) = ((runtimeOf O fun _ : Fin 1 ↦ h.sign).run₂ .instruments
        (logged (a fun _ ↦ h.pk))).map oneOutput := by
    rw [logged_toParallel, run₂_forget, QuantumRuntime.run₂_map]
  exact (congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init))
    hr).trans (SubInstrument.outcomeMeasure_map_eq_map measurable_from_top _ _)

/-- **Fixed-runtime law, single key to one user**: pushed forward along `tagOutput 0`. -/
theorem lawOf_ofParallel (O : QuantumRuntime (directSpec T)) (h : Honest 1)
    (a : QuantumGame.Adversary T) :
    lawOf O h (ofParallel a) =
      @MeasureTheory.Measure.map _ _ ⊤ ⊤ (tagOutput 0) (QuantumGame.lawOf O (h 0) a) := by
  let _ : MeasurableSpace (Output 1) := ⊤
  let _ : MeasurableSpace QuantumGame.Output := ⊤
  have hr : (runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
      (logged (ofParallel a fun u ↦ (h u).pk)) =
        ((QuantumGame.runtimeOf O (h 0).sign).run₂ .instruments
          (QuantumGame.logged (a (h 0).pk))).map (tagOutput 0) := by
    rw [logged_ofParallel, run₂_tag, QuantumRuntime.run₂_map]
  exact (congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init))
    hr).trans (SubInstrument.outcomeMeasure_map_eq_map measurable_from_top _ _)

theorem lawOf_toParallel_apply (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (a : TaggedAdversary 1 T) (S : Set QuantumGame.Output) :
    QuantumGame.lawOf O h (toParallel a) S = lawOf O (fun _ ↦ h) a (oneOutput ⁻¹' S) := by
  let _ : MeasurableSpace (Output 1) := ⊤
  let _ : MeasurableSpace QuantumGame.Output := ⊤
  rw [lawOf_toParallel]
  exact MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top

theorem lawOf_ofParallel_apply (O : QuantumRuntime (directSpec T)) (h : Honest 1)
    (a : QuantumGame.Adversary T) (S : Set (Output 1)) :
    lawOf O h (ofParallel a) S = QuantumGame.lawOf O (h 0) a (tagOutput 0 ⁻¹' S) := by
  let _ : MeasurableSpace (Output 1) := ⊤
  let _ : MeasurableSpace QuantumGame.Output := ⊤
  rw [lawOf_ofParallel]
  exact MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top

/-- **Counted law, one user to single key**: the counts are unchanged and the output is pushed
forward along `oneOutput`. -/
theorem countLawOf_toParallel (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (a : TaggedAdversary 1 T) :
    QuantumGame.countLawOf O h (toParallel a) =
      @MeasureTheory.Measure.map _ _ ⊤ ⊤ (fun z : GameResult 1 ↦ (oneOutput z.1, z.2))
        (countLawOf O (fun _ ↦ h) a) := by
  let _ : MeasurableSpace (GameResult 1) := ⊤
  let _ : MeasurableSpace QuantumGame.GameResult := ⊤
  have hr : (QuantumGame.runtimeOf O h.sign).run₂ .instruments
      (QuantumGame.counted (QuantumGame.logged (toParallel a h.pk))) =
        ((runtimeOf O fun _ : Fin 1 ↦ h.sign).run₂ .instruments
          (counted (logged (a fun _ ↦ h.pk)))).map
            fun z : GameResult 1 ↦ (oneOutput z.1, z.2) := by
    rw [counted_logged_toParallel, run₂_forget, QuantumRuntime.run₂_map]
  exact (congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init))
    hr).trans (SubInstrument.outcomeMeasure_map_eq_map measurable_from_top _ _)

/-- **Counted law, single key to one user**: the counts are unchanged and the output is pushed
forward along `tagOutput 0`. -/
theorem countLawOf_ofParallel (O : QuantumRuntime (directSpec T)) (h : Honest 1)
    (a : QuantumGame.Adversary T) :
    countLawOf O h (ofParallel a) =
      @MeasureTheory.Measure.map _ _ ⊤ ⊤
        (fun y : QuantumGame.GameResult ↦ ((tagOutput 0 y.1, y.2) : GameResult 1))
        (QuantumGame.countLawOf O (h 0) a) := by
  let _ : MeasurableSpace (GameResult 1) := ⊤
  let _ : MeasurableSpace QuantumGame.GameResult := ⊤
  have hr : (runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
      (counted (logged (ofParallel a fun u ↦ (h u).pk))) =
        ((QuantumGame.runtimeOf O (h 0).sign).run₂ .instruments
          (QuantumGame.counted (QuantumGame.logged (a (h 0).pk)))).map
            fun y : QuantumGame.GameResult ↦ ((tagOutput 0 y.1, y.2) : GameResult 1) := by
    rw [counted_logged_ofParallel, run₂_tag, QuantumRuntime.run₂_map]
  exact (congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init))
    hr).trans (SubInstrument.outcomeMeasure_map_eq_map measurable_from_top _ _)

/-- **In-budget winning mass, one user to single key**, against any direct runtime: the total
cap `B` and the target cap `s` are the single cap `min B s`. -/
theorem winWithin_toParallel (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (q B s : ℕ) (a : TaggedAdversary 1 T) :
    QuantumGame.winWithin O h q (min B s) (toParallel a) = winWithin O (fun _ ↦ h) q B s a := by
  let _ : MeasurableSpace (GameResult 1) := ⊤
  let _ : MeasurableSpace QuantumGame.GameResult := ⊤
  refine (countLawOf_min O h (toParallel a) (QuantumGame.wins h) q B s).trans ?_
  rw [countLawOf_toParallel,
    MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top,
    winWithin]
  refine congrArg _ (Set.ext fun z ↦ ?_)
  have hl : (untag z.1.2).length = z.1.2.length := by rw [untag, List.length_map]
  change QuantumGame.wins h (oneOutput z.1) ∧ z.2.1 ≤ q ∧ z.2.2 ≤ B ∧
      (untag z.1.2).length ≤ s ↔
    wins (fun _ ↦ h) z.1 ∧ z.2.1 ≤ q ∧ z.2.2 ≤ B ∧ userCount z.1.1.1 z ≤ s
  rw [hl, wins_oneOutput, userCount_one]

/-- **In-budget winning mass, single key to one user**, against any direct runtime. -/
theorem winWithin_ofParallel (O : QuantumRuntime (directSpec T)) (h : Honest 1) (q B s : ℕ)
    (a : QuantumGame.Adversary T) :
    winWithin O h q B s (ofParallel a) = QuantumGame.winWithin O (h 0) q (min B s) a := by
  let _ : MeasurableSpace (GameResult 1) := ⊤
  let _ : MeasurableSpace QuantumGame.GameResult := ⊤
  refine Eq.trans ?_ (countLawOf_min O (h 0) a (QuantumGame.wins (h 0)) q B s).symm
  rw [winWithin, countLawOf_ofParallel,
    MeasureTheory.Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  refine congrArg _ (Set.ext fun y ↦ ?_)
  have hl : (tagLog (0 : Fin 1) y.1.2).length = y.1.2.length := by rw [tagLog, List.length_map]
  have hu : userCount 0 ((tagOutput 0 y.1, y.2) : GameResult 1) = y.1.2.length :=
    (userCount_one 0 _).trans hl
  change wins h (tagOutput 0 y.1) ∧ y.2.1 ≤ q ∧ y.2.2 ≤ B ∧
      userCount 0 ((tagOutput 0 y.1, y.2) : GameResult 1) ≤ s ↔
    QuantumGame.wins (h 0) y.1 ∧ y.2.1 ≤ q ∧ y.2.2 ≤ B ∧ y.1.2.length ≤ s
  rw [wins_tagOutput, hu]

/-- **Equal winning mass, one user to single key**, against any direct runtime. -/
theorem winOf_toParallel (O : QuantumRuntime (directSpec T)) (h : QuantumGame.Honest)
    (a : TaggedAdversary 1 T) :
    QuantumGame.winOf O h (toParallel a) = winOf O (fun _ ↦ h) a := by
  rw [QuantumGame.winOf, lawOf_toParallel_apply, winOf]
  exact congrArg _ (Set.ext fun o ↦ wins_oneOutput h o)

/-- **Equal winning mass, single key to one user**, against any direct runtime. -/
theorem winOf_ofParallel (O : QuantumRuntime (directSpec T)) (h : Honest 1)
    (a : QuantumGame.Adversary T) :
    winOf O h (ofParallel a) = QuantumGame.winOf O (h 0) a := by
  rw [winOf, lawOf_ofParallel_apply, QuantumGame.winOf]
  exact congrArg _ (Set.ext fun o ↦ wins_tagOutput h 0 o)

end leanSphincs.QuantumGame.Multi
