module

public import Proof.Quantum.Hybrid.Grade.RecordErase
public import Proof.Quantum.Parallel.Expand
public import Proof.Quantum.Stopped.TranslateCost

@[expose] public section

/-!
# The grouped template of a parallel adversary

The template of `Stopped` runs a scalar adversary over the template ports, answering each signing
request by a framed signer. For a parallel adversary of width `P` on the `h` wires, the grouped
template `gtemplate v sg` keeps every local operation, answers each signing request by the
realized signer on the old ports (`liftL`), and makes each direct layer **one** call of the batch
port of `roundSpec`, after which the batch register `(Fin P → Z) × (Fin P → X)` is moved back to
the wire register `Fin P → Z × X` (`toBatch`).

* **Exact expansion** (`seqBatch_gtemplate`): the scalar expansion `seqBatch` of the grouped
  template is the realized scalar template of the serial expansion `expand` of `regroupT y`.
  `regroupT` inserts, after each direct layer, the move of the wire register to the batch
  register and back (`move`): the two moves that `seqBatch` and the grouped template place after
  the serialized layer.
* **The inserted moves are invisible** (`run₂_regroupT`, `lawOf_regroup`, `winOf_regroup`,
  `win_regroup`, `bounded_regroup`): against every runtime they compose to the identity, and they
  make no call.
* **Charges** (`cost_gtemplate`): a direct layer costs the charge of the batch port; a signing
  request the charge of the realized signer on the old ports.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrom.Parallel

open _root_.Quantum _root_.Quantum.Parallel _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Stopped
open leanSphincs.QuantumGame.Parallel (reg serialPrefix wiresOf callMacro callMacro_eq expand
  expand_queryBind_direct logSigns_expand serial)

/-! ## Relabelling moves -/

section move

variable {s : QuantumOracleSpec.{0, 0}} {A B C : QReg} {α : Type}

/-- Relabel the register along `e`, then continue with `k`. -/
noncomputable def move (e : A ≃ B) (k : QComp s B C α) : QComp s A C α :=
  QuantumComp₂.primBind (L := LocalSig.instruments) ⟨Unit, fun _ ↦ B, SubInstrument.relabel e⟩
    fun _ ↦ k

theorem act_bind_move (e : A ≃ B) (k : QComp s B C α) :
    QuantumComp₂.bind (QComp.act (SubInstrument.relabel e)) (fun _ ↦ k) = move e k :=
  rfl

theorem run₂_move (Rt : QuantumRuntime s) (e : A ≃ B) (k : QComp s B C α) :
    Rt.run₂ .instruments (move e k) =
      ((SubInstrument.relabel e).frame Rt.D).bind fun _ ↦ Rt.run₂ .instruments k :=
  QuantumRuntime.run₂_act_bind Rt (SubInstrument.relabel e) fun _ ↦ k

/-- A move and its inverse run as nothing. -/
theorem run₂_move_symm (Rt : QuantumRuntime s) (e : A ≃ B) (k : QComp s A C α) :
    Rt.run₂ .instruments (move e (move e.symm k)) = Rt.run₂ .instruments k := by
  have he : (e.prodCongr (Equiv.refl Rt.D)).trans (e.symm.prodCongr (Equiv.refl Rt.D)) =
      Equiv.refl _ := Equiv.ext fun _ ↦ by simp
  rw [run₂_move, run₂_move, SubInstrument.frame_relabel, SubInstrument.frame_relabel,
    ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, he,
    SubInstrument.relabel_refl, SubInstrument.pure_bind]

end move

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {P : ℕ}

/-- The parallel game of width `P` on the `h` wires. -/
abbrev wspec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (P : ℕ) :=
  QuantumGame.spec (reg P (wiresOf Z X))

variable (X Z P) in
/-- Move the wire register of a layer, beside `E`, to the batch register. -/
def toBatch (i : Fin P → Unit) (E : QReg) :
    QReg.of (reg P (wiresOf Z X) i × E) ≃ QReg.of ((batchSpec X Z P).In () × E) :=
  (tupEquiv X Z P).prodCongr (Equiv.refl E)

/-! ## Regrouping a parallel adversary -/

section regroup

variable {B : QReg} {α : Type}

/-- The recursion of `regroupT`. -/
noncomputable def regroupAux :
    {A : QReg} → IFreeM (SignTree (wspec X Z P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (wspec X Z P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ regroupAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.direct i) E e) fun r ↦
      move (toBatch X Z P i E) (move (toBatch X Z P i E).symm (regroupAux (k r)))
  | _, .liftBind (.query (.sign m) E e) k =>
    .liftBind (.query (.sign m) E e) fun r ↦ regroupAux (k r)

/-- After each direct layer, move the wire register to the batch register and back. -/
noncomputable def regroupT {A : QReg} (x : QComp (wspec X Z P) A B α) :
    QComp (wspec X Z P) A B α :=
  regroupAux x

/-- The regrouped adversary. -/
noncomputable def regroup (b : QuantumGame.Parallel.Adversary P (wiresOf Z X)) :
    QuantumGame.Parallel.Adversary P (wiresOf Z X) :=
  fun pk ↦ regroupT (b pk)

section unfold

variable {A : QReg}

theorem regroupT_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wspec X Z P) (LocalSig.instruments.{0}.next o c) B α) :
    regroupT (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ regroupT (k c) :=
  rfl

theorem regroupT_queryBind_direct (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E)
    (k : Unit → QComp (wspec X Z P) (QReg.of (reg P (wiresOf Z X) i × E)) B α) :
    regroupT (QuantumComp₂.queryBind (spec := wspec X Z P) (.direct i) E e k) =
      QuantumComp₂.queryBind (spec := wspec X Z P) (.direct i) E e fun r ↦
        move (toBatch X Z P i E) (move (toBatch X Z P i E).symm (regroupT (k r))) :=
  rfl

theorem regroupT_queryBind_sign (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (wspec X Z P) (QReg.of (U × E)) B α) :
    regroupT (QuantumComp₂.queryBind (spec := wspec X Z P) (.sign m) E e k) =
      QuantumComp₂.queryBind (spec := wspec X Z P) (.sign m) E e fun r ↦ regroupT (k r) :=
  rfl

end unfold

/-- Regrouping commutes with logging the signing requests. -/
theorem logSigns_regroupT {A : QReg} {β : Type}
    (leaf : ∀ u, QuantumComp₂.Leaf B α u → Log → QuantumComp₂.Leaf B β u)
    (x : QComp (wspec X Z P) A B α) (log : Log) :
    logSigns leaf (regroupT x) log = regroupT (logSigns leaf x log) := by
  induction x using QuantumComp₂.inductionOn generalizing log with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _ _)
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      exact congrArg (IFreeM.liftBind _) (funext fun r ↦ congrArg (IFreeM.liftBind _)
        (funext fun _ ↦ congrArg (IFreeM.liftBind _) (funext fun _ ↦ ih r.down _ _)))
    | sign m => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _ _)

theorem logged_regroupT {A : QReg} (x : QComp (wspec X Z P) A B α) :
    logged (regroupT x) = regroupT (logged x) :=
  logSigns_regroupT _ x []

/-- **The inserted moves are invisible**: against every runtime the regrouped program runs as the
program. -/
theorem run₂_regroupT (Rt : QuantumRuntime (wspec X Z P)) {A : QReg}
    (x : QComp (wspec X Z P) A B α) :
    Rt.run₂ .instruments (regroupT x) = Rt.run₂ .instruments x := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih =>
    rw [regroupT_primBind, QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    simp only [ih]
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      rw [regroupT_queryBind_direct, QuantumRuntime.run₂_queryBind,
        QuantumRuntime.run₂_queryBind]
      exact congrArg _ (funext fun r ↦ (run₂_move_symm Rt _ _).trans (ih r))
    | sign m =>
      rw [regroupT_queryBind_sign, QuantumRuntime.run₂_queryBind,
        QuantumRuntime.run₂_queryBind]
      simp only [ih]

/-- The regrouped program has the charges of the program. -/
theorem charge_regroupT {cost : QuantumGame.Port (Fin P → Unit) → ℕ} {A : QReg}
    {x : QComp (wspec X Z P) A B α} {n : ℕ} (h : IFreeM.IsChargeBound x (charge cost) n) :
    IFreeM.IsChargeBound (regroupT x) (charge cost) n := by
  induction x using QuantumComp₂.inductionOn generalizing n with
  | pure _ _ => trivial
  | primBind _ _ o k ih => exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      exact ⟨h.1, fun r ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ih r.down (h.2 r)⟩⟩⟩
    | sign m => exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩

variable (O : QuantumRuntime (QuantumGame.directSpec (reg P (wiresOf Z X))))
  (h : QuantumGame.Honest) (b : QuantumGame.Parallel.Adversary P (wiresOf Z X))

/-- **The regrouped adversary has the law of the adversary**, against every oracle. -/
theorem lawOf_regroup : lawOf O h (regroup b) = lawOf O h b := by
  unfold lawOf
  rw [regroup, logged_regroupT, QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂,
    run₂_regroupT]

theorem winOf_regroup : winOf O h (regroup b) = winOf O h b := by
  rw [winOf, winOf, lawOf_regroup]

theorem win_regroup (A : QuantumGame.Action (reg P (wiresOf Z X))) :
    win A h (regroup b) = win A h b :=
  winOf_regroup _ h b

theorem bounded_regroup {q s : ℕ} (hb : QuantumGame.Parallel.Bounded b q s) :
    QuantumGame.Parallel.Bounded (regroup b) q s :=
  fun pk ↦ ⟨charge_regroupT (hb pk).1, charge_regroupT (hb pk).2⟩

end regroup

/-! ## The scalar expansion and the scalar template -/

section scalar

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}
  (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good))

/-- The serial expansion on fixed-register programs. -/
noncomputable def expandQ {A : QReg} (y : QComp (wspec X Z P) A B α) :
    QComp (QuantumGame.spec (wiresOf Z X)) A B α :=
  expand y

/-- The `h` port of the scalar template. -/
abbrev hOnly : Unit → SpongePort := fun _ ↦ .h

/-- The scalar template on the `h` wires, on fixed-register programs. -/
noncomputable def templateH {A : QReg} (y : QComp (QuantumGame.spec (wiresOf Z X)) A B α) :
    QComp (tmplSpec X Z S D M good) A B α :=
  template hOnly sg y

section unfold

variable {A C : QReg}

theorem expandQ_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wspec X Z P) (LocalSig.instruments.{0}.next o c) B α) :
    expandQ (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ expandQ (k c) :=
  rfl

theorem expandQ_queryBind_sign (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (wspec X Z P) (QReg.of (U × E)) B α) :
    expandQ (QuantumComp₂.queryBind (spec := wspec X Z P) (.sign m) E e k) =
      QuantumComp₂.queryBind (spec := QuantumGame.spec (wiresOf Z X)) (.sign m) E e fun r ↦
        expandQ (k r) :=
  rfl

theorem expandQ_queryBind_direct (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E)
    (k : Unit → QComp (wspec X Z P) (QReg.of (reg P (wiresOf Z X) i × E)) B α) :
    expandQ (QuantumComp₂.queryBind (spec := wspec X Z P) (.direct i) E e k) =
      QuantumComp₂.bind (callMacro i E e) fun _ ↦ expandQ (k ()) :=
  expand_queryBind_direct i E e k

theorem expandQ_move (e : A ≃ C) (k : QComp (wspec X Z P) C B α) :
    expandQ (move e k) = move e (expandQ k) :=
  rfl

theorem templateH_move (e : A ≃ C) (k : QComp (QuantumGame.spec (wiresOf Z X)) C B α) :
    templateH (good := good) sg (move e k) = move e (templateH sg k) :=
  rfl

theorem realizeT_move (e : A ≃ C) (k : QComp (tmplSpec X Z S D M good) C B α) :
    realizeT v (move e k) = move e (realizeT v k) :=
  rfl

theorem seqBatch_move (e : A ≃ C) (k : QComp (roundSpec X Z S M P) C B α) :
    seqBatch (move e k) = move e (seqBatch k) :=
  rfl

end unfold

/-- The serial expansion commutes with logging the signing requests. -/
theorem logged_expandQ {A : QReg} (y : QComp (wspec X Z P) A B α) :
    logged (expandQ y) = expandQ (logged y) :=
  logSigns_expand _ y []

/-- The scalar template commutes with sequencing. -/
theorem templateH_bind {A C : QReg} {β : Type} (x : QComp (QuantumGame.spec (wiresOf Z X)) A B α)
    (k : α → QComp (QuantumGame.spec (wiresOf Z X)) B C β) :
    templateH (good := good) sg (x.bind k) = QuantumComp₂.bind (templateH sg x) fun a ↦
      templateH sg (k a) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k' ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
  | queryBind _ _ i E e k' ih =>
    cases i with
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
    | sign m =>
      change QuantumComp₂.bind (framed sg m E e) (fun r ↦ templateH sg ((k' r).bind k)) =
        QuantumComp₂.bind (QuantumComp₂.bind (framed sg m E e) fun r ↦ templateH sg (k' r))
          fun a ↦ templateH sg (k a)
      rw [QuantumComp₂.bind_assoc]
      exact congrArg _ (funext fun r ↦ ih r k)

/-- The realized scalar template of a direct block is its lift to the `h` port. -/
theorem realizeT_templateH_embed {A : QReg}
    (z : QComp (QuantumGame.directSpec (wiresOf Z X)) A B α) :
    realizeT v (templateH (good := good) sg (QuantumGame.embed z)) = hLift X Z S M z := by
  induction z using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)

/-- The realized scalar template of a serialized layer: the serialized layer at the `h` port. -/
theorem realizeT_templateH_callMacro {A : QReg} (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E) :
    realizeT v (templateH (good := good) sg (callMacro i E e)) =
      hLift X Z S M (QuantumGame.frameBlock (serialPrefix (wiresOf Z X) i P le_rfl) E e) :=
  realizeT_templateH_embed v sg _

end scalar

/-! ## The grouped template -/

section grouped

variable {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α : Type}
  (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good))

/-- The recursion of `gtemplate`. -/
noncomputable def gtemplateAux :
    {A : QReg} → IFreeM (SignTree (wspec X Z P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (roundSpec X Z S M P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ gtemplateAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inr ()) E (e.trans (toBatch X Z P i E))) fun r ↦
      move (toBatch X Z P i E).symm (gtemplateAux (k r))
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (liftL (t := batchSpec X Z P) (realizeT v (framed sg m E e))) fun r ↦
      gtemplateAux (k (ULift.up r))

/-- **The grouped template**: local operations kept, each signing request answered by the
realized signer on the old ports, each direct layer one batch call, then the batch register moved
back to the wire register. -/
noncomputable def gtemplate {A : QReg} (x : QComp (wspec X Z P) A B α) :
    QComp (roundSpec X Z S M P) A B α :=
  gtemplateAux v sg x

section unfold

variable {A : QReg}

theorem gtemplate_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wspec X Z P) (LocalSig.instruments.{0}.next o c) B α) :
    gtemplate v sg (QuantumComp₂.primBind o k) =
      QuantumComp₂.primBind o fun c ↦ gtemplate v sg (k c) :=
  rfl

theorem gtemplate_queryBind_direct (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E)
    (k : Unit → QComp (wspec X Z P) (QReg.of (reg P (wiresOf Z X) i × E)) B α) :
    gtemplate v sg (QuantumComp₂.queryBind (spec := wspec X Z P) (.direct i) E e k) =
      QuantumComp₂.queryBind (spec := roundSpec X Z S M P) (.inr ()) E
        (e.trans (toBatch X Z P i E)) fun r ↦ move (toBatch X Z P i E).symm (gtemplate v sg (k r)) :=
  rfl

theorem gtemplate_queryBind_sign (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (wspec X Z P) (QReg.of (U × E)) B α) :
    gtemplate v sg (QuantumComp₂.queryBind (spec := wspec X Z P) (.sign m) E e k) =
      QuantumComp₂.bind (liftL (t := batchSpec X Z P) (realizeT v (framed sg m E e))) fun r ↦
        gtemplate v sg (k r) :=
  rfl

end unfold

/-- **Exact expansion of the grouped template.** The scalar expansion of the grouped template is
the realized scalar template of the serial expansion of the regrouped program. -/
theorem seqBatch_gtemplate {A : QReg} (y : QComp (wspec X Z P) A B α) :
    seqBatch (gtemplate v sg y) = realizeT v (templateH (good := good) sg (expandQ (regroupT y))) := by
  induction y using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih =>
    rw [gtemplate_primBind, regroupT_primBind, expandQ_primBind]
    exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      have he : (e.trans (toBatch X Z P i E)).trans
          ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E)) = e :=
        Equiv.ext fun x ↦ Prod.ext ((tupEquiv X Z P).symm_apply_apply _) rfl
      have hF : hLift X Z S M (QuantumGame.frameBlock
          (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl) E
            ((e.trans (toBatch X Z P i E)).trans
              ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E)))) =
          hLift X Z S M (QuantumGame.frameBlock (serialPrefix (wiresOf Z X) i P le_rfl) E e) :=
        congrArg (fun ℓ ↦ hLift X Z S M (QuantumGame.frameBlock
          (serialPrefix (wiresOf Z X) (fun _ ↦ ()) P le_rfl) E ℓ)) he
      have hR : realizeT v (templateH (good := good) sg (expandQ
          (regroupT (QuantumComp₂.queryBind (spec := wspec X Z P) (.direct i) E e k)))) =
          QuantumComp₂.bind (hLift X Z S M (QuantumGame.frameBlock
            (serialPrefix (wiresOf Z X) i P le_rfl) E e)) fun _ ↦
              move (toBatch X Z P i E) (move (toBatch X Z P i E).symm
                (realizeT v (templateH sg (expandQ (regroupT (k ())))))) := by
        rw [regroupT_queryBind_direct, expandQ_queryBind_direct, templateH_bind, realizeT_bind₂,
          realizeT_templateH_callMacro]
        rfl
      refine (seqBatch_queryBind_inr₂ (S := S) (M' := M) E (e.trans (toBatch X Z P i E))
        fun r ↦ move (toBatch X Z P i E).symm (gtemplate v sg (k r))).trans ?_
      refine ((QuantumComp₂.bind_assoc _ _ _).trans ?_).trans hR.symm
      refine (congrArg (fun y ↦ QuantumComp₂.bind y fun _ ↦ move (toBatch X Z P i E)
        (move (toBatch X Z P i E).symm (seqBatch (gtemplate v sg (k ()))))) hF).trans ?_
      rw [ih]
    | sign m =>
      refine (seqBatch_bind₂ (liftL (t := batchSpec X Z P) (realizeT v (framed sg m E e)))
        fun r ↦ gtemplate v sg (k r)).trans ?_
      erw [seqBatch_liftL]
      change _ = realizeT v (QuantumComp₂.bind (framed sg m E e) fun r ↦
        templateH sg (expandQ (regroupT (k r))))
      exact (congrArg _ (funext fun r ↦ ih r)).trans (realizeT_bind₂ v _ _).symm

/-! ## Charges -/

/-- A program on the old ports, read on the grouped ports, has the charges of the old ports. -/
theorem isChargeBound_liftL {Ω : QReg → Type} {A : QReg} (κ : (roundSpec X Z S M P).Port → ℕ)
    {y : QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A} {n : ℕ}
    (h : IFreeM.IsChargeBound y (portCharge fun i ↦ κ (.inl i)) n) :
    IFreeM.IsChargeBound (liftL (t := batchSpec X Z P) y) (portCharge κ) n := by
  refine IFreeM.IsChargeBound.mapLens inlLens ?_
  have he : (fun A c ↦ portCharge κ A ((inlLens (L := LocalSig.instruments.{0})
      (s := recHwSpec X Z S M) (t := batchSpec X Z P)).toFunA A c)) =
        portCharge fun i ↦ κ (.inl i) := by
    funext A c
    rcases c with o | ⟨i, E, ℓ⟩ <;> rfl
  rw [he]
  exact h

/-- **The charges of the grouped template**: `e` per direct layer, the charge `c` of the realized
signer on the old ports per signing request. -/
theorem cost_gtemplate (κ : (roundSpec X Z S M P).Port → ℕ) {e c q s : ℕ}
    (he : κ (.inr ()) ≤ e)
    (hc : ∀ m B, IFreeM.IsChargeBound (realizeT v (sg m B)) (portCharge fun i ↦ κ (.inl i)) c)
    {A : QReg} (x : QComp (wspec X Z P) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (gtemplate v sg x) (portCharge κ) (e * q + c * s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b)⟩
  | queryBind A B i E e' k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have h1 : 1 ≤ q := hq.1
      have eq : e * q = e * (q - 1) + e := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨he.trans (by omega), fun b ↦ ?_⟩
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ ?_⟩
      refine (ih b.down (hq.2 b) (hs.2 b)).mono ?_
      change e * (q - 1) + c * s ≤ e * q + c * s - κ (.inr ()) - 0
      omega
    | sign m =>
      rw [gtemplate_queryBind_sign]
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL κ (cost_framed sg v _ E e' (hc m A))) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

end grouped

end leanSphincs.QuantumGame.Qrom.Parallel

end
