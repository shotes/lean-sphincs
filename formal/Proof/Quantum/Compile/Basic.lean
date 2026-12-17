module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Budget.Game
public import VCVio.Quantum.Comp.Lift
public import VCVio.Quantum.Comp.TotalQueryBound
public import PolyFun.IPFunctor.Free.Bound.Substitution

@[expose] public section

/-!
# Compiling direct oracle calls

A reduction between two games that differ only in their direct oracle ports replaces each direct
call of the source adversary by a fixed program, a *block*, over the target's direct ports, and
keeps every signing request and local operation.

* `embed` reads a program over the direct interface `directSpec R` as a program over the game
  interface `spec R`. It makes no signing request, so the signing log passes through it
  (`logSigns_embed_bind`), and it runs as against the direct oracle alone (`run_embed`).
* `frameBlock` runs a block written on the source port register `C` alone on any register
  `A ≃ C × E`, leaving `E` untouched, and `run₂_frameBlock` computes its channel: the block's
  channel framed by `E`, between the relabellings of an oracle call
  (`QuantumRuntime.queryStep`).
* `Compiler R R' k` gives a block of at most `k` direct calls for each source port. For any target
  oracle `O'`, with any private register, the blocks define the source oracle `c.oracle O'` that
  runs each block against `O'`. The compiled adversary has exactly the law and winning mass of the
  source adversary against that oracle (`Compiler.lawOf_compile`, `Compiler.winOf_compile`), and
  at most `k * q` direct calls and the same signing requests (`Compiler.bounded`). Hence security
  of the target game at `k * q` calls gives security of the source game at `q` calls
  (`Compiler.secure_of_compile`): a source adversary is first stopped at its budgets
  (`Secure.of_bounded`), then compiled.
* Local operations are free: `localPerm σ` applies a permutation of the block register, for
  example a private table simulated by the reduction, at no direct cost. `callBlock i` calls the
  port `i` on its whole register (`run₂_callBlock`).
-/

open IPFunctor
open scoped ENNReal

universe u v w w₁ u₁ v₁

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.QuantumComp

variable {I J : Type}

/-! ## Programs over the direct interface inside the game interface -/

section embed

variable {R : I → QReg} {L : LocalSig.{u, v}} {X : QReg → Type w}

/-- The recursion of `embed`. -/
def embedAux : {A : QReg} → IFreeM (toIPFunctor L (directSpec R)) X A →
    IFreeM (toIPFunctor L (spec R)) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k => .liftBind (Cmd.prim o) fun b ↦ embedAux (k b)
  | _, .liftBind (Cmd.query i E ℓ) k =>
    .liftBind (Cmd.query (Port.direct i) E ℓ) fun b ↦ embedAux (k b)

/-- A program over the direct interface, as a program over the game interface: port `i` becomes
the direct port `i`. -/
def embed {A : QReg} (x : QuantumComp L (directSpec R) X A) : QuantumComp L (spec R) X A :=
  embedAux x

theorem embed_pure {A : QReg} (x : X A) :
    embed (QuantumComp.pure (L := L) (spec := directSpec R) x) = QuantumComp.pure x :=
  rfl

theorem embed_primBind {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L (directSpec R) X (L.next o b)) :
    embed (QuantumComp.primBind o k) =
      QuantumComp.primBind (spec := spec R) o fun b ↦ embed (k b) :=
  rfl

theorem embed_queryBind {A : QReg} (i : I) (E : QReg) (ℓ : A ≃ R i × E)
    (k : Unit → QuantumComp L (directSpec R) X (QReg.of (R i × E))) :
    embed (QuantumComp.queryBind (spec := directSpec R) i E ℓ k) =
      QuantumComp.queryBind (spec := spec R) (Port.direct i) E ℓ fun r ↦ embed (k r) :=
  rfl

/-- An embedded program runs as against the direct oracle: it makes no signing request. -/
theorem run_embed (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) (Iₗ : L.Interp)
    {A : QReg} (x : QuantumComp L (directSpec R) X A) :
    (runtimeOf O sign).run Iₗ (embed x) = O.run Iₗ x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    rw [embed_pure]
    exact (QuantumRuntime.run_pure (runtimeOf O sign) Iₗ y).trans
      (QuantumRuntime.run_pure O Iₗ y).symm
  | primBind _ o k ih =>
    rw [embed_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    rw [embed_queryBind, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)

theorem run₂_embed (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) (Iₗ : L.Interp)
    {A B : QReg} {α : Type w} (x : QuantumComp₂ L (directSpec R) A B α) :
    (runtimeOf O sign).run₂ Iₗ (embed x) = O.run₂ Iₗ x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (run_embed O sign Iₗ x)

/-- The signing log passes through an embedded program unchanged. -/
theorem logSigns_embed_bind {X Y Z : QReg → Type} (leaf : ∀ u, Y u → Log → Z u) {A : QReg}
    (y : QuantumComp LocalSig.instruments.{u} (directSpec R) X A)
    (g : ∀ u, X u → QuantumComp LocalSig.instruments.{u} (spec R) Y u) (log : Log) :
    logSigns leaf ((embed y).bind g) log =
      (embed y).bind fun u z ↦ logSigns leaf (g u z) log := by
  induction y using QuantumComp.inductionOn with
  | pure _ x => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)

/-- An embedded program with at most `n` calls makes at most `n` direct calls. -/
theorem isChargeBound_embed_direct {A : QReg}
    {x : QuantumComp LocalSig.instruments.{u} (directSpec R) X A} {n : ℕ}
    (h : x.IsTotalQueryBound n) : IFreeM.IsChargeBound (embed x) (charge direct) n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih =>
    rw [isTotalQueryBound_primBind_iff] at h
    exact ⟨Nat.zero_le _, fun b ↦ ih b.down (h b.down)⟩
  | queryBind _ i E ℓ k ih =>
    rw [isTotalQueryBound_queryBind_iff] at h
    exact ⟨h.1, fun r ↦ ih r.down (h.2 r.down)⟩

/-- An embedded program makes no signing request. -/
theorem isChargeBound_embed_signing {A : QReg}
    (x : QuantumComp LocalSig.instruments.{u} (directSpec R) X A) (n : ℕ) :
    IFreeM.IsChargeBound (embed x) (charge signing) n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih => exact ⟨Nat.zero_le _, fun b ↦ ih b.down _⟩
  | queryBind _ i E ℓ k ih => exact ⟨Nat.zero_le _, fun r ↦ ih r.down _⟩

end embed

/-! ## Interpreted local operations as instruments -/

section interp

variable {s : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} {X : QReg → Type w}

/-- The recursion of `ofInterp`. -/
def ofInterpAux (Iₗ : L.Interp) : {A : QReg} → IFreeM (toIPFunctor L s) X A →
    IFreeM (toIPFunctor LocalSig.instruments.{v} s) X A
  | _, .pure x => .pure x
  | _, .liftBind (Cmd.prim o) k =>
    .liftBind (Cmd.prim (L := LocalSig.instruments.{v}) ⟨L.Outcome o, L.next o, Iₗ o⟩)
      fun b ↦ ofInterpAux Iₗ (k b)
  | _, .liftBind (Cmd.query i E ℓ) k =>
    .liftBind (Cmd.query i E ℓ) fun b ↦ ofInterpAux Iₗ (k b)

/-- Replace each local operation by the instrument that interprets it. -/
def ofInterp (Iₗ : L.Interp) {A : QReg} (x : QuantumComp L s X A) :
    QuantumComp LocalSig.instruments.{v} s X A :=
  ofInterpAux Iₗ x

theorem ofInterp_pure (Iₗ : L.Interp) {A : QReg} (x : X A) :
    ofInterp Iₗ (QuantumComp.pure (L := L) (spec := s) x) = QuantumComp.pure x :=
  rfl

theorem ofInterp_primBind (Iₗ : L.Interp) {A : QReg} (o : L.Op A)
    (k : (b : L.Outcome o) → QuantumComp L s X (L.next o b)) :
    ofInterp Iₗ (QuantumComp.primBind o k) =
      QuantumComp.primBind (L := LocalSig.instruments.{v})
        (⟨L.Outcome o, L.next o, Iₗ o⟩ : LocalSig.InstrumentOp A) fun b ↦ ofInterp Iₗ (k b) :=
  rfl

theorem ofInterp_queryBind (Iₗ : L.Interp) {A : QReg} (i : s.Port) (E : QReg)
    (ℓ : A ≃ s.In i × E) (k : s.Result i → QuantumComp L s X (QReg.of (s.Out i × E))) :
    ofInterp Iₗ (QuantumComp.queryBind i E ℓ k) =
      QuantumComp.queryBind (L := LocalSig.instruments.{v}) i E ℓ fun r ↦ ofInterp Iₗ (k r) :=
  rfl

theorem run_ofInterp (Rt : QuantumRuntime s) (Iₗ : L.Interp) {A : QReg}
    (x : QuantumComp L s X A) :
    Rt.run LocalSig.Interp.instruments (ofInterp Iₗ x) = Rt.run Iₗ x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    rw [ofInterp_pure]
    exact (QuantumRuntime.run_pure Rt _ y).trans (QuantumRuntime.run_pure Rt Iₗ y).symm
  | primBind _ o k ih =>
    rw [ofInterp_primBind, QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ i E ℓ k ih =>
    rw [ofInterp_queryBind, QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)

theorem isTotalQueryBound_ofInterp (Iₗ : L.Interp) {A : QReg} {x : QuantumComp L s X A}
    {n : ℕ} (h : x.IsTotalQueryBound n) : (ofInterp Iₗ x).IsTotalQueryBound n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => exact isTotalQueryBound_pure _ _
  | primBind _ o k ih =>
    rw [isTotalQueryBound_primBind_iff] at h
    rw [ofInterp_primBind, isTotalQueryBound_primBind_iff]
    exact fun b ↦ ih b (h b)
  | queryBind _ i E ℓ k ih =>
    rw [isTotalQueryBound_queryBind_iff] at h
    rw [ofInterp_queryBind, isTotalQueryBound_queryBind_iff]
    exact ⟨h.1, fun r ↦ ih r (h.2 r)⟩

end interp

/-! ## Runs whose leaves all lie on one register -/

section run

variable {s : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}}

/-- A step whose outcomes are the leaves on `B` is its restriction to their values. -/
theorem bind_leafEquiv {N : Type*} [Fintype N] {B : QReg} {α : Type w}
    {O : (Σ u, QuantumComp₂.Leaf B α u) → Type*} [∀ p, Fintype (O p)] {κ : Type*}
    {G : κ → Type*} [∀ c, Fintype (G c)] (d : DSubInstrument N (Σ u, QuantumComp₂.Leaf B α u) O)
    (k : ∀ p, DSubInstrument (O p) κ G) :
    d.bind k = (d.comap (QuantumComp₂.leafEquiv B α)
      (QuantumComp₂.leafEquiv B α).injective).bind fun a ↦ k (QuantumComp₂.leafEquiv B α a) :=
  DSubInstrument.ext (funext fun c ↦ LinearMap.ext fun ρ ↦ by
    rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply,
      ← (QuantumComp₂.leafEquiv B α).tsum_eq]
    rfl)

/-- Returning the leaf of a value and restricting to the leaves returns the value. -/
theorem comap_bind_ret {N : Type*} [Fintype N] {B D : QReg} {α : Type w}
    (q : SubInstrument N (B × D) α) :
    (DSubInstrument.bind q fun a ↦
        DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf B α u ↦ p.1 × D) ⟨B, rfl, a⟩).comap
      (QuantumComp₂.leafEquiv B α) (QuantumComp₂.leafEquiv B α).injective = q := by
  refine DSubInstrument.ext (funext fun a' ↦ LinearMap.ext fun ρ ↦ ?_)
  rw [DSubInstrument.branch_comap, DSubInstrument.branch_bind_apply, tsum_eq_single a']
  · change (DSubInstrument.ret (fun p : Σ u, QuantumComp₂.Leaf B α u ↦ p.1 × D)
      ⟨B, rfl, a'⟩).branch ⟨B, rfl, a'⟩ (q.branch a' ρ) = _
    rw [DSubInstrument.branch_ret_self]
    rfl
  · intro a h
    have hne : QuantumComp₂.leafEquiv B α a' ≠ (⟨B, rfl, a⟩ : Σ u, QuantumComp₂.Leaf B α u) :=
      fun e ↦ h ((QuantumComp₂.leafEquiv B α).injective e).symm
    rw [DSubInstrument.branch_ret_of_ne _ hne, LinearMap.zero_apply]

/-- Running a fixed-register program and then a continuation on its leaves. -/
theorem run_bind_leaf (Rt : QuantumRuntime s) (Iₗ : L.Interp) {A B : QReg} {α : Type w}
    {Y : QReg → Type w₁} (x : QuantumComp₂ L s A B α)
    (f : ∀ u, QuantumComp₂.Leaf B α u → QuantumComp L s Y u) :
    Rt.run Iₗ (QuantumComp.bind x f) =
      DSubInstrument.bind (Rt.run₂ Iₗ x) fun a ↦ Rt.run Iₗ (f B ⟨rfl, a⟩) :=
  (Rt.run_bind Iₗ x f).trans (bind_leafEquiv _ _)

/-- Running one local instrument. -/
theorem run_act (Rt : QuantumRuntime s) {A B : QReg} {α : Type w}
    (p : SubInstrument A B α) :
    Rt.run LocalSig.Interp.instruments (QComp.act (spec := s) p) =
      DSubInstrument.bind (DSubInstrument.frame p Rt.D) fun a ↦
        DSubInstrument.ret (fun q : Σ u, QuantumComp₂.Leaf B α u ↦ q.1 × Rt.D) ⟨B, rfl, a⟩ :=
  rfl

/-- A local instrument makes no call. -/
theorem isTotalQueryBound_act {A B : QReg} {α : Type w} (p : SubInstrument A B α) :
    QuantumComp.IsTotalQueryBound (QComp.act (spec := s) p) 0 :=
  ⟨Nat.zero_le _, fun _ ↦ trivial⟩

end run

/-! ## Blocks on a port register, framed by the rest of the register -/

section frame

variable {s : QuantumOracleSpec.{u₁, v₁}}

/-- Transport a factorization along an equality of registers. -/
def viewAt {v reg C E : QReg} (view : v ≃ reg × E) (h : reg = C) : v ≃ C × E :=
  h ▸ view

/-- Run `blk` on the factor `C` of `A ≃ C × E`, and end on the register `C × E`. -/
noncomputable def frameBlock {C A : QReg} (blk : QComp s C C Unit) (E : QReg) (ℓ : A ≃ C × E) :
    QComp s A (QReg.of (C × E)) Unit :=
  QuantumComp.bind (ofInterp LocalSig.Interp.instruments.framed (liftAux E blk A ℓ))
    fun _ l ↦ QComp.act (SubInstrument.relabel (viewAt l.view l.leaf.1))

/-- Framing preserves the number of calls. -/
theorem isTotalQueryBound_frameBlock {C A : QReg} {blk : QComp s C C Unit} {n : ℕ}
    (h : QuantumComp.IsTotalQueryBound blk n) (E : QReg) (ℓ : A ≃ C × E) :
    QuantumComp.IsTotalQueryBound (frameBlock blk E ℓ) n := by
  have hl : QuantumComp.IsTotalQueryBound (liftAux E blk A ℓ) n := by
    refine (IFreeM.isChargeBound_traverse_iff (liftTraversal E) _ ?_ ?_ ?_ ℓ blk n).2 h
    · intro A M e a; cases a <;> exact Function.surjective_id
    · intro A M e a; cases a <;> rfl
    · intro A M e y; trivial
  exact (IsTotalQueryBound.bind (isTotalQueryBound_ofInterp _ hl) fun _ _ ↦
    isTotalQueryBound_act _).mono (Nat.add_zero n).le

/-- The output relabelling of a framed block on its leaf. -/
noncomputable def leafOut (D : QReg) {C : QReg} (E : QReg) :
    (p : Σ u, QuantumComp₂.Leaf C Unit u) →
      DSubInstrument ((p.1 × D) × E) (Σ u, QuantumComp₂.Leaf (QReg.of (C × E)) Unit u)
        fun q ↦ q.1 × D
  | ⟨_, rfl, a⟩ =>
    DSubInstrument.bind (SubInstrument.relabel (QuantumRuntime.queryEquivOut C D E)) fun _ ↦
      DSubInstrument.ret (fun q : Σ u, QuantumComp₂.Leaf (QReg.of (C × E)) Unit u ↦ q.1 × D)
        ⟨_, rfl, a⟩

/-- **The channel of a framed block**: the block's channel framed by `E`, between the
relabellings of an oracle call. -/
theorem run₂_frameBlock (Rt : QuantumRuntime s) {C A : QReg} (blk : QComp s C C Unit)
    (E : QReg) (ℓ : A ≃ C × E) :
    Rt.run₂ .instruments (frameBlock blk E ℓ) =
      (SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ Rt.D)).bind fun _ ↦
        ((Rt.run₂ .instruments blk).frame E).bind fun r ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut C Rt.D E)).bind fun _ ↦
            SubInstrument.pure r := by
  have hA : Rt.run .instruments (frameBlock blk E ℓ) =
      DSubInstrument.bind (Rt.run LocalSig.Interp.instruments.framed (liftAux E blk A ℓ))
        fun q ↦ Rt.run .instruments (QComp.act (spec := s)
          (SubInstrument.relabel (viewAt q.2.view q.2.leaf.1))) :=
    (Rt.run_bind _ _ _).trans (congrArg (fun d ↦ DSubInstrument.bind d _) (run_ofInterp _ _ _))
  have hB : ∀ q : Σ v, LiftLeaf (QuantumComp₂.Leaf C Unit) E v,
      Rt.run .instruments (QComp.act (spec := s)
          (SubInstrument.relabel (viewAt q.2.view q.2.leaf.1))) =
        DSubInstrument.bind (SubInstrument.relabel (QuantumRuntime.liftEquiv q.2.view Rt.D))
          fun _ ↦ leafOut Rt.D E ⟨q.2.reg, q.2.leaf⟩ := by
    rintro ⟨v, reg, view, h, a⟩
    subst h
    rw [run_act]
    refine DSubInstrument.ext (funext fun c ↦ LinearMap.ext fun ρ ↦ ?_)
    rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit, leafOut,
      DSubInstrument.branch_bind_unit, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    congr 1
    ext x y
    rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply,
      SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
      SubInstrument.relabel_branch_apply]
    rfl
  have hC : Rt.run .instruments (frameBlock blk E ℓ) =
      DSubInstrument.bind
        (Rt.unlift (Rt.run LocalSig.Interp.instruments.framed (liftAux E blk A ℓ)))
        (leafOut Rt.D E) := by
    refine hA.trans ?_
    rw [funext hB, QuantumRuntime.unlift, DSubInstrument.bind_assoc]
    refine congrArg (DSubInstrument.bind _) (funext fun q ↦ ?_)
    rw [DSubInstrument.bind_assoc]
    simp only [DSubInstrument.ret_bind]
  have hD : Rt.run .instruments (frameBlock blk E ℓ) =
      DSubInstrument.bind
        ((SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ Rt.D)).bind fun _ ↦
          ((Rt.run₂ .instruments blk).frame E).bind fun r ↦
            (SubInstrument.relabel (QuantumRuntime.queryEquivOut C Rt.D E)).bind fun _ ↦
              SubInstrument.pure r)
        fun a ↦ DSubInstrument.ret
          (fun p : Σ u, QuantumComp₂.Leaf (QReg.of (C × E)) Unit u ↦ p.1 × Rt.D)
          ⟨QReg.of (C × E), rfl, a⟩ := by
    have hE : DSubInstrument.bind (DSubInstrument.frame (Rt.run .instruments blk) E)
        (leafOut Rt.D E) =
          DSubInstrument.bind (DSubInstrument.frame (Rt.run₂ .instruments blk) E)
            fun a ↦ leafOut Rt.D E ⟨C, rfl, a⟩ :=
      bind_leafEquiv _ _
    have hU := Rt.unlift_run_liftAux LocalSig.Interp.instruments E blk ℓ
    rw [hC, hU, DSubInstrument.bind_assoc]
    simp only [hE, leafOut, SubInstrument.bind, SubInstrument.pure, DSubInstrument.bind_assoc,
      DSubInstrument.ret_bind]
  change (Rt.run .instruments (frameBlock blk E ℓ)).comap
    (QuantumComp₂.leafEquiv (QReg.of (C × E)) Unit)
    (QuantumComp₂.leafEquiv (QReg.of (C × E)) Unit).injective = _
  rw [hD]
  exact comap_bind_ret _

end frame

/-! ## Blocks and compilers -/

/-- A sign-free program over the direct ports of `R'`, on the register `C`. -/
abbrev Block (R' : J → QReg) (C : QReg) := QComp (directSpec R') C C Unit

section blocks

variable {R : I → QReg}

/-- Call port `i` on its whole register. -/
noncomputable def callBlock (i : I) : Block R (R i) :=
  (QuantumComp₂.query (spec := directSpec R) i U (Equiv.prodPUnit (R i)).symm).bind fun _ ↦
    QComp.act (SubInstrument.relabel (Equiv.prodPUnit (R i)))

theorem run₂_callBlock (O : QuantumRuntime (directSpec R)) (i : I) :
    O.run₂ .instruments (callBlock i) = O.step i := by
  rw [callBlock, QuantumRuntime.run₂_query_bind]
  simp only [QuantumRuntime.run₂_act, SubInstrument.bind_pure, SubInstrument.frame_relabel]
  refine DSubInstrument.ext (funext fun u ↦ LinearMap.ext fun ρ ↦ ?_)
  rw [DSubInstrument.branch_bind_unit, LinearMap.comp_apply, QuantumRuntime.queryStep_branch_apply,
    SubInstrument.relabel_branch_apply, SubInstrument.relabel_branch_apply,
    DSubInstrument.branch_frame_apply, SubInstrument.relabel_branch_apply]
  ext x y
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, MatrixMap.amplify_apply]
  rfl

theorem isTotalQueryBound_callBlock (i : I) :
    QuantumComp.IsTotalQueryBound (callBlock (R := R) i) 1 :=
  ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ trivial⟩⟩

/-- Permute the basis of the block register locally, without a call. -/
noncomputable def localPerm {C : QReg} (σ : Equiv.Perm C) : Block R C :=
  QComp.act (SubInstrument.relabel σ)

theorem run₂_localPerm (O : QuantumRuntime (directSpec R)) {C : QReg} (σ : Equiv.Perm C) :
    O.run₂ .instruments (localPerm (R := R) σ) = (SubInstrument.relabel σ).frame O.D := by
  rw [localPerm, QuantumRuntime.run₂_act]
  exact SubInstrument.bind_pure _

theorem isTotalQueryBound_localPerm {C : QReg} (σ : Equiv.Perm C) :
    QuantumComp.IsTotalQueryBound (localPerm (R := R) σ) 0 :=
  isTotalQueryBound_act _

end blocks

/-- A block of at most `k` calls to the direct ports of `R'` for each direct port of `R`. -/
structure Compiler (R : I → QReg) (R' : J → QReg) (k : ℕ) where
  /-- The block that replaces a call of port `i`, on that port's register. -/
  blk : ∀ i, Block R' (R i)
  /-- Every block makes at most `k` calls. -/
  cost : ∀ i, QuantumComp.IsTotalQueryBound (blk i) k

namespace Compiler

variable {R : I → QReg} {R' : J → QReg} {k : ℕ} (c : Compiler R R' k)

/-- The source oracle that the blocks implement against the target oracle `O`: the same private
register, and each port runs its block. -/
noncomputable def oracle (O : QuantumRuntime (directSpec R')) : QuantumRuntime (directSpec R) where
  D := O.D
  init := O.init
  step i := O.run₂ .instruments (c.blk i)

/-- The block of port `i`, on the factor `R i` of the register, as a game program. -/
noncomputable def block (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E) :
    QComp (spec R') A (QReg.of (R i × E)) Unit :=
  embed (frameBlock (c.blk i) E ℓ)

/-- The program that replaces a direct call. -/
noncomputable def tree (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E) :
    QuantumComp LocalSig.instruments.{0} (spec R')
      (fun t ↦ {_b : ULift.{0} Unit // QReg.of (R i × E) = t}) A :=
  QuantumComp.bind (c.block i E ℓ) fun _ l ↦ QuantumComp.pure ⟨⟨()⟩, l.1.symm⟩

/-- The program that replaces each command: itself, except for direct calls. -/
noncomputable def substCmd : (A : QReg) → (a : Cmd LocalSig.instruments.{0} (spec R) A) →
    QuantumComp LocalSig.instruments.{0} (spec R') (fun t ↦ {b : a.Resp // a.next b = t}) A
  | _, Cmd.prim o => QuantumComp.primBind o fun b ↦ QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, Cmd.query (Port.sign m) E ℓ =>
    QuantumComp.queryBind (spec := spec R') (Port.sign m) E ℓ fun b ↦ QuantumComp.pure ⟨⟨b⟩, rfl⟩
  | _, Cmd.query (Port.direct i) E ℓ => c.tree i E ℓ

/-- `substCmd` as a command substitution. -/
noncomputable def subst : CommandSubstitution (toIPFunctor LocalSig.instruments.{0} (spec R))
    (toIPFunctor LocalSig.instruments.{0} (spec R')) :=
  c.substCmd

/-- Replace every direct call of a program by its block. -/
noncomputable def translate {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (spec R) X A) :
    QuantumComp LocalSig.instruments.{0} (spec R') X A :=
  IFreeM.substitute c.subst x

/-- The compiled adversary. -/
noncomputable def compile (a : Adversary R) : Adversary R' :=
  fun pk ↦ c.translate (a pk)

/-- Running the program that replaces a direct call, then a continuation. -/
theorem run_tree_bind (O : QuantumRuntime (directSpec R')) (sign : Req → Resp) {X : QReg → Type}
    (i : I) {A : QReg} (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (spec R') X t) :
    (runtimeOf O sign).run .instruments (QuantumComp.bind (c.tree i E ℓ) g) =
      DSubInstrument.bind ((c.oracle O).queryStep i E ℓ) fun _ ↦
        (runtimeOf O sign).run .instruments (g _ ⟨⟨()⟩, rfl⟩) := by
  have e : QuantumComp.bind (c.tree i E ℓ) g =
      QuantumComp.bind (c.block i E ℓ) fun t l ↦ g t ⟨⟨()⟩, l.1.symm⟩ :=
    QuantumComp.bind_assoc _ _ _
  rw [e]
  refine (run_bind_leaf _ _ _ _).trans (congrArg (fun d ↦ DSubInstrument.bind d _) ?_)
  exact (run₂_embed O sign _ _).trans (run₂_frameBlock O (c.blk i) E ℓ)

/-- **Exact compilation.** Against any target oracle and signer, a compiled program runs as the
source program against the oracle that its blocks implement. -/
theorem run_translate (O : QuantumRuntime (directSpec R')) (sign : Req → Resp)
    {X : QReg → Type} {A : QReg} (x : QuantumComp LocalSig.instruments.{0} (spec R) X A) :
    (runtimeOf O sign).run .instruments (c.translate x) =
      (runtimeOf (c.oracle O) sign).run .instruments x := by
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    exact (QuantumRuntime.run_pure (runtimeOf O sign) _ y).trans
      (QuantumRuntime.run_pure (runtimeOf (c.oracle O) sign) _ y).symm
  | primBind _ o k ih =>
    change (runtimeOf O sign).run .instruments
      (QuantumComp.primBind o fun b ↦ c.translate (k b)) = _
    rw [QuantumRuntime.run_primBind, QuantumRuntime.run_primBind]
    exact congrArg (DSubInstrument.bind _) (funext ih)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign m =>
      change (runtimeOf O sign).run .instruments
        (QuantumComp.queryBind (spec := spec R') (Port.sign m) E ℓ fun b ↦ c.translate (k b)) = _
      rw [QuantumRuntime.run_queryBind, QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext ih)
    | direct i =>
      refine (c.run_tree_bind O sign i E ℓ _).trans ?_
      rw [QuantumRuntime.run_queryBind]
      exact congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih ())

/-- The program that replaces a direct call makes no signing request. -/
theorem logSigns_tree_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) (i : I) {A : QReg}
    (E : QReg) (ℓ : A ≃ R i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (spec R') X t) (log : Log) :
    logSigns leaf (QuantumComp.bind (c.tree i E ℓ) g) log =
      QuantumComp.bind (c.tree i E ℓ) fun t z ↦ logSigns leaf (g t z) log := by
  have e : ∀ {Z : QReg → Type} (g' : ∀ t, {_b : ULift.{0} Unit // QReg.of (R i × E) = t} →
      QuantumComp LocalSig.instruments.{0} (spec R') Z t),
      QuantumComp.bind (c.tree i E ℓ) g' =
        QuantumComp.bind (c.block i E ℓ) fun t l ↦ g' t ⟨⟨()⟩, l.1.symm⟩ :=
    fun _ ↦ QuantumComp.bind_assoc _ _ _
  rw [e]
  exact (logSigns_embed_bind leaf (frameBlock (c.blk i) E ℓ) _ log).trans
    (e fun t z ↦ logSigns leaf (g t z) log).symm

/-- Compilation commutes with logging the signing requests. -/
theorem logSigns_translate {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (spec R) X A) (log : Log) :
    logSigns leaf (c.translate x) log = c.translate (logSigns leaf x log) := by
  induction x using QuantumComp.inductionOn generalizing log with
  | pure _ y => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign m => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down _)
    | direct i =>
      refine (c.logSigns_tree_bind leaf i E ℓ _ log).trans
        (congrArg (QuantumComp.bind _) (funext fun t ↦ funext fun z ↦ ?_))
      obtain ⟨b, h⟩ := z
      subst h
      exact ih b.down log

theorem lawOf_compile (O : QuantumRuntime (directSpec R')) (h : Honest) (a : Adversary R) :
    lawOf O h (c.compile a) = lawOf (c.oracle O) h a := by
  have e : logged (c.compile a h.pk) = c.translate (logged (a h.pk)) :=
    c.logSigns_translate _ (a h.pk) []
  have hr : (runtimeOf O h.sign).run₂ .instruments (logged (c.compile a h.pk)) =
      (runtimeOf (c.oracle O) h.sign).run₂ .instruments (logged (a h.pk)) :=
    (congrArg (fun x ↦ (runtimeOf O h.sign).run₂ .instruments x) e).trans
      (congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv U (F × Log)).injective)
        (c.run_translate O h.sign (logged (a h.pk))))
  let _ : MeasurableSpace Output := ⊤
  exact congrArg (fun p ↦ DSubInstrument.outcomeMeasure p ((SubState.basis ()).prod O.init)) hr

theorem winOf_compile (O : QuantumRuntime (directSpec R')) (h : Honest) (a : Adversary R) :
    winOf O h (c.compile a) = winOf (c.oracle O) h a := by
  rw [winOf, winOf, lawOf_compile]

/-- The compiled adversary makes at most `k` direct calls per source call, and the same signing
requests. -/
theorem bounded {a : Adversary R} {q s : ℕ} (h : Bounded a q s) :
    Bounded (c.compile a) (k * q) s := fun pk ↦
  ⟨IFreeM.IsChargeBound.substitute_mul c.subst k (fun A a ↦ by
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact (IFreeM.isChargeBound_bind
          (isChargeBound_embed_direct (isTotalQueryBound_frameBlock (c.cost i) E ℓ))
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by simp [charge, direct])
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩) (h pk).1,
    IFreeM.IsChargeBound.substitute c.subst (fun A a ↦ by
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact IFreeM.isChargeBound_bind (n₂ := 0)
          (isChargeBound_embed_signing (frameBlock (c.blk i) E ℓ) 0)
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0
      · exact ⟨le_rfl, fun _ ↦ trivial⟩) (h pk).2⟩

theorem oracle_unitary {act : Action R} {act' : Action R'}
    (h : ∀ i, (unitaryOracle act').run₂ .instruments (c.blk i) = (unitaryOracle act).step i) :
    c.oracle (unitaryOracle act') = unitaryOracle act := by
  change QuantumRuntime.mk U (SubState.basis ()) _ = QuantumRuntime.mk U (SubState.basis ()) _
  exact congrArg _ (funext h)

theorem win_compile {act : Action R} {act' : Action R'}
    (hc : ∀ i, (unitaryOracle act').run₂ .instruments (c.blk i) = (unitaryOracle act).step i)
    (h : Honest) (a : Adversary R) : win act' h (c.compile a) = win act h a := by
  change winOf _ h _ = winOf _ h _
  rw [c.winOf_compile, c.oracle_unitary hc]

/-- Compilation after sampling the target oracle. -/
theorem sampledWin_compile {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R')) (h : Ω → Honest) (a : Adversary R) :
    sampledWin μ O h (c.compile a) = sampledWin μ (fun ω ↦ c.oracle (O ω)) h a :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (c.winOf_compile (O ω) (h ω) a)

/-- **The generic reduction.** Security against the target oracles with `k * q` direct calls
gives security against the oracles that the blocks implement with `q` direct calls, with the same
signing limit. -/
theorem secure_of_compile {Ω : Type} {μ : Distribution Ω}
    {O' : Ω → QuantumRuntime (directSpec R')} {O : Ω → QuantumRuntime (directSpec R)}
    {h : Ω → Honest} {limit : ℕ} {bound : ℕ → ℝ≥0∞} (hs : Secure μ O' h limit bound)
    (hO : ∀ ω, c.oracle (O' ω) = O ω) : Secure μ O h limit fun q ↦ bound (k * q) :=
  Secure.of_bounded fun q a ha ↦ by
    have hb := hs.apply_bounded (k * q) (c.compile a) (c.bounded ha)
    rwa [c.sampledWin_compile, show (fun ω ↦ c.oracle (O' ω)) = O from funext hO] at hb

end Compiler

end leanSphincs.QuantumGame
