module

public import Proof.Quantum.Multi.Award
public import Proof.Quantum.Multi.Serial
public import Proof.Qrpm.Parallel.BackwardFlow
public import Proof.Qrpm.Parallel.Groups

@[expose] public section

/-!
# Tagged compiled layers and the scalar compiled layers

A compiler `c` on the direct registers acts on a tagged program (`Multi.Compile.translate`) as on a
scalar one. A direct layer of width `N` of a multi-user parallel adversary is serialized
(`Multi.callMacro`) and compiled block by block (`compiledMacro`). This module relates the tagged
compiled layer to the scalar compiled layer `Cut.compiledMacro` of the single-user proof, so that
the six-sublayer grouping and the layer state maps of the scalar proof apply unchanged.

* `translate_bind`, `translate_queryBind_direct`: compilation commutes with sequencing and unfolds
  a direct call to its block; `template_bind`: the tagged template commutes with sequencing.
* **No signing request** (`compiledMacro_charge_direct`, `compiledMacro_charge_of_direct`,
  `logSigns_bind_of_signFree`): the tagged compiled layer makes `k * N` direct calls, costs
  nothing for every charge ignoring direct calls, and the tagged log passes through it.
* **Same program on the template** (`template_translate_embed`, `template_compiledMacro`): for
  every vector of signers, the tagged template of the tagged compiled layer is the scalar template
  of the scalar compiled layer, for every scalar signer.
* **Same channel** (`run₂_translate`, `run₂_compiledMacro`): against any target runtime and any
  tagged signer, the tagged compiled layer runs as the scalar compiled layer against the same
  runtime and any scalar signer.
-/

open IPFunctor

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumComp _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open Stopped (Answer framed wires)

variable {I J : Type} {n : ℕ} {R : I → QReg} {R' : J → QReg} {k : ℕ}
  (c : QuantumGame.Compiler R R' k)

/-! ## Compilation and sequencing -/

section translate

variable {A B C : QReg} {α β : Type}

/-- Compilation of a tagged program preserves sequencing. -/
theorem translate_bind (y : QComp (taggedSpec n R) A B α)
    (g : α → QComp (taggedSpec n R) B C β) :
    Compile.translate c (y.bind g) =
      QuantumComp₂.bind (Compile.translate c y) fun a ↦ Compile.translate c (g a) := by
  refine (IFreeM.substitute_bind (Compile.subst c) y _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun p ↦ ?_))
  obtain ⟨h, a⟩ := p
  cases h
  rfl

/-- A compiled direct call is its block, then the compiled continuation. -/
theorem translate_queryBind_direct (i : I) (E : QReg) (ℓ : A ≃ R i × E)
    (g : Unit → QComp (taggedSpec n R) (QReg.of (R i × E)) B α) :
    Compile.translate c (QuantumComp₂.queryBind (spec := taggedSpec n R) (.direct i) E ℓ g) =
      (Compile.block c i E ℓ).bind fun _ ↦ Compile.translate c (g ()) :=
  (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
      obtain ⟨h, ⟨⟩⟩ := l
      subst h
      rfl))

/-- The scalar counterpart of `translate_queryBind_direct`. -/
theorem scalar_translate_queryBind_direct (i : I) (E : QReg) (ℓ : A ≃ R i × E)
    (g : Unit → QComp (QuantumGame.spec R) (QReg.of (R i × E)) B α) :
    c.translate (QuantumComp₂.queryBind (spec := QuantumGame.spec R) (.direct i) E ℓ g) =
      (c.block i E ℓ).bind fun _ ↦ c.translate (g ()) :=
  (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
      obtain ⟨h, ⟨⟩⟩ := l
      subst h
      rfl))

/-- The fixed-register run of a compiled tagged program: the source against the oracle that the
blocks implement. -/
theorem run₂_translate (O : QuantumRuntime (directSpec R')) (sign : Fin n → Req → Resp)
    (x : QComp (taggedSpec n R) A B α) :
    (runtimeOf O sign).run₂ .instruments (Compile.translate c x) =
      (runtimeOf (c.oracle O) sign).run₂ .instruments x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (Compile.run_translate c O sign x)

/-- The scalar counterpart of `run₂_translate`. -/
theorem scalar_run₂_translate (O : QuantumRuntime (directSpec R')) (sign : Req → Resp)
    (x : QComp (QuantumGame.spec R) A B α) :
    (QuantumGame.runtimeOf O sign).run₂ .instruments (c.translate x) =
      (QuantumGame.runtimeOf (c.oracle O) sign).run₂ .instruments x :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (c.run_translate O sign x)

end translate

/-! ## Signing-free prefixes -/

section signFree

variable {A B : QReg}

/-- The tagged log passes through a prefix without signing request. -/
theorem logSigns_bind_of_signFree {X Y W : QReg → Type} (leaf : ∀ u, Y u → Log n → W u)
    {T : J → QReg} (y : QuantumComp LocalSig.instruments.{0} (taggedSpec n T) X A)
    (hy : IFreeM.IsChargeBound y (charge signing) 0)
    (g : ∀ u, X u → QuantumComp LocalSig.instruments.{0} (taggedSpec n T) Y u) (log : Log n) :
    logSigns leaf (y.bind g) log = y.bind fun u z ↦ logSigns leaf (g u z) log := by
  induction y using QuantumComp.inductionOn with
  | pure _ x => rfl
  | primBind _ o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down (hy.2 b))
  | queryBind _ p E ℓ k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases p with
    | sign u m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down (hy.2 b))

end signFree

/-! ## The tagged compiled layer -/

section layer

variable {N : ℕ}

/-- **The tagged compiled layer** of the source layer `i`: its `N` serialized scalar calls, each
replaced by its block. -/
noncomputable def compiledMacro (i : Fin N → I) (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N R i × E) :
    QComp (taggedSpec n R') A (QReg.of (Parallel.reg N R i × E)) Unit :=
  Compile.translate c (callMacro i E e)

theorem compiledMacro_charge_direct (i : Fin N → I) (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N R i × E) :
    IFreeM.IsChargeBound (compiledMacro (n := n) c i E e) (charge direct) (k * N) :=
  isChargeBound_compile_direct c (callMacro_charge_direct i E e)

/-- The signing part of a charge on the target ports, read on the source ports. -/
def signPart (I : Type) (cost : TaggedPort n J → ℕ) : TaggedPort n I → ℕ
  | .direct _ => 0
  | .sign u m => cost (.sign u m)

/-- The tagged compiled layer costs nothing for a charge ignoring direct calls: no total or
per-user signing request. -/
theorem compiledMacro_charge_of_direct (cost : TaggedPort n J → ℕ) (hc : ∀ b, cost (.direct b) = 0)
    (i : Fin N → I) (E : QReg) {A : QReg} (e : A ≃ Parallel.reg N R i × E) :
    IFreeM.IsChargeBound (compiledMacro (n := n) c i E e) (charge cost) 0 :=
  isChargeBound_compile_sign c (signPart I cost) cost hc (fun _ _ ↦ le_rfl)
    (callMacro_charge_of_direct i E e (signPart I cost) fun _ ↦ rfl)

theorem compiledMacro_charge_signing (i : Fin N → I) (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N R i × E) :
    IFreeM.IsChargeBound (compiledMacro (n := n) c i E e) (charge signing) 0 :=
  compiledMacro_charge_of_direct c signing (fun _ ↦ rfl) i E e

/-- The tagged log passes through a tagged compiled layer. -/
theorem logSigns_compiledMacro_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (i : Fin N → I) (E : QReg) {A : QReg} (e : A ≃ Parallel.reg N R i × E)
    (g : ∀ u, QuantumComp₂.Leaf (QReg.of (Parallel.reg N R i × E)) Unit u →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R') X u) (log : Log n) :
    logSigns leaf (QuantumComp.bind (compiledMacro c i E e) g) log =
      QuantumComp.bind (compiledMacro c i E e) fun u z ↦ logSigns leaf (g u z) log :=
  logSigns_bind_of_signFree leaf _ (compiledMacro_charge_signing c i E e) g log

/-- A compiled source layer, followed by its continuation. -/
theorem translate_expand_direct (i : Fin N → I) (E : QReg) {A B : QReg} {α : Type}
    (e : A ≃ Parallel.reg N R i × E)
    (g : Unit → QComp (spec n N R) (QReg.of (Parallel.reg N R i × E)) B α) :
    Compile.translate c (expand
      (QuantumComp₂.queryBind (spec := spec n N R) (.direct i) E e g)) =
      (compiledMacro c i E e).bind fun _ ↦ Compile.translate c (expand (g ())) := by
  rw [expand_queryBind_direct]
  exact translate_bind c _ _

/-- **The same channel as the scalar compiled layer**, against any target runtime, for every
tagged signer and every scalar signer. -/
theorem run₂_compiledMacro (O : QuantumRuntime (directSpec R')) (sign : Fin n → Req → Resp)
    (sign' : Req → Resp) (i : Fin N → I) (E : QReg) {A : QReg} (e : A ≃ Parallel.reg N R i × E) :
    (runtimeOf O sign).run₂ .instruments (compiledMacro c i E e) =
      (QuantumGame.runtimeOf O sign').run₂ .instruments (c.translate (Parallel.callMacro i E e)) :=
  ((run₂_translate c O sign _).trans (run₂_embed (c.oracle O) sign .instruments
      (frameBlock (Parallel.serialPrefix R i N le_rfl) E e))).trans
    ((scalar_run₂_translate c O sign' _).trans (QuantumGame.run₂_embed (c.oracle O) sign'
      .instruments (frameBlock (Parallel.serialPrefix R i N le_rfl) E e))).symm

end layer

/-! ## The tagged template -/

section template

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} (ports : J → SpongePort)
  {A B C : QReg} {α β : Type}

/-- The tagged template commutes with sequencing. -/
theorem template_bind (sg : Fin n → Answer (tmplSpec X Z S D M good))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (g : α → QComp (taggedSpec n (wires ports X Z)) B C β) :
    Keyed.template ports sg (x.bind g) =
      QuantumComp₂.bind (Keyed.template ports sg x) fun a ↦ Keyed.template ports sg (g a) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k' ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down g)
  | queryBind _ _ i E e k' ih =>
    cases i with
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down g)
    | sign u m =>
      change QuantumComp₂.bind (framed (sg u) m E e) (fun r ↦ Keyed.template ports sg ((k' r).bind g)) =
        QuantumComp₂.bind (QuantumComp₂.bind (framed (sg u) m E e) fun r ↦
          Keyed.template ports sg (k' r)) fun a ↦ Keyed.template ports sg (g a)
      exact (congrArg _ (funext fun r ↦ ih r g)).trans (QuantumComp₂.bind_assoc _ _ _).symm

/-- On a program of the direct interface, the tagged template at any signers is the scalar
template at any signer. -/
theorem template_embed (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (sg : Answer (tmplSpec X Z S D M good)) (z : QComp (directSpec (wires ports X Z)) A B α) :
    Keyed.template ports sgs (embed (n := n) z) = Stopped.template ports sg (QuantumGame.embed z) := by
  induction z using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)

variable (c' : QuantumGame.Compiler R (wires ports X Z) k)

/-- **The compiled direct program on the template.** For every vector of signers and every scalar
signer, the tagged template of a compiled program of the direct interface is the scalar template
of its scalar compilation. -/
theorem template_translate_embed (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (sg : Answer (tmplSpec X Z S D M good)) (y : QComp (directSpec R) A B α) :
    Keyed.template ports sgs (Compile.translate c' (embed (n := n) y)) =
      Stopped.template ports sg (c'.translate (QuantumGame.embed y)) := by
  induction y using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down)
  | queryBind _ _ i E e k ih =>
    have hb : Keyed.template ports sgs (Compile.block c' i E e) =
        Stopped.template ports sg (c'.block i E e) :=
      template_embed ports sgs sg (frameBlock (c'.blk i) E e)
    refine (congrArg (Keyed.template ports sgs)
      (translate_queryBind_direct c' i E e fun r ↦ embed (k r))).trans ?_
    refine Eq.trans ?_ (congrArg (Stopped.template ports sg)
      (scalar_translate_queryBind_direct c' i E e fun r ↦ QuantumGame.embed (k r))).symm
    refine (template_bind ports sgs (Compile.block c' i E e) _).trans (Eq.trans ?_
      (Parallel.Qrpm.Round.template_bind ports sg (c'.block i E e) _).symm)
    refine (congrArg (QuantumComp₂.bind · _) hb).trans ?_
    exact congrArg _ (funext fun _ ↦ ih ())

/-- **The tagged compiled layer on the template is the scalar compiled layer**, for every vector
of signers and every scalar signer. -/
theorem template_compiledMacro {N : ℕ} (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (sg : Answer (tmplSpec X Z S D M good)) (i : Fin N → I) (E : QReg)
    (e : A ≃ Parallel.reg N R i × E) :
    Keyed.template ports sgs (compiledMacro c' i E e) =
      Stopped.template ports sg (StaticWave.Cut.compiledMacro ports c' i E e) :=
  template_translate_embed ports c' sgs sg (frameBlock (Parallel.serialPrefix R i N le_rfl) E e)

end template

end leanSphincs.QuantumGame.Multi.Qrpm

end
