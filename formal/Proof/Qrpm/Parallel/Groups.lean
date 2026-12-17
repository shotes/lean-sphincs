module

public import Proof.Qrpm.Parallel.Weights
public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Stopped.TranslateCost
public import Proof.Quantum.StaticWave.StageCost

@[expose] public section

/-!
# The grouped template of a parallel permutation adversary

The scalar template of `Stopped` runs the six-call simulation (`simCompiler π`) of the serial
expansion of a parallel adversary of width `P`: each direct layer becomes the **lane-major** tree
`(simCompiler π).translate (callMacro i E ℓ)` of `6P` sponge calls. The grouped template
`gtemplate v sg blk` keeps every local operation, answers each signing request by the realized
signer on the old ports (`liftL`), and makes each direct layer the **layer-major** block
`blk i E ℓ` over `mixSpec` (six sublayers in the actual schedule).

The two templates are not rewritten into each other. They are paired (`pairs_gtemplate`) as soon
as every block is paired with its lane-major tree: by induction under local operations, signing
requests and direct layers, using `Pairs.bind`. The charges (`cost_gtemplate`) count `e` per
layer for a block of clock at most `e`, and the clock of the signer per request.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel Stopped
open leanSphincs.QuantumGame.Parallel (reg callMacro expand expand_queryBind_direct)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)

/-! ## Compilers and templates commute with sequencing -/

section commute

theorem compiler_translate_bind {I J : Type} {R : I → QReg} {R' : J → QReg} {n : ℕ}
    (c : Compiler R R' n) {A B B' : QReg} {α β : Type}
    (y : QComp (QuantumGame.spec R) A B α) (g : α → QComp (QuantumGame.spec R) B B' β) :
    c.translate (y.bind g) = QuantumComp₂.bind (c.translate y) fun a ↦ c.translate (g a) := by
  refine (IFreeM.substitute_bind c.subst y _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun p ↦ ?_))
  obtain ⟨h, a⟩ := p
  cases h
  rfl

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  (ports : I → SpongePort) (sg : Answer (tmplSpec X Z S D M good))

/-- The scalar template commutes with sequencing. -/
theorem template_bind {A B C : QReg} {α β : Type}
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α)
    (k : α → QComp (QuantumGame.spec (wires ports X Z)) B C β) :
    template ports sg (x.bind k) = QuantumComp₂.bind (template ports sg x) fun a ↦
      template ports sg (k a) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k' ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
  | queryBind _ _ i E e k' ih =>
    cases i with
    | direct i => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down k)
    | sign m =>
      change QuantumComp₂.bind (framed sg m E e) (fun r ↦ template ports sg ((k' r).bind k)) =
        QuantumComp₂.bind (QuantumComp₂.bind (framed sg m E e) fun r ↦ template ports sg (k' r))
          fun a ↦ template ports sg (k a)
      exact (congrArg _ (funext fun r ↦ ih r k)).trans (QuantumComp₂.bind_assoc _ _ _).symm

end commute

/-! ## The grouped template -/

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {P : ℕ} {B : QReg} {α : Type}

/-- The parallel permutation game of width `P`. -/
abbrev pspec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (P : ℕ) :=
  QuantumGame.spec (reg P (rpmReg (X × Z)))

/-- A block over the grouped ports for every direct layer of width `P`. -/
abbrev Blocks (X Z S M : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] (P : ℕ) :=
  ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (_ : A ≃ reg P (rpmReg (X × Z)) i × E),
    QComp (mixSpec X Z S M P) A (QReg.of (reg P (rpmReg (X × Z)) i × E)) Unit

variable (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good)) (blk : Blocks X Z S M P)

/-- The recursion of `gtemplate`. -/
noncomputable def gtemplateAux :
    {A : QReg} → IFreeM (SignTree (pspec X Z P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (mixSpec X Z S M P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ gtemplateAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    QuantumComp₂.bind (blk i E e) fun _ ↦ gtemplateAux (k (ULift.up ()))
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (liftL (t := layerSpec X Z P) (realizeT v (framed sg m E e))) fun r ↦
      gtemplateAux (k (ULift.up r))

/-- **The grouped template**: local operations kept, each signing request answered by the
realized signer on the old ports, each direct layer replaced by its block. -/
noncomputable def gtemplate {A : QReg} (x : QComp (pspec X Z P) A B α) :
    QComp (mixSpec X Z S M P) A B α :=
  gtemplateAux v sg blk x

/-- The scalar side: the realized template of the simulated serial expansion. -/
noncomputable def stemplate (π : Equiv.Perm (X × Z)) {A : QReg} (x : QComp (pspec X Z P) A B α) :
    QComp (recHwSpec X Z S M) A B α :=
  realizeT v (template id sg ((simCompiler π).translate (expand x)))

variable [Nonempty X] [Nonempty Z]

/-- **The grouped template is paired with the scalar template**, as soon as every block is paired
with the simulated serial layer it replaces. -/
theorem pairs_gtemplate (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M)
    (hblk : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      Pairs P m₀ (blk i E ℓ) (realizeT v (template (good := good) id sg
        ((simCompiler π).translate (callMacro i E ℓ)))))
    {A : QReg} (x : QComp (pspec X Z P) A B α) :
    Pairs P m₀ (gtemplate v sg blk x) (stemplate v sg π x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => exact Pairs.pure a
  | primBind A B o k ih => exact Pairs.primBind o ih
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      have h := Pairs.bind (hblk i E e) fun _ ↦ ih ()
      have e1 := (congrArg (simCompiler π).translate (expand_queryBind_direct i E e k)).trans
        (compiler_translate_bind (simCompiler π) (callMacro i E e) fun _ ↦ expand (k ()))
      have e2 : stemplate v sg π (QuantumComp₂.queryBind (.direct i) E e k) =
          QuantumComp₂.bind (realizeT v (template (good := good) id sg
            ((simCompiler π).translate (callMacro i E e)))) fun _ ↦ stemplate v sg π (k ()) :=
        (congrArg (fun y ↦ realizeT v (template id sg y)) e1).trans
          ((congrArg (realizeT v) (template_bind id sg _ _)).trans (realizeT_bind₂ v _ _))
      rw [e2]
      exact h
    | sign m =>
      have h := Pairs.bind (Pairs.liftL (P := P) (m₀ := m₀) (realizeT v (framed sg m E e)))
        fun r ↦ ih r
      have e2 : stemplate v sg π (QuantumComp₂.queryBind (.sign m) E e k) =
          QuantumComp₂.bind (realizeT v (framed sg m E e)) fun r ↦ stemplate v sg π (k r) :=
        realizeT_bind₂ v _ _
      rw [e2]
      exact h

/-! ## Charges -/

/-- A program on the old ports, read on the grouped ports, has the charges of the old ports. -/
theorem isChargeBound_liftL' {s t : QuantumOracleSpec.{0, 0}} {Ω : QReg → Type} {A : QReg}
    (κ : (s.sum t).Port → ℕ) {y : QuantumComp LocalSig.instruments.{0} s Ω A} {n : ℕ}
    (h : IFreeM.IsChargeBound y (portCharge fun i ↦ κ (.inl i)) n) :
    IFreeM.IsChargeBound (liftL (t := t) y) (portCharge κ) n := by
  refine IFreeM.IsChargeBound.mapLens inlLens ?_
  have he : (fun A c ↦ portCharge κ A ((inlLens (L := LocalSig.instruments.{0})
      (s := s) (t := t)).toFunA A c)) = portCharge fun i ↦ κ (.inl i) := by
    funext A c
    rcases c with o | ⟨i, E, ℓ⟩ <;> rfl
  rw [he]
  exact h

/-- **The charges of the grouped template**: `e` per direct layer for blocks of charge `e`, the
charge `c` of the realized signer on the old ports per signing request. -/
theorem cost_gtemplate (κ : (mixSpec X Z S M P).Port → ℕ) {e c q s : ℕ}
    (he : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk i E ℓ) (portCharge κ) e)
    (hc : ∀ m B, IFreeM.IsChargeBound (realizeT v (sg m B)) (portCharge fun i ↦ κ (.inl i)) c)
    {A : QReg} (x : QComp (pspec X Z P) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (gtemplate v sg blk x) (portCharge κ) (e * q + c * s) := by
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
      show IFreeM.IsChargeBound (QuantumComp₂.bind (blk i E e') fun _ ↦ gtemplate v sg blk (k ()))
        _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * (q - 1) + c * s)
        (he i E e') fun _ ↦ ?_) ?_
      · exact ih () (hq.2 (ULift.up ())) (hs.2 (ULift.up ()))
      · have eq : e * q = e * (q - 1) + e := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        omega
    | sign m =>
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      show IFreeM.IsChargeBound (QuantumComp₂.bind (liftL (t := layerSpec X Z P)
        (realizeT v (framed sg m E e'))) fun r ↦ gtemplate v sg blk (k r)) _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL' κ (cost_framed sg v _ E e' (hc m A))) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

/-! ## Layer blocks -/

variable (D good) in
/-- **The requirements on the layer blocks**: every block is paired, at every value and every
signer, with the simulated serial layer it replaces, and makes at most six quantum calls. -/
structure Grouping (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M) (blk : Blocks X Z S M P) :
    Prop where
  pairs : ∀ (v : (s : S) → D s) (sg : Answer (tmplSpec X Z S D M good)) (i : Fin P → Bool)
    (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
    Pairs P m₀ (blk i E ℓ) (realizeT v (template id sg
      ((simCompiler π).translate (callMacro i E ℓ))))
  cost : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
    IFreeM.IsChargeBound (blk i E ℓ) (portCharge (mixClock X Z S M P)) 6

/-! ## Grouped stages -/

section stages

open StaticWave.GraphSigner

variable (P) in
/-- **A grouped witness** for a stage at the values `w`: a grouped program paired with the realized
stage, with at most `n` quantum calls (scalar sponge calls and sublayers) on every path. -/
def Groups (m₀ : Finset S × M) (n : ℕ) (w : (s : S) → D s) {A : QReg}
    (x : QComp (tmplSpec X Z S D M good) A B α) : Prop :=
  ∃ z : QComp (mixSpec X Z S M P) A B α, Pairs P m₀ z (realizeT w x) ∧
    IFreeM.IsChargeBound z (portCharge (mixClock X Z S M P)) n

variable {m₀ : Finset S × M} {w : (s : S) → D s} {A : QReg}

omit [Nonempty X] [Nonempty Z] in
/-- The scalar clock of the old ports. -/
theorem mixClock_inl :
    (fun i ↦ mixClock X Z S M P (.inl i)) =
      fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1 :=
  rfl

/-- A stage without scalar sponge call is grouped by itself. -/
theorem Groups.localStage {x : QComp (tmplSpec X Z S D M good) A B α}
    (h : IFreeM.IsChargeBound (realizeT w x)
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0) :
    Groups P m₀ 0 w x :=
  ⟨liftL (t := layerSpec X Z P) (realizeT w x), Pairs.liftL _,
    isChargeBound_liftL' (mixClock X Z S M P) h⟩

theorem Groups.bind {β : Type} {C : QReg} {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} {q r : ℕ} (hx : Groups P m₀ q w x)
    (hk : ∀ a, Groups P m₀ r w (k a)) : Groups P m₀ (q + r) w (x.bind k) := by
  obtain ⟨z, hz, hc⟩ := hx
  choose ks hks using hk
  refine ⟨z.bind ks, ?_, ?_⟩
  · rw [realizeT_bind₂]
    exact hz.bind fun a ↦ (hks a).1
  · exact FreeM₂.isChargeBound_bind hc fun a ↦ (hks a).2

theorem Groups.mono {x : QComp (tmplSpec X Z S D M good) A B α} {q r : ℕ}
    (h : Groups P m₀ q w x) (hr : q ≤ r) : Groups P m₀ r w x := by
  obtain ⟨z, hz, hc⟩ := h
  exact ⟨z, hz, hc.mono hr⟩

theorem Groups.next {β : Type} (f : Fetch D α)
    {k : α → Stage X Z D M good B β} {q : ℕ} (hk : ∀ a, Groups P m₀ q w (k a)) :
    Groups P m₀ q w (f.next k) := by
  have h : Groups P m₀ 0 w (f.next (QuantumComp₂.pure (spec := tmplSpec X Z S D M good)
      (A := B))) := Groups.localStage (Fetch.cost w _ (fun _ ↦ rfl) f
        (fun _ ↦ IFreeM.isChargeBound_pure _ _))
  exact (Nat.zero_add q) ▸ (h.bind hk)

/-- **The simulated serial adversary is grouped**, with `6` quantum calls per direct layer, as soon
as every layer-major block is paired with its lane-major tree and makes at most six quantum
calls, and the signer makes no scalar sponge call. -/
theorem Groups.logged (π : Equiv.Perm (X × Z))
    (hblk : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      Pairs P m₀ (blk i E ℓ) (realizeT w (template (good := good) id sg
        ((simCompiler π).translate (callMacro i E ℓ)))))
    (hcost : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk i E ℓ) (portCharge (mixClock X Z S M P)) 6)
    (hs : ∀ m B, IFreeM.IsChargeBound (realizeT w (sg m B))
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0)
    {a : Parallel.Adversary P (rpmReg (X × Z))} {q s : ℕ} (ha : Parallel.Bounded a q s)
    (pk : PK) :
    Groups P m₀ (6 * q) w (template id sg
      (QuantumGame.logged ((simCompiler π).compile (Parallel.serial P a) pk))) := by
  have he : QuantumGame.logged ((simCompiler π).compile (Parallel.serial P a) pk) =
      (simCompiler π).translate (expand (QuantumGame.logged (a pk))) :=
    ((simCompiler π).logSigns_translate _ _ []).trans
      (congrArg (simCompiler π).translate (Parallel.logSigns_expand _ (a pk) []))
  refine ⟨gtemplate w sg blk (QuantumGame.logged (a pk)), ?_, ?_⟩
  · rw [he]
    exact pairs_gtemplate w sg blk π m₀ hblk _
  · exact (cost_gtemplate w sg blk (mixClock X Z S M P) (c := 0) hcost hs _
      (charge_logSigns _ [] (ha pk).1) (charge_logSigns _ [] (ha pk).2)).mono (by simp)

end stages

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
