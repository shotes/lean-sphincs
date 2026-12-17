module

public import Proof.Qrpm.Multi.Macro
public import Proof.Qrpm.Multi.Simulate
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-!
# The grouped template of a multi-user parallel permutation adversary

The tagged scalar template `Keyed.template id sgs` runs the six-call simulation of the serial
expansion of a multi-user parallel adversary of width `P`: each direct layer becomes the
**lane-major** tree `simMacro π i E ℓ` of `6P` sponge calls and each tagged signing request
`(u, m)` the framed signer `sgs u` of user `u`. The grouped template `gtemplate v sgs blk` keeps
every local operation, answers each tagged signing request `(u, m)` by the realized signer of user
`u` on the old ports (`liftL`), and makes each direct layer the **layer-major** block `blk i E ℓ`
over `mixSpec` (six synchronized sublayers). No scalar encoding of users: the user is the tag of
the port, and the same block serves every user.

* `pairs_gtemplate`: the two templates are paired as soon as every block is paired with the
  tagged lane-major layer it replaces, by induction under local operations, tagged signing
  requests and direct layers (`Pairs.bind`).
* `cost_gtemplate`: `e` per direct layer for blocks of clock `e`, the clock `c` of the realized
  signer of any user per signing request.
* `groups_logged`: for blocks satisfying the scalar `Round.Grouping` (for example
  `Schedule.layerBlock`), the tagged template of the logged simulated serial adversary is grouped
  with `6 q` quantum calls for `q` layers, as soon as no signer makes a scalar sponge call.
-/

open IPFunctor

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open _root_.Quantum.Parallel (liftL)
open Stopped (Answer framed cost_framed)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel.Qrpm.Round (mixSpec layerSpec Pairs Grouping Blocks Groups
  mixClock isChargeBound_liftL')
open leanSphincs.QuantumGame.Parallel (reg)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {n P : ℕ} {B : QReg} {α : Type}

/-- The multi-user parallel permutation game of width `P`. -/
abbrev pspec (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] (n P : ℕ) :=
  Multi.spec n P (rpmReg (X × Z))

variable (v : (s : S) → D s) (sgs : Fin n → Answer (tmplSpec X Z S D M good))
  (blk : Blocks X Z S M P)

/-- The recursion of `gtemplate`. -/
noncomputable def gtemplateAux :
    {A : QReg} → IFreeM (SignTree (pspec X Z n P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (mixSpec X Z S M P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ gtemplateAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    QuantumComp₂.bind (blk i E e) fun _ ↦ gtemplateAux (k (ULift.up ()))
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (liftL (t := layerSpec X Z P) (realizeT v (framed (sgs u) m E e))) fun r ↦
      gtemplateAux (k (ULift.up r))

/-- **The grouped template**: local operations kept, each tagged signing request `(u, m)`
answered by the realized signer of user `u` on the old ports, each direct layer replaced by its
block. -/
noncomputable def gtemplate {A : QReg} (x : QComp (pspec X Z n P) A B α) :
    QComp (mixSpec X Z S M P) A B α :=
  gtemplateAux v sgs blk x

/-- The scalar side: the realized tagged template of the simulated serial expansion. -/
noncomputable def stemplate (π : Equiv.Perm (X × Z)) {A : QReg} (x : QComp (pspec X Z n P) A B α) :
    QComp (recHwSpec X Z S M) A B α :=
  realizeT v (Keyed.template id sgs (Compile.translate (simCompiler π) (expand x)))

variable [Nonempty X] [Nonempty Z]

/-- **The grouped template is paired with the tagged scalar template**, as soon as every block
is paired with the tagged lane-major layer it replaces. -/
theorem pairs_gtemplate (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M)
    (hblk : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      Pairs P m₀ (blk i E ℓ) (realizeT v (Keyed.template id sgs (simMacro π i E ℓ))))
    {A : QReg} (x : QComp (pspec X Z n P) A B α) :
    Pairs P m₀ (gtemplate v sgs blk x) (stemplate v sgs π x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => exact Pairs.pure a
  | primBind A B o k ih => exact Pairs.primBind o ih
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      have h := Pairs.bind (hblk i E e) fun _ ↦ ih ()
      have e2 : stemplate v sgs π (QuantumComp₂.queryBind (.direct i) E e k) =
          QuantumComp₂.bind (realizeT v (Keyed.template id sgs (simMacro π i E e))) fun _ ↦
            stemplate v sgs π (k ()) :=
        (congrArg (fun y ↦ realizeT v (Keyed.template id sgs y))
          (translate_expand_direct (simCompiler π) i E e k)).trans
          ((congrArg (realizeT v) (template_bind id sgs _ _)).trans (realizeT_bind₂ v _ _))
      rw [e2]
      exact h
    | sign u m =>
      have h := Pairs.bind (Pairs.liftL (P := P) (m₀ := m₀) (realizeT v (framed (sgs u) m E e)))
        fun r ↦ ih r
      have e2 : stemplate v sgs π (QuantumComp₂.queryBind (.sign u m) E e k) =
          QuantumComp₂.bind (realizeT v (framed (sgs u) m E e)) fun r ↦ stemplate v sgs π (k r) :=
        realizeT_bind₂ v _ _
      rw [e2]
      exact h

omit [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z] in
/-- **The charges of the grouped template**: `e` per direct layer for blocks of charge `e`, the
charge `c` of the realized signer of any user on the old ports per signing request. -/
theorem cost_gtemplate (κ : (mixSpec X Z S M P).Port → ℕ) {e c q s : ℕ}
    (he : ∀ (i : Fin P → Bool) (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) i × E),
      IFreeM.IsChargeBound (blk i E ℓ) (portCharge κ) e)
    (hc : ∀ u m B, IFreeM.IsChargeBound (realizeT v (sgs u m B)) (portCharge fun i ↦ κ (.inl i)) c)
    {A : QReg} (x : QComp (pspec X Z n P) A B α) (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s) :
    IFreeM.IsChargeBound (gtemplate v sgs blk x) (portCharge κ) (e * q + c * s) := by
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
      show IFreeM.IsChargeBound (QuantumComp₂.bind (blk i E e') fun _ ↦ gtemplate v sgs blk (k ()))
        _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * (q - 1) + c * s)
        (he i E e') fun _ ↦ ?_) ?_
      · exact ih () (hq.2 (ULift.up ())) (hs.2 (ULift.up ()))
      · have eq : e * q = e * (q - 1) + e := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
        omega
    | sign u m =>
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      show IFreeM.IsChargeBound (QuantumComp₂.bind (liftL (t := layerSpec X Z P)
        (realizeT v (framed (sgs u) m E e'))) fun r ↦ gtemplate v sgs blk (k r)) _ _
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := e * q + c * (s - 1))
        (isChargeBound_liftL' κ (cost_framed (sgs u) v _ E e' (hc u m A))) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

/-! ## The grouped witness of the simulated serial adversary -/

/-- **The tagged simulated serial adversary is grouped**, with `6` quantum calls per direct
layer, for blocks satisfying the scalar `Grouping`, as soon as no signer makes a scalar sponge
call. -/
theorem groups_logged (π : Equiv.Perm (X × Z)) {m₀ : Finset S × M} (hg : Grouping D good π m₀ blk)
    (w : (s : S) → D s) (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (hs : ∀ u m B, IFreeM.IsChargeBound (realizeT w (sgs u m B))
      (portCharge fun i ↦ if extCls X Z (Finset S × M) (recSpec S M) i then 0 else 1) 0)
    {a : Adversary n P (rpmReg (X × Z))} {q B s : ℕ} (ha : Bounded a q B s) (pk : Fin n → PK) :
    Groups P m₀ (6 * q) w (Keyed.template id sgs (logged (simSerial π a pk))) := by
  have he : logged (simSerial π a pk) =
      Compile.translate (simCompiler π) (expand (logged (a pk))) :=
    (Compile.logged_translate (simCompiler π) (expand (a pk))).trans
      (congrArg (Compile.translate (simCompiler π)) (logSigns_expand _ (a pk) []))
  refine ⟨gtemplate w sgs blk (logged (a pk)), ?_, ?_⟩
  · rw [he]
    exact pairs_gtemplate w sgs blk π m₀ (fun i E _ ℓ ↦ grouping_tpairs hg w sgs i E ℓ) _
  · exact (cost_gtemplate w sgs blk (mixClock X Z S M P) (c := 0) hg.cost hs _
      (Multi.charge_logSigns _ [] (ha pk).1) (Multi.charge_logSigns _ [] (ha pk).2.1)).mono
      (by simp)

end leanSphincs.QuantumGame.Multi.Qrpm

end
