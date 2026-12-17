module

public import Proof.Quantum.Hybrid.Grade.RecordLaw
public import Proof.Quantum.Stopped.PortStep

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {S : Type}
  {D : S → Type} {good : LazyProg X Z S D → Prop} {M : Type} [Fintype M] [DecidableEq M]

/-- **A read with any update against a read keeping the memory `Unit`**, each followed by
continuations that agree on the read value. -/
theorem readsRel_readH_bind (v : (s : S) → D s) {B C : QReg} {β : Type} (z : Z)
    (u : M → Option X → M) (u' : Unit → Option X → Unit)
    {k : Option X × M → QComp (hwReadSpec X Z M) B C β}
    {k' : Option X × Unit → QComp (hwReadSpec X Z Unit) B C β}
    (h : ∀ o p, ReadsRel good v (k (o, p)) (k' (o, ()))) :
    ReadsRel good v ((readCall (.readH z u) B).bind k) ((readCall (.readH z u') B).bind k') := by
  obtain rfl : u' = keepMem := funext fun _ ↦ funext fun _ ↦ rfl
  exact DropRec.readH z (fun m o ↦ (m.1, u m.2 o)) B (Equiv.uniqueProd B Unit).symm
    (k := fun r ↦ realizeT v (readLiftQ good
      ((QComp.act (spec := hwReadSpec X Z M) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k (r.1, r.2.2))))
    (k' := fun r ↦ liftReadC
      ((QComp.act (spec := hwReadSpec X Z Unit) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k' r))
    fun o p ↦ readsRel_act_bind v _ fun _ ↦ h o p.2

theorem readsRel_readK_bind (v : (s : S) → D s) {B C : QReg} {β : Type} (x : X)
    (u : M → Option Z → M) (u' : Unit → Option Z → Unit)
    {k : Option Z × M → QComp (hwReadSpec X Z M) B C β}
    {k' : Option Z × Unit → QComp (hwReadSpec X Z Unit) B C β}
    (h : ∀ o p, ReadsRel good v (k (o, p)) (k' (o, ()))) :
    ReadsRel good v ((readCall (.readK x u) B).bind k) ((readCall (.readK x u') B).bind k') := by
  obtain rfl : u' = keepMem := funext fun _ ↦ funext fun _ ↦ rfl
  exact DropRec.readK x (fun m o ↦ (m.1, u m.2 o)) B (Equiv.uniqueProd B Unit).symm
    (k := fun r ↦ realizeT v (readLiftQ good
      ((QComp.act (spec := hwReadSpec X Z M) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k (r.1, r.2.2))))
    (k' := fun r ↦ liftReadC
      ((QComp.act (spec := hwReadSpec X Z Unit) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k' r))
    fun o p ↦ readsRel_act_bind v _ fun _ ↦ h o p.2

theorem readsRel_readK'_bind (v : (s : S) → D s) {B C : QReg} {β : Type} (x : X)
    (u : M → Option Z → M) (u' : Unit → Option Z → Unit)
    {k : Option Z × M → QComp (hwReadSpec X Z M) B C β}
    {k' : Option Z × Unit → QComp (hwReadSpec X Z Unit) B C β}
    (h : ∀ o p, ReadsRel good v (k (o, p)) (k' (o, ()))) :
    ReadsRel good v ((readCall (.readK' x u) B).bind k) ((readCall (.readK' x u') B).bind k') := by
  obtain rfl : u' = keepMem := funext fun _ ↦ funext fun _ ↦ rfl
  exact DropRec.readK' x (fun m o ↦ (m.1, u m.2 o)) B (Equiv.uniqueProd B Unit).symm
    (k := fun r ↦ realizeT v (readLiftQ good
      ((QComp.act (spec := hwReadSpec X Z M) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k (r.1, r.2.2))))
    (k' := fun r ↦ liftReadC
      ((QComp.act (spec := hwReadSpec X Z Unit) (A := QReg.of (QReg.of Unit × B)) (B := B)
        (SubInstrument.relabel (Equiv.uniqueProd B Unit))).bind fun _ ↦ k' r))
    fun o p ↦ readsRel_act_bind v _ fun _ ↦ h o p.2
/-- Erasing all the updates in a stopped trajectory keeps the entire transcript, including
rejections. The outer `none` represents a bottom read, not exhaustion. -/
theorem grind_erases (v : (s : S) → D s) (upd : Z → M → Option X → M) (hit : X → Bool)
    (B : QReg) (ds : List Z) :
    ReadsRel good v (grindQ upd hit B ds) (grindQ keepUpd hit B ds) := by
  induction ds with
  | nil => exact readsRel_pure v _
  | cons z ds ih =>
    rw [grindQ, grindQ]
    refine readsRel_readH_bind v _ _ _ fun x _ ↦ ?_
    cases x with
    | none => exact readsRel_pure v _
    | some y =>
      simp only [grindK]
      split
      · exact readsRel_pure v _
      · exact ih.bind fun _ ↦ readsRel_pure v _

/-- The exact equality needed on the runtime-1 side; the compared programs can have
arbitrary workspaces, outcome types, memory, and abort probabilities. -/
theorem runtime1_eq_of_reads [Fintype S] [DecidableEq S] [AddCommGroup X] [AddCommGroup Z]
    (L : Hw X Z) (m₀ : Finset S × M) {v : (s : S) → D s} {A B : QReg} {α : Type}
    [MeasurableSpace α] {x : QComp (hwReadSpec X Z M) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : ReadsRel good v x y) (ρ : SubState A) :
    (runtime1R X Z L m₀).evalDist₂ .instruments (realizeT v (readLiftQ good x)) ρ =
      (spongeHardwiredReadRuntime X Z L ()).evalDist₂ .instruments y ρ := by
  erw [QuantumRuntime.evalDist₂_eq_evalDistMap, QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact (evalDistMap_runtime1R_eq L m₀ h ρ _).trans
    (evalDistMap_runtime1_eq_spongeHardwiredReadRuntime L () (dropsTo_liftReadProg L y) ρ _)

/-- Exact request erasure including the cache-hit and failed-signature branches. -/
theorem Engine.request_erases {V : Type} (v : (s : S) → D s) (e : Engine Z X V)
    (B : QReg) (s : History Z X V) (m : Req) (b : Base) :
    ReadsRel good v (e.requestQ (M := M) B s m b) (e.requestQ B s m b) := by
  unfold requestQ
  cases s.cache m with
  | some => exact readsRel_pure v _
  | none => exact (grind_erases v keepUpd _ _ _).map _

end leanSphincs.QuantumGame.Stopped
