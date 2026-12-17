module

public import Proof.Quantum.Stopped.Erase

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s} {L : Hw X Z}

/-- Erase the memory first, then the program calls. The intermediate program is independent
of the recorded history, including the values returned by the program ports after erasure. -/
def Erases (L : Hw X Z) (v : (s : S) → D s) (x : QComp (tmplSpec X Z S D M good) A B α)
    (y : QComp (hwReadSpec X Z Unit) A B α) : Prop :=
  ∃ z : QComp (hwSpec X Z Unit) A B α, DropRec S (realizeT v x) z ∧ DropsTo L z y

theorem Erases.read {x : QComp (hwReadSpec X Z M) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : ReadsRel good v x y) : Erases L v (readLiftQ good x) y :=
  ⟨liftReadC y, h, dropsTo_liftReadProg L y⟩

theorem Erases.pure (a : α) :
    Erases L v (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) (QuantumComp₂.pure a) :=
  ⟨QuantumComp₂.pure a, .pure _, .pure _⟩

theorem Erases.bind {x : QComp (tmplSpec X Z S D M good) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases L v x y)
    {k : α → QComp (tmplSpec X Z S D M good) B C β}
    {k' : α → QComp (hwReadSpec X Z Unit) B C β} (hk : ∀ a, Erases L v (k a) (k' a)) :
    Erases L v (x.bind k) (y.bind k') := by
  obtain ⟨z, hz, he⟩ := h
  choose k₀ hr hp using hk
  refine ⟨z.bind k₀, ?_, he.bind₂ hp⟩
  rw [realizeT_bind₂]
  exact hz.bind₂ hr

theorem Erases.map {x : QComp (tmplSpec X Z S D M good) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases L v x y) (f : α → β) :
    Erases L v (x.map f) (y.map f) := by
  rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.map_eq_bind_pure]
  exact h.bind fun _ ↦ Erases.pure _

theorem Erases.law [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
    [AddCommGroup X] [AddCommGroup Z] [MeasurableSpace α]
    {x : QComp (tmplSpec X Z S D M good) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : Erases L v x y) (m₀ : Finset S × M) (ρ : SubState A) :
    (runtime1R X Z L m₀).evalDist₂ .instruments (realizeT v x) ρ =
      (spongeHardwiredReadRuntime X Z L ()).evalDist₂ .instruments y ρ := by
  obtain ⟨z, hz, he⟩ := h
  erw [QuantumRuntime.evalDist₂_eq_evalDistMap, QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact (evalDistMap_runtime1R_eq L m₀ hz ρ _).trans
    (evalDistMap_runtime1_eq_spongeHardwiredReadRuntime L () he ρ _)

theorem Erases.reveal (T : Finset S) (k : RevealVals D T → QComp (tmplSpec X Z S D M good) A B α)
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases L v (k (restrictTo T v)) y) :
    Erases L v (revealThen good T fun r ↦ k r.1) y := by
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, DropRec.record T A _ _ (fun a ↦ Equiv.apply_symm_apply _ a) (fun _ ↦ hz), he⟩

theorem Erases.program {x : QComp (tmplSpec X Z S D M good) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases L v x y)
    (p : LazyProg X Z S D) (hp : good p) (hv : ProgOf L (p.realize v)) :
    Erases L v (progThen p hp x) y := by
  obtain ⟨z, hz, he⟩ := h
  refine ⟨(progCall (p.realize v) A).bind fun _ ↦ z, ?_, DropsTo.progCall_bind _ hv he⟩
  exact DropRec.prog (p.realize v) A (Equiv.uniqueProd A Unit).symm
    (k := fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments.{0})
      ⟨Unit, fun _ ↦ A, SubInstrument.relabel (Equiv.uniqueProd A Unit)⟩ fun _ ↦ realizeT v x)
    (k' := fun _ ↦ QuantumComp.primBind (L := LocalSig.instruments.{0})
      ⟨Unit, fun _ ↦ A, SubInstrument.relabel (Equiv.uniqueProd A Unit)⟩ fun _ ↦ z)
    fun _ ↦ DropRec.prim _ fun _ ↦ hz

/-- Publish a list of cells, disclosing only the requested coordinates. -/
noncomputable def publish (cs : List {p // good p})
    (x : QComp (tmplSpec X Z S D M good) A B α) : QComp (tmplSpec X Z S D M good) A B α :=
  cs.foldr (fun p r ↦ progThen p.val p.property r) x

theorem Erases.publish {x : QComp (tmplSpec X Z S D M good) A B α}
    {y : QComp (hwReadSpec X Z Unit) A B α} (h : Erases L v x y)
    (cs : List {p // good p}) (hc : ∀ p ∈ cs, ProgOf L (p.val.realize v)) :
    Erases L v (Stopped.publish cs x) y := by
  induction cs with
  | nil => exact h
  | cons p cs ih =>
    exact (ih (fun r hr ↦ hc r (List.mem_cons_of_mem _ hr))).program p.1 p.2
      (hc p List.mem_cons_self)

theorem disc_publish [DecidableEq S] {x : QComp (tmplSpec X Z S D M good) A B α}
    {T : Finset S} (hx : Disc x T) (cs : List {p // good p}) (hc : ∀ p ∈ cs, p.val.need ⊆ T) :
    Disc (publish cs x) T := by
  induction cs with
  | nil => exact hx
  | cons p cs ih =>
    exact disc_progThen _ p.2 _ T (hc p List.mem_cons_self)
      (ih fun r hr ↦ hc r (List.mem_cons_of_mem _ hr))

end leanSphincs.QuantumGame.Stopped
