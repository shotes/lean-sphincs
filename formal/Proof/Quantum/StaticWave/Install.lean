module

public import Proof.Quantum.StaticWave.StageCost
public import Proof.Quantum.StaticWave.BoundaryPlan

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open IPFunctor Stopped Qrpm.Core Security Security.GraphView Security.Graph Security.PrunedGraph
  Concrete Completeness _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {B : QReg} {β : Type} {good : LazyProg X Z S D → Prop}
  {v : (s : S) → D s} {L : Hw X Z}

abbrev Install (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {S : Type} (D : S → Type) (M : Type) (good : LazyProg X Z S D → Prop) (B : QReg) :=
  Stage X Z D M good B Unit

/-- No loss when a disclosing program is placed in front of a continuation: on
runtime 1 it erases to `pure ()`, including the workspace relabellings. -/
theorem install_erases {x : Install X Z D M good B} {y : Stage X Z D M good B β}
    {z : QComp (hwReadSpec X Z Unit) B B β} (hx : Erases L v x (QuantumComp₂.pure ()))
    (hy : Erases L v y z) : Erases L v (x.bind fun _ ↦ y) z :=
  hx.bind (k' := fun _ ↦ z) fun _ ↦ hy

noncomputable def batch {ι : Type} (emit : ι → Install X Z D M good B) :
    List ι → Install X Z D M good B
  | [] => QuantumComp₂.pure ()
  | i :: is => (emit i).bind fun _ ↦ batch emit is

variable {ι : Type} {emit : ι → Install X Z D M good B}

theorem batch_legal {is : List ι} (h : ∀ i ∈ is, Legal (emit i)) : Legal (batch emit is) := by
  induction is with
  | nil => exact legal_pure ()
  | cons i is ih =>
    exact (h i List.mem_cons_self).bind fun _ ↦ ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))

theorem batch_erases {is : List ι} (h : ∀ i ∈ is, Erases L v (emit i) (QuantumComp₂.pure ())) :
    Erases L v (batch emit is) (QuantumComp₂.pure ()) := by
  induction is with
  | nil => exact Erases.pure ()
  | cons i is ih =>
    exact install_erases (h i List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem i hj))

variable (κ : (recHwSpec X Z S M).Port → ℕ)

theorem batch_zero {is : List ι}
    (h : ∀ i ∈ is, IFreeM.IsChargeBound (realizeT v (emit i)) (portCharge κ) 0) :
    IFreeM.IsChargeBound (realizeT v (batch emit is)) (portCharge κ) 0 := by
  induction is with
  | nil => exact IFreeM.isChargeBound_pure _ _
  | cons i is ih =>
    rw [batch, realizeT_bind₂]
    exact FreeM₂.isChargeBound_bind (n₂ := 0) (h i List.mem_cons_self) fun _ ↦
      ih (fun j hj ↦ h j (List.mem_cons_of_mem i hj))

variable [Params] (p : Plan D) (P : PublicParameter)
  (port : Input → Stage X Z D M good B HashOutput) (send : Option Signature → β)
  (release : Cell → Found → Install X Z D M good B)

/-- No installation on scan exhaustion or WOTS failure. The successful trajectory carries
both the landed digest and the chosen words into installation, without another oracle call. -/
noncomputable def publishing (w n : ℕ) (b : Base) (m : Message) : Stage X Z D M good B β :=
  p.initial.next fun d ↦ runStage port (fun tr ↦
    match accepted digestLands tr with
    | none => QuantumComp₂.pure (send none)
    | some a => (p.messages (ix a)).next fun d' ↦ runStage port (fun answers ↦
        match allSome answers with
        | none => QuantumComp₂.pure (send none)
        | some f => (release a f).bind fun _ ↦
          (p.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials P d' a w))
    (search P d m (window id b n))

variable {port release} (w n : ℕ) (b : Base) (m : Message)

theorem publishing_legal (hp : ∀ x, Legal (port x)) (hr : ∀ a f, Legal (release a f)) :
    Legal (publishing p P port send release w n b m) := by
  refine Fetch.legal _ fun _ ↦ legal_run hp (fun tr ↦ ?_) _
  split
  · exact legal_pure _
  · refine Fetch.legal _ fun _ ↦ legal_run hp (fun answers ↦ ?_) _
    split
    · exact legal_pure _
    · exact (hr _ _).bind fun _ ↦ Fetch.legal _ fun _ ↦ legal_pure _

theorem publishing_erases {d : PublicData} {t : HiddenGraph.Table}
    {plain : Input → QComp (hwReadSpec X Z Unit) B B HashOutput}
    (hv : Implements p P v d t) (hp : ∀ x, Erases L v (port x) (plain x))
    (hr : ∀ a f, Erases L v (release a f) (QuantumComp₂.pure ())) :
    Erases L v (publishing p P port send release w n b m)
      (compile plain (send <$> graphCalls P d t w n b m)) := by
  refine Fetch.erases _ ?_
  rw [search_root P hv.root, graphCalls, map_bind]
  refine erases_run hp (fun tr ↦ ?_) _
  cases accepted digestLands tr with
  | none => exact Erases.pure _
  | some a =>
    refine Fetch.erases _ ?_
    rw [hv.words]
    change Erases _ _ _ (compile plain (send <$> ((fun answers ↦
      (allSome answers).map (assemble d t a)) <$> trials P d a w)))
    rw [Functor.map_map]
    refine erases_run (k' := fun answers ↦ Prog.pure (send ((allSome answers).map (assemble d t a))))
      hp (fun answers ↦ ?_) _
    cases allSome answers with
    | none => exact Erases.pure _
    | some f =>
      refine install_erases (hr a f) (Fetch.erases _ ?_)
      rw [hv.signature]
      exact Erases.pure _

theorem publishing_cost {c : ℕ} (hz : ∀ T, κ (.inr T) = 0)
    (hc : ∀ x, IFreeM.IsChargeBound (realizeT v (port x)) (portCharge κ) c)
    (hr : ∀ a f, IFreeM.IsChargeBound (realizeT v (release a f)) (portCharge κ) 0) :
    IFreeM.IsChargeBound (realizeT v (publishing p P port send release w n b m)) (portCharge κ)
      (c * (n + numLayers * w)) := by
  rw [Nat.mul_add]
  refine Fetch.cost v κ hz _ fun d ↦ run_cost v κ hc (fun tr ↦ ?_) _ n ?_
  · split
    · exact IFreeM.isChargeBound_pure _ _
    · refine Fetch.cost v κ hz _ fun d' ↦ ?_
      refine IFreeM.IsChargeBound.mono (run_cost v κ hc (n := 0) (fun a ↦ ?_) _ _
        (within_sequence _ (fun l ↦ within_tryWord P d' _ l w 0))) (Nat.add_zero _).le
      split
      · exact IFreeM.isChargeBound_pure _ _
      · rw [realizeT_bind₂]
        exact FreeM₂.isChargeBound_bind (n₂ := 0) (hr _ _) fun _ ↦
          Fetch.cost v κ hz _ fun _ ↦ IFreeM.isChargeBound_pure _ _
  · simpa only [window, List.length_map, List.length_range] using
      within_search P d m (window id b n)

end leanSphincs.QuantumGame.StaticWave.GraphSigner
