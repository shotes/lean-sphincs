module

public import Proof.Qrom.Assembly.Adaptive
public import Proof.Quantum.StaticWave.Install
public import Proof.Quantum.StaticWave.Issued

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Security.GraphView Security.PrunedGraph Concrete _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

section rows
variable [Params] (B : QReg)

abbrev Patch (B : QReg) := QComp (Circuit Values) B B Unit

noncomputable def put (z : Address) (y : DigestResponse) : Patch B :=
  progThen (.programH ∅ (fun _ ↦ (z,y))) trivial (QuantumComp₂.pure ())

noncomputable def emit (A : PublicParameter) (r : Reader Values) (s : Graph.Act) : Patch B :=
  (r.payload A s.val).next fun x ↦
    (Fetch.one (D := Values) (.inl s) id).next fun u ↦ put B (address x) u

theorem put_legal (z : Address) (y : DigestResponse) : Legal (put B z y) :=
  ⟨disc_progThen _ _ _ _ (Finset.empty_subset _) trivial, keepsLab_progThen _ _ _ trivial⟩

theorem emit_legal (A : PublicParameter) (r : Reader Values) (s : Graph.Act) :
    Legal (emit B A r s) :=
  Fetch.legal _ fun _ ↦ Fetch.legal _ fun _ ↦ put_legal ..

theorem put_erases (z : Address) (y : DigestResponse) (v : (s : _) → Values s)
    {L : Hw DigestResponse Address} (h : L.1 z = some y) :
    Erases L v (put B z y) (QuantumComp₂.pure ()) :=
  (Erases.pure ()).program _ trivial h

theorem emit_cost (A : PublicParameter) (r : Reader Values) (s : Graph.Act)
    (v : (s : _) → Values s)
    (κ : (recHwSpec DigestResponse Address (Graph.Act ⊕ Chunks.Loc) Selector.Memory).Port → ℕ)
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ w, κ (.inl (.inr w)) = 0) :
    IFreeM.IsChargeBound (realizeT v (emit B A r s)) (portCharge κ) 0 := by
  refine Fetch.cost v κ hz _ fun _ ↦ Fetch.cost v κ hz _ fun _ ↦ ?_
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨(hp _).le, fun _ ↦
    (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩⟩

end rows

variable (p : Profile) (P : Word) (T : Table) (B : QReg) (v : @Graph.Act p.params → DigestResponse)

noncomputable def reader : @Reader p.params _ (@Values p.params) :=
  letI := p.params
  secretReader (Chunks.shakeBytes_profile p)
    (label (Graph.surT (Wots.shakeTable P T) Wots.privSeed))

noncomputable def install (g : @Batch p.params) : @Patch p.params B :=
  letI := p.params
  batch (emit B (par p P T) (reader p P T)) (batchRows Subtype.val g)

theorem install_legal (g : @Batch p.params) : Legal (install p P T B g) := by
  let _ := p.params
  exact batch_legal fun _ _ ↦ emit_legal ..

theorem payload_eq (s : @Graph.Act p.params) :
    letI := p.params
    address (((reader p P T).payload (par p P T) s.val).get (assign v T)) =
      (Graph.Tg p P T).cell s v := by
  let _ := p.params
  let r := reader p P T
  let t := Wots.shakeTable P T
  have hy : r.labels (assign v T) = Graph.labels (Graph.surT t Wots.privSeed) v :=
    funext (label_get _ v T)
  have ho : r.starts (assign v T) = Graph.otsT t Wots.privSeed :=
    funext fun l ↦ funext fun u ↦ funext fun a ↦ funext fun i ↦
      (Chunks.otsT_eq P T (Chunks.shakeBytes_profile p) _ l u a i).symm
  have hf : r.secrets (assign v T) = Graph.ftsT t Wots.privSeed :=
    funext fun i ↦ funext fun κ ↦ funext fun j ↦
      (Chunks.ftsT_eq P T (Chunks.shakeBytes_profile p) _ i κ j).symm
  rw [Reader.payload_eq, hy, ho, hf]
  rfl

theorem emit_erases (s : @Graph.Act p.params) :
    letI := p.params
    Erases ((Graph.Tg p P T).toLazy.hwOf v) (assign v T)
      (emit B (par p P T) (reader p P T) s) (QuantumComp₂.pure ()) := by
  let _ := p.params
  refine Fetch.erases _ (Fetch.erases _ (put_erases _ _ _ _ ?_))
  rw [payload_eq]
  exact (Graph.Tg p P T).toLazy.tableDb_cell v v s

theorem install_erases_rows (g : @Batch p.params) :
    letI := p.params
    Erases ((Graph.Tg p P T).toLazy.hwOf v) (assign v T) (install p P T B g) (QuantumComp₂.pure ()) := by
  let _ := p.params
  exact batch_erases fun s _ ↦ emit_erases p P T B v s

theorem install_congr {T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    install p P T' B = install p P T B := by
  let _ := p.params
  have hp : par p P T' = par p P T := par_congr p P T T'
  funext g
  unfold install reader
  rw [hp, surrogate_congr p P T h]

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
