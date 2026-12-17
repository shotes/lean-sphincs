module

public import Proof.Quantum.StaticWave.PrefixCut
public import Proof.Qrom.Assembly.Compressed
public import Proof.Qrom.Assembly.PriorGrade

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates PriorGrade QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (compile)
open scoped ENNReal Classical

section reg
variable [Params]

abbrev Machine := recHwSpec DigestResponse Address Coord Selector.Memory
abbrev Store := HwReg DigestResponse Address (Finset Coord × Selector.Memory)
noncomputable def empty : Finset Coord × Selector.Memory := (∅, ∅, fun _ ↦ none)
noncomputable def oracle : QuantumRuntime Machine := runtimeR empty

variable (A : PublicParameter) (d : PublicData) (m : Req)

def location (b : Base) := address (digestInput A d (decMessage m) b).val

theorem location_len (b : Base) : (digestInput A d (decMessage m) b).val.length = 120 := by
  change (messageDigestInput A d.root _ _).length = _
  rw [messageDigestInput_length', hashBytes_eq]

theorem location_inj : Function.Injective (location A d m) := by
  intro i j h
  have hi := location_len A d m i
  have hj := location_len A d m j
  unfold location at h
  exact (digestAddr_injective (address_inj (hi.trans_le (by decide)) (hj.trans_le (by decide)) h)).2.2.2

/-- The projector tests the entire consecutive window, not just the final accepted
randomizer. A hit in either the compressed or hardwired table fails the test. -/
def clear (L : ℕ) (B : QReg) (m : Req) (w : Word) : Set (B × Store) :=
  {a | ∃ z ∈ window (location A d m) (base w) L,
    (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome}ᶜ

theorem clear_bound (L t : ℕ) (B : QReg) (m : Req) (ρ : SubState (B × Store))
    (h : QuerySupportedOn (fun a ↦ priorGrade nonDigest a.2) (Set.Iic t) ρ.matrix) :
    avg (fun w ↦ diagMass (clear A d L B m w)ᶜ ρ.matrix) ≤ Grades.priorRate t L * Cut.wt ρ := by
  simp only [clear, compl_compl]
  let f (b : Base) := diagMass {a : B × Store | ∃ z ∈ window (location A d m) b L,
    (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome} ρ.matrix
  refine (avg_equiv base f).trans_le ?_
  exact avg_diagMass_prior_le nonDigest ρ.posSemidef h (fun _ ↦ location A d m)
    (fun _ ↦ location_inj A d m) (fun _ b ↦ address_notMem_nonDigest (location_len A d m b)) L

end reg

variable (p : Profile) (P : Word) (w : @World p.params) (b : Adversary OnlyH)

noncomputable def data : @PublicData p.params :=
  letI := p.params
  (schedule p P (tab w)).initial.get w

noncomputable def publicBytes : Bytes :=
  letI := p.params
  P.toList ++ bytesLE hashBytes (data p P w).root

noncomputable def user : QComp (spec OnlyH) U U Output :=
  letI := p.params
  logged (b (publicBytes p P w ++ (Surrogates.nodes p (tab w)).flatten))

noncomputable def issue (u : Word) :=
  letI := p.params
  publishSign p P (tab w) (fun _ ↦ u)

noncomputable def judge (o : Output) : QComp (@Machine p.params) U U (Output × Bool) :=
  letI := p.params
  let y : QComp (Circuit Val) U U (Output × Bool) :=
    QuantumComp₂.map (fun r ↦ (o,r)) (readLiftQ _ (compile (hcall (M := Selector.Memory) U)
      (Gen.verify (progHashes P (tab w) zeroBases) (publicBytes p P w) o.1.1.toList o.1.2)))
  realizeT w y

noncomputable def setup : QComp (@Machine p.params) U U Unit :=
  letI := p.params
  let tick := fun {α : Type} (a : Fetch Val α) ↦
    (a.next (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit)
  QuantumComp₂.bind (realizeT w (tick (boundary (fun _ : Graph.Act ↦ DigestResponse)))) fun _ ↦
    QuantumComp₂.bind (realizeT w (install p P (tab w) U none)) fun _ ↦
      realizeT w (tick (schedule p P (tab w)).initial)

noncomputable def entry : SubState (U × @Store p.params) :=
  letI := p.params
  Cut.after oracle (setup p P w) ((SubState.basis ()).prod oracle.init)

noncomputable def prunedAt : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  Cut.pruned hPort oracle w (issue p P w) (judge p P w) Won
    (clear (par p P (tab w)) (data p P w) (limit p)) (user p P w b) (fun _ ↦ none) (entry p P w)

noncomputable def prunedWin : ℝ≥0∞ :=
  letI := p.params
  avg fun P ↦ avg fun w ↦ prunedAt p P w b

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
