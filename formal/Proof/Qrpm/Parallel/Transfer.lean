module

public import Proof.Qrpm.Parallel.Groups
public import Proof.Qrpm.Assembly.ProgrammedCost

@[expose] public section

/-!
# The grouped witness of the programmed QRPM game

The programmed game of the scalar QRPM proof (`Staged.programmed`), run against the serial
expansion `serial P a` of a parallel adversary with `q` layers, is grouped (`grouped_program`):
the boundary fetch, the installs, the signer and the tagged verifier make no scalar sponge call and
are read on the old ports; the simulated adversary is the grouped template, one layer-major block
per direct layer. The witness is taken in the reference runtime **before** any pruning or static
projection, at the same values `w` as the scalar program.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open IPFunctor _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphCost Spec
  Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge Security Security.Graph
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged Round
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (Pw : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M) {P : ℕ}

/-- **The programmed game at a serial expansion is grouped**, with at most `6 q` quantum calls
(six sublayers per direct layer), for blocks satisfying `Grouping`. -/
theorem grouped_program (m₀ : Finset (@Joint.Coord p.params) × M)
    (blk : Blocks X Z (@Joint.Coord p.params) M P)
    (hg : Grouping (@Values p.params) (fun _ ↦ True) π m₀ blk)
    {a : Parallel.Adversary P Ports} {q : ℕ} (ha : Parallel.Bounded a q p.limit)
    (w : (j : @Joint.Coord p.params) → @Values p.params j) :
    Round.Groups P m₀ (6 * q) w (programmed π p Pw R us uv (Parallel.serial P a)) := by
  let _ := p.params
  let κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ :=
    fun i ↦ if extCls X Z (Finset (@Joint.Coord p.params) × M)
      (recSpec (@Joint.Coord p.params) M) i then 0 else 1
  have hz : ∀ T, κ (.inr T) = 0 := fun _ ↦ rfl
  have hp : ∀ w, κ (.inl (.inr w)) = 0 := fun _ ↦ rfl
  have hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ 0 := fun _ ↦ le_rfl
  refine Groups.next _ fun t ↦ ?_
  have hs (m : Req) (B : QReg) :
      IFreeM.IsChargeBound (realizeT w (publishSign π p Pw t R us m B)) (portCharge κ) 0 := by
    have h : IFreeM.IsChargeBound (realizeT w (publishSign π p Pw t R us m B)) (portCharge κ)
        ((3 * 0) * (scanCutoff p + numLayers * 2^19)) :=
      publishing_cost κ _ _ _ _ _ _ _ hz (fun x ↦ ask_charge w κ hr π (us m) B x)
        (fun _ _ ↦ install_charge π p Pw t B w κ hz hp _)
    simpa using h
  suffices Groups P m₀ (0 + (0 + (6 * q + 0))) w (start π p Pw t R us uv (Parallel.serial P a)) by
    simpa using this
  refine (Groups.localStage (install_charge π p Pw t U w κ hz hp none)).bind fun _ ↦
    Groups.next _ fun d ↦ ?_
  refine (Groups.localStage (by exact trivial)).bind fun _ ↦ ?_
  refine (Groups.logged _ blk π (hg.pairs w _) hg.cost hs ha _).bind fun o ↦ ?_
  refine Groups.localStage ?_
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (tag_verify_charge w κ hr π uv Pw t _ _)
    fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (by simp)

end leanSphincs.QuantumGame.Parallel.Qrpm

end
