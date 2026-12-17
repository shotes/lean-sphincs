module

public import Proof.Quantum.Stopped.PortRead
public import Proof.Quantum.Stopped.Fixed

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Engine

open IPFunctor _root_.Quantum _root_.Quantum.Sponge

variable {X Z V M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] (e : Engine Z X V)

/-- One classical request over the compressed read ports. `none` at this outer level
means a bottom read; an exhausted search instead returns `some` with a cached failure.
The entire table is neither an argument nor a result of the program. -/
noncomputable def requestQ (B : QReg) (s : History Z X V) (m : Req) (b : Base) :
    QComp (hwReadSpec X Z M) B B (Option (History Z X V)) :=
  match s.cache m with
  | some u => QuantumComp₂.pure (some (repeatLog s m u))
  | none => (grindQ keepUpd e.hit B (e.cells m b)).map
      (Option.map fun tr ↦ e.insert s m (e.ticket m b tr))

theorem requestQ_bound (B : QReg) (s : History Z X V) (m : Req) (b : Base)
    (κ : (hwReadSpec X Z M).Port → ℕ) (n : ℕ)
    (hκ : ∀ (z : Z) (u : M → Option X → M), κ (.inr (.readH z u)) ≤ n) :
    IFreeM.IsChargeBound (e.requestQ B s m b) (portCharge κ)
      (if (s.cache m).isSome then 0 else n * limit e.profile) := by
  unfold requestQ
  cases s.cache m with
  | some => exact IFreeM.isChargeBound_pure _ _
  | none =>
    rw [QuantumComp₂.map_eq_bind_pure]
    refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := 0)
      (isChargeBound_grindQ _ _ _ κ n hκ _) fun _ ↦ IFreeM.isChargeBound_pure _ _) ?_
    simp [cells, window]

variable [AddCommGroup X] [AddCommGroup Z]

/-- Actual branch law on the function side of compression, with arbitrary entangled
workspace. A repeat uses no new cells; a first request consumes the stopped prefix. -/
theorem requestQ_step (B : QReg) (t : (Z → X) × (X → Z) × (X → Z)) (W₀ W : Hw X Z)
    (m₀ u : M) (s : History Z X V) (m : Req) (b : Base) :
    ReadsFrom t W₀ m₀ W u u (e.requestQ B s m b)
      (some (e.step ⟨s,(overwrite W t).1⟩ m b (overwrite W t).1).toHistory) := by
  unfold requestQ step
  cases s.cache m with
  | some r => exact readsFrom_pure _ _
  | none =>
    exact (readsFrom_grindQ_keep t W₀ m₀ W e.hit B (e.cells m b) u).map
      (Option.map fun tr ↦ e.insert s m (e.ticket m b tr))

end leanSphincs.QuantumGame.Stopped.Engine
