module

public import Proof.Qrpm.Parallel.Schedule

@[expose] public section

/-!
# The six call inputs of a lane

`stages rd π b s t u` is the scratch state presented to the call at substep `u` of a lane of
direction `b` with query input `s`, at the basis state `t` of the private register: the same in the
lane-major scalar block and in the layer-major schedule. `laneCnt` counts these six inputs, each
by the count `mp` of its port.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge Round Schedule

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-! ## Stages and counts of a lane -/

section stages

variable {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i)
  (π : Equiv.Perm (X × Z))

/-- The scratch state presented to the six calls of a lane of direction `b`, from the input `s`. -/
def stages (b : Bool) (s : X × Z) (t : T) : Fin 6 → X × Z :=
  let s₀ := gate X Z π b 0 s
  let s₁ := gate X Z π b 1 (laneRound rd (schedPort b 0) t s₀)
  let s₂ := gate X Z π b 2 (laneRound rd (schedPort b 1) t s₁)
  let s₃ := gate X Z π b 4 (gate X Z π b 3 (laneRound rd (schedPort b 2) t s₂))
  let s₄ := gate X Z π b 5 (laneRound rd (schedPort b 3) t s₃)
  let s₅ := gate X Z π b 6 (laneRound rd (schedPort b 4) t s₄)
  ![s₀, s₁, s₂, s₃, s₄, s₅]

/-- The count of a lane: its six call inputs, each counted by `mp` of its port. -/
def laneCnt (mp : (p : SpongePort) → (Addr X Z p × Round.Resp X Z p) × T → ℕ) (b : Bool)
    (s : X × Z) (t : T) : ℕ :=
  ∑ u : Fin 6, mp (schedPort b u) (view X Z (schedPort b u) (stages rd π b s t u), t)

/-- The counts of the three sponge ports from a count `mp` on addresses and responses. -/
def mOfMp (mp : (p : SpongePort) → (Addr X Z p × Round.Resp X Z p) × T → ℕ) :
    ∀ i : SpongePort, spongeIn X Z i × T → ℕ
  | .h => fun q ↦ mp .h q
  | .k => fun q ↦ mp .k q
  | .k' => fun q ↦ mp .k' q

end stages

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro

end
