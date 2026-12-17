module

public import Proof.Qrpm.Multi.ProgramCost
public import Proof.Qrpm.Multi.Groups
public import Proof.Qrpm.Parallel.Pairing

@[expose] public section

/-!
# The grouped witness of the linked tagged program

The linked program of all users (`programmedₙ`: the joint setup, one tagged template of the
simulated serial adversary in which a request of user `i` runs `i`'s lifted signer, one verifier
call for the selected user) is grouped at every global value (`grouped_programₙ`): the setup, every
signer of every user and the verdict make no scalar sponge call and are read on the old ports; the
adversary's direct layers are the layer-major blocks `Schedule.layerBlock` (six sublayers each).
Hence at most `6 q` quantum calls on every path, for any total and per-user signing caps. The
witness is taken in the reference runtime **before** any pruning or projection, at the same global
values as the scalar expansion.

`spongeBound_programmedₙ`, `readBound_programmedₙ`: the uncut scalar expansion makes at most
`6 P q` sponge calls and `3 (B (L + 3J) + 920)` reads (`Kp` at the total signing count `B`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.leanSphincs.Security.GraphView
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private Stopped
open _root_.leanSphincs.QuantumGame.Parallel.Qrpm.Round (Groups)
open _root_.leanSphincs.QuantumGame.Parallel.Qrpm (Schedule.layerBlock Schedule.layerBlock_grouping)
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n P : ℕ}
  (A : Fin n → Word)

/-- The scalar clock of the joint machine: one on every sponge port. -/
abbrev clockₙ : (@Machineₙ p.params M n).Port → ℕ :=
  letI := p.params
  fun i ↦ if extCls X Z (Finset (Coord n) × (Fin n → M)) (recSpec (Coord n) (Fin n → M)) i then 0
    else 1

/-- **The linked program is grouped**, with at most `6 q` quantum calls (six sublayers per direct
layer) on every path, at every global value. -/
theorem grouped_programₙ {q B s : ℕ} {b : Adversary n P Parallel.Rpm} (hb : Bounded b q B s)
    (R : Fin n → Bases) (us : Req → Mark M) (m₀ : Fin n → M) (w : @World p.params n) :
    Groups P ((∅ : Finset (@Coord p.params n)), m₀) (6 * q) w (programmedₙ π p A R us b) := by
  let _ := p.params
  let κ := clockₙ (M := M) (n := n) p
  have hz : ∀ T, κ (.inr T) = 0 := fun _ ↦ rfl
  have hp : ∀ c, κ (.inl (.inr c)) = 0 := fun _ ↦ rfl
  have hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ 0 := fun _ ↦ le_rfl
  have h := (Groups.localStage (P := P) (m₀ := ((∅ : Finset (Coord n)), m₀))
    (setupₙ_cost π p A κ hz hp w)).bind fun data ↦
    (groups_logged (fun d E _ ℓ ↦ Schedule.layerBlock (Coord n) (Fin n → M) π d E ℓ) π
      (Schedule.layerBlock_grouping π _) w (issueₙ π p A data R us)
      (fun u m B ↦ (issueₙ_cost π p A κ hz hp hr data R us w u m B).mono (by simp)) hb
      (keyₙ p A data)).bind (r := 0) fun o ↦
        Groups.localStage ((verdictₙ_cost π p A κ hr data w o).mono (by simp))
  rw [Nat.add_zero, Nat.zero_add] at h
  exact h

/-- **At most `6 P q` scalar sponge calls** on every path of the uncut linked program. -/
theorem spongeBound_programmedₙ {q B s : ℕ} {b : Adversary n P Parallel.Rpm}
    (hb : Bounded b q B s) (R : Fin n → Bases) (us : Req → Mark M) (w : @World p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ π p A R us b)) (portCharge (clockₙ p))
      (6 * (P * q)) :=
  (programmedₙ_charge π p A (clockₙ p) (d := 1) (r := 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hb R us w).mono (by simp)

/-- **At most `3 (B (L + 3J) + 920)` reads** on every path, for `B` requests in total over all
users, rejected trials and repeats included. -/
theorem readBound_programmedₙ {q B s : ℕ} {b : Adversary n P Parallel.Rpm}
    (hb : Bounded b q B s) (R : Fin n → Bases) (us : Req → Mark M) (w : @World p.params n) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (programmedₙ π p A R us b)) (portCharge fun i ↦
      if Qrom.Mass.readPort (X := X) (Z := Z) (S := Coord n) (M' := Fin n → M) i then 1 else 0)
      (3 * (B * (scanCutoff p + @numLayers p.params * 2 ^ 19) + 920)) := by
  let _ := p.params
  refine (programmedₙ_charge π p A _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _) hb R us w).mono (le_of_eq ?_)
  ring

end leanSphincs.QuantumGame.Multi.Qrpm

end
