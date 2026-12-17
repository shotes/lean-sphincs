module

public import Proof.Qrpm.Parallel.Award
public import Proof.Qrpm.Parallel.CapacityOp
public import Proof.Qrpm.Parallel.Macro

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word} {T : Table}
  {y : @Paths.Round p.params → X} {f : JointKey} {t : SpongeKeys X Z} {N q : ℕ}

/-- One scalar macro and one scheduled block induce the same framed post-state. Only the
latter presentation enters the amplitude recurrence. -/
theorem compiled_bank (hu : SplitUsable π p P T y f t) : CompiledBank π p P T y f t N := by
  let _ := p.params
  intro A i E e j s ρ n hn hg
  let disabled : (Round.mixSpec X Z Joint.Coord Unit N).Port → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let x := Schedule.layerBlock Joint.Coord Unit π i E e
  have h0 := Schedule.layerBlock_charge disabled (n := 0) (fun _ ↦ le_rfl) π i E e
  have h6 := Schedule.layerBlock_charge (X := X) (Z := Z) (S := Joint.Coord) (M' := Unit)
    (fun _ ↦ 1) (n := 1) (fun _ ↦ le_rfl) π i E e
  refine scheduled_bank p () (Short.bad7 π p P T y f t j) ?_ j.seen s _ ρ x
    (disabled := disabled) (fun _ ↦ Nat.one_ne_zero) h0 h6 ?_ hn
    (Room.supported_live_grade p (material p P T) π y f hg)
  · intro d
    exact bareRule_bad7 hu.1.1.perm hu.2
  · exact congrArg (fun V ↦ V.post ρ ())
      (Macro.run₂_compiledMacro_runtimeR ((∅ : Finset Joint.Coord), ()) (fun _ ↦ none) π i E e)

/-- Uniform bound at every usable static projection, at the width and depth of the source. -/
theorem split_play (p : Profile) {a : Adversary N Rpm} (hw : N*q ≤ 2^151)
    (ha : Bounded a q p.limit) : SplitPlay p (serial N a) (bookPrice p N q) :=
  fun π P T y f t hu ↦ sector_award π p P T y f t N hu (compiled_bank hu) hw ha

end leanSphincs.QuantumGame.Parallel.Qrpm
