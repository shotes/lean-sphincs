module

public import Proof.Qrpm.Assembly.GraphLabels
public import Proof.Quantum.StaticWave.GraphPublic

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphLabels

open Paths Core Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Completeness _root_.Quantum _root_.Quantum.Sponge
open GraphSigner

/-- For every completion on the physical mask the capped QRPM signer needs only the
coordinates, the base of this message, and calls at digest and encoding inputs. -/
theorem capped_from_paths (p : Profile) (P : Word) (T : Table) (R : Bases)
    (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z) :
    letI := p.params
    let G := publicH (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π))
    (capped p G P T R).sign = fromLabels p P T R G (lab (material p P T) y) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  funext m
  rw [capped_sign_eq_graphSign _ _ _ _ _ _ _ (dataCorrect_material p P T π y hf t R)
    (coordinatesCorrect_material p P T π y hf t R), graphSign_public]
  rfl

end leanSphincs.QuantumGame.Qrpm.GraphLabels
