module

public import Proof.Qrom.Assembly.Prior
public import Proof.Quantum.StaticWave.Translated

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec Private QuantumBridge Stopped _root_.Quantum.Qrom
open scoped ENNReal

/-- Here `H` fixes only the structural material determining the wire address.
The resampled table is the independent public digest table `f`. -/
theorem program_window (p : Profile) (H : Digests) (P : Word) (T : Table)
    (m : Req) (b : Base) (g : List (Digest.Cell × DigestResponse) → Digests → ℝ≥0∞) :
    let ds := window (Prod.mk m) b (limit p)
    let ok := fun y ↦ @landedHit p.params ((bitsEquiv 256).symm y)
    avg (fun f : Digests ↦ g (grindR ok (f ∘ label p H P T) ds) f) =
      avg fun u : Digest.Cell → DigestResponse ↦ avg fun v : Digests ↦
        g (grindR ok u ds) (program (physical (label p H P T) (fun _ ↦ Equiv.refl _)
          (grindR ok u ds)) v) :=
  avg_translated_program _ _ _ (fun _ ↦ Equiv.refl _) (label_injective p H P T).injOn g

end leanSphincs.QuantumGame.Qrom.Assembly
