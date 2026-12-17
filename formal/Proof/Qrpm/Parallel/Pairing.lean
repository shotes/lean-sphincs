module

public import Proof.Qrpm.Parallel.BackwardFlow
public import Proof.Qrpm.Parallel.Groups
public import Proof.Qrpm.Parallel.MacroJoint
public import Proof.Qrpm.Parallel.MacroRead

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Schedule

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  StaticWave Stopped Round Macro
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {D : S → Type} {good : LazyProg X Z S D → Prop} {P : ℕ}

/-- Six grouped calls implement the same layer in both database bases, with the same
sum of hidden lane weights and no classical disclosure. -/
theorem layerBlock_grouping (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M) :
    Grouping D good π m₀ (P := P) (fun d E _ ℓ ↦ layerBlock S M π d E ℓ) where
  pairs v sg d E _ ℓ := by
    have hs := Cut.compiledMacro_charge_signing id (simCompiler π) d E ℓ
    constructor
    · exact (run₂_compiledMacro_runtimeR m₀ (fun _ ↦ none) π d E ℓ).symm.trans
        (run₂_realizeT_template _ v sg (fun _ ↦ none) _ hs).symm
    · intro L
      exact (run₂_compiledMacro_runtime1R L m₀ (fun _ ↦ none) π d E ℓ).symm.trans
        (run₂_realizeT_template _ v sg (fun _ ↦ none) _ hs).symm
    · intro Hh Hk Hk' ρ hρ
      exact ((totalWeight_layerBlock_eq m₀ π d E ℓ (fun _ ↦ none) Hh Hk Hk' ρ hρ).trans
        (totalWeight_realizeT_template (runtimeR m₀) v sg (fun _ ↦ none)
          (spongeMass Hh Hk Hk') _ hs ρ).symm).le
    · intro Hh Hk Hk' ρ _
      exact (layerBlock_read m₀ π d E ℓ Hh Hk Hk' ρ).le.trans bot_le
  cost d E _ ℓ := layerBlock_charge (mixClock X Z S M P) (n := 1) (fun _ ↦ le_rfl) π d E ℓ

end leanSphincs.QuantumGame.Parallel.Qrpm.Schedule
