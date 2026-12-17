module

public import Proof.Qrpm.Parallel.Pairing
public import Proof.Qrpm.Parallel.Play
public import Proof.Qrpm.Parallel.ProjectionGrouped
public import Proof.Qrpm.Parallel.Reduction
public import Proof.Quantum.Budget.Game

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec QuantumBridge Model
open scoped Classical

/-- Each depth unit admits a full direction vector against the same permutation.
The large-work case is handled by the cap on the probability, not a budget hypothesis. -/
theorem secure (p : Profile) (P : ℕ) :
    Secure P Rpm (uniform PermWorld) (permutations P) (permHonest p) p.limit (curve p P) := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  exact public_bound p ha fun hw _ hb ↦ frozen_root_le_play_grouping p hb
    (fun π ↦ ⟨_, Schedule.layerBlock_grouping π _⟩) (split_play p hw hb)

end leanSphincs.QuantumGame.Parallel.Qrpm
