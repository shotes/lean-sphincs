module

public import Proof.Qrpm.Parallel.ProjectionSerial
public import Proof.Qrpm.Parallel.Hidden

@[expose] public section

/-!
# The frozen game of a serialized parallel adversary, with the grouped hybrid

The grouped hybrid (`hybrid`) pays exactly the ledger's `groupedRow`, so the frozen game at
`serial P a` is bounded by the first six rows of the ledger from the Book play alone.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost Spec Private Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

/-- The grouped amplitude is the ledger's grouped row. -/
theorem hiddenAmp_eq_groupedRow (p : Profile) (P q : ℕ) :
    hiddenAmp p P q = groupedRow p P q := by
  rw [hiddenAmp, hiddenAmp_search, groupedRow]

variable (p : Profile)

/-- **The frozen game at `serial P a` from the Book play**, for layer blocks satisfying `Grouping`
at every permutation: `√frozen ≤ frozenAmount p P q`. -/
theorem frozen_root_le_play_grouping {P q : ℕ} {a : Parallel.Adversary P Ports}
    (ha : Parallel.Bounded a q p.limit)
    (hg : ∀ π : Equiv.Perm (X × Z), ∃ blk : Round.Blocks X Z (@Joint.Coord p.params) Unit P,
      Round.Grouping (@Values p.params) (fun _ ↦ True) π
        ((∅ : Finset (@Joint.Coord p.params)), ()) blk)
    (hplay : SplitPlay p (Parallel.serial P a) (bookPrice p P q)) :
    avg (Load.frozenWin p (Parallel.serial P a)) ^ (2⁻¹ : ℝ) ≤
      bookRow p P q + unusableRow + contactRow p P q + windowRow p P q + groupedRow p P q +
        projectionRow p :=
  frozen_root_le_play_of p ha
    (fun Pw π R ↦ (hybrid_of π p Pw R keepUs keepUv () (hg π).choose (hg π).choose_spec ha).trans_eq
      (by rw [hiddenAmp_eq_groupedRow])) hplay

end leanSphincs.QuantumGame.Parallel.Qrpm
