module

public import Proof.Qrpm.Parallel.Retire
public import Proof.Qrpm.Assembly.PrunedBound

@[expose] public section

/-!
# Growth of the scan potential along the honest and adversarial paths

The hypotheses of `qrpm_twin` at the scan potential `scanPot` and its charge `scanCost`:

* `scan_growth`: under `HStatic18` every incidence weight is at most eighteen, so the potential
  grows by at most eighteen per physical quantum call or read, by nothing at a record or at a program of a
  structural row (which overwrites only an excluded hardwired cell and empties a live cell).
* `scan_direct`: a direct call costs `twinDirect = 18`.
* `publish_cost_le`, `scan_sign`: a realized signature, repeat or not, reads at most
  `3 (L + numLayers 2^19)` times and installs only structural rows, so it costs at most
  `twinSign p = 54 (L + numLayers 2^19)`. No assumption that the signer is free.
* `entry_load`: setup installs only structural rows, so the entry state has potential `0`.
-/

open Finset

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open IPFunctor Paths Core GraphLabels Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Parallel.Amortized StaticWave.Cut GraphRuntime.Staged
  GraphRuntime.Staged.Pruning Load
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (m₀ : M)

theorem scanCost_eq (t : Memo) (i : (Machine p M).Port) :
    scanCost π p P T y f M t i = 18 * (letI := p.params; cost π (material p P T) y f M i) := rfl

/-- The scan charge is free on records and on the structural programs of the actual path. -/
theorem scanCost_zeroOnPath (t : Memo) :
    letI := p.params
    ZeroOnPath M (scanCost π p P T y f M t) π (material p P T) y f := by
  let _ := p.params
  have hz := free_path π (material p P T) y f M
  refine ⟨fun R ↦ ?_, fun r x ↦ ?_, fun r x ↦ ?_, fun r x ↦ ?_⟩ <;> rw [scanCost_eq]
  · rw [hz.record R]
  · rw [hz.programH r x]
  · rw [hz.programK r x]
  · rw [hz.programK' r x]

/-- **The potential grows by the scan charge**, under `HStatic18`. -/
theorem scan_growth (hs : HStatic18 P.toList (rootBytes p y) (keys f).1 (keys f).2 π) (t : Memo) :
    Prior.Growth (Pruning.oracle p m₀) (scanPot π p P T y f M t) (scanCost π p P T y f M t) := by
  let _ := p.params
  exact Scan.growth _ _ _ (Scan.weights_le Vector.length_toList (root_length p y) hs t) (∅, m₀)

/-- A direct call costs eighteen. -/
theorem scan_direct (t : Memo) (i : SpongePort) :
    scanCost π p P T y f M t (.inl (.inl (.inl i))) ≤ twinDirect := le_rfl

/-- **A realized signature costs at most `3 r (L + numLayers 2^19)`** in a ledger free on the
records and the structural programs of the actual path, when every read port costs at most `r`. -/
theorem publish_cost_le {κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ}
    (hκ : letI := p.params; ZeroOnPath M κ π (material p P T) y f) {r : ℕ}
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (R : Bases) (m : Req) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (publishSign π p P T R us m B)) (portCharge κ) ((3 * r) * (limit p + numLayers * 2^19)) := by
  let _ := p.params
  have h : scanCutoff p = limit p := by cases p <;> rfl
  rw [← h]
  exact publishing_cost κ _ _ _ _ _ _ _ hκ.record
    (fun x ↦ ask_charge _ κ hr π (us m) B x)
    (fun _ _ ↦ install_path_cost π p P T B y f hκ _)

/-- **Every signing request costs at most `twinSign p`**, a repeat included. -/
theorem scan_sign (t : Memo) (m : Req) (w : Word) (A : QReg) :
    IFreeM.IsChargeBound (realizeT (world p T y f) (issue π p P T us w m A))
      (portCharge (scanCost π p P T y f M t)) (twinSign p) := by
  let _ := p.params
  have h := publish_cost_le π p P T y f us (scanCost_zeroOnPath π p P T y f t) (r := 18)
    (fun _ ↦ le_rfl) (fun _ ↦ w) m A
  exact h.mono (le_of_eq rfl)

/-- Every incidence weight is at most the number of labels. -/
theorem weights_le_card (P root : Bytes) (k k' : X → Z) (t : Memo) :
    (Scan.weights P root k k' π t).Le (Fintype.card Lab) := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only [Scan.weights, Scan.fiberWeights] <;>
    exact card_le_univ _

/-- **The entry state has potential zero**: setup installs only structural rows. -/
theorem entry_load :
    load (A := U) (E := (Pruning.oracle p m₀).D) (scanPot π p P T y f M) (fun _ ↦ none)
      (entry π p P T y f m₀) = 0 := by
  let _ := p.params
  have hg := FullPrior.growth (hwH (material p P T) π (keys f).1 (keys f).2 y)
    (hwK (material p P T) y) (hwK' (material p P T) π (keys f).1 (keys f).2 y)
    ((∅ : Finset Paths.Joint.Coord), m₀)
  have hentry := Cut.growth_run (ρ := (SubState.basis ()).prod (Pruning.oracle p m₀).init)
    (t := 0) hg (setup_cost π p P T y f M)
    (FullPrior.supportedOn_init _ _ _ (∅, m₀) (SubState.basis ()).matrix) ()
  refine mean_eq_zero_of_supp (hentry.imp fun a ha ↦ ?_)
  have h0 : FullPrior.fullGrade (hwH (material p P T) π (keys f).1 (keys f).2 y)
      (hwK (material p P T) y) (hwK' (material p P T) π (keys f).1 (keys f).2 y) a.2 = 0 :=
    Nat.le_zero.mp ha
  have hle := Scan.weightGrade_le_mul (hwH (material p P T) π (keys f).1 (keys f).2 y)
    (hwK (material p P T) y) (hwK' (material p P T) π (keys f).1 (keys f).2 y)
    (weights_le_card π P.toList (rootBytes p y) (keys f).1 (keys f).2 (fun _ ↦ none)) a.2
  rw [h0, Nat.mul_zero] at hle
  exact hle

end leanSphincs.QuantumGame.Parallel.Qrpm
