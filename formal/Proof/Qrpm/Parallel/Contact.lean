module

public import Proof.Qrpm.Parallel.Window

@[expose] public section

/-!
# The contact residual after the verifier, in the reverse direction

`qrpm_residual` at the scan potential: the contact residual of the cut game, with the verifier
inside the terminal contact measurement, is bounded by that of the uncut game. The uncut entry
state carries the potential and supplies the discarded diagonal mass; only the terminal
comparison is reversed. The common suffix is the verifier, a contraction. On the static loads
`Pruning.Good`,

`√(residual clear) ≤ √(residual uncut) + √((108 q + 18 Kp + 38 s) L u)`,

the same credit as `window_pruned`, with no product of the number of requests and the number of
queries.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open IPFunctor Paths Core GraphLabels Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Parallel.Amortized StaticWave.Cut GraphRuntime.Staged
  GraphRuntime.Staged.Pruning Load
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) {b : QuantumGame.Adversary Ports} {q : ℕ}

/-- **The contact residual of the cut game.** On the static loads, the contact residual with the
clear projections exceeds the uncut contact residual by at most `√((108 q + 18 Kp + 38 s) L u)` in
amplitude, for an adversary with `q` scalar queries and at most `s = p.limit` signing requests. -/
theorem contact_gentle (h : Good π p P T y f) (hb : QuantumGame.Bounded b q p.limit) :
    residual π p P T y f us uv m₀ b (clear π p P y f M) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) ≤
      residual π p P T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) +
        scanCredit p q ^ (2⁻¹ : ℝ) := by
  refine (qrpm_residual π p P T y f us uv m₀ (scanPot π p P T y f M) (scanCost π p P T y f M) hb
    (scan_growth π p P T y f m₀ h.1) (scan_direct π p P T y f)
    (fun t m w _ A ↦ scan_sign π p P T y f us t m w A)
    (fun A t m ht ρ ↦ retire π p P T y f h A t m ht ρ)).trans
    (add_le_add le_rfl (Compare.root_mono ?_))
  rw [entry_load]
  exact credit_le p q _

end leanSphincs.QuantumGame.Parallel.Qrpm
