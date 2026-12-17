module

public import Proof.Qrpm.Parallel.ReadCost

@[expose] public section

/-!
# The amortized window cut of the scalar QRPM program

`qrpm_pruned` at the scan potential of the frozen digest labels. With `q` scalar queries and
`s = p.limit` requests the compiled program makes `6 q` direct calls of charge `18`, every request
costs `54 (L + numLayers 2^19) ≤ 18 Kp / s` and retires with slack `38`, and the entry potential is
zero. Thus, on the static loads `Pruning.Good`,

`√(E compressed) ≤ √prunedAt + √((108 q + 18 Kp + 38 s) L u)`,  `Kp = graphReads p`, `u = 2^-160`,

with no product of the number of requests and the number of queries.

* `scanCredit`: the squared amplitude `(108 q + 18 Kp + 38 s) L u`.
* `credit_le`: the credit of `qrpm_pruned` at a zero entry potential is at most `scanCredit`.
* `window_pruned`: compressed to pruned.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open IPFunctor Paths Core GraphLabels GraphCost Spec Private Stopped StaticWave
  StaticWave.GraphSigner QuantumBridge Security Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Parallel.Amortized StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning Load
open scoped Classical ENNReal

/-- **The scan credit** `(108 q + 18 Kp + 38 s) L u` of `q` scalar queries. -/
noncomputable def scanCredit (p : Profile) (q : ℕ) : ℝ≥0∞ :=
  (limit p : ℝ≥0∞) / 2^160 * ((108 * q + 18 * graphReads p + 38 * p.limit : ℕ) : ℝ≥0∞)

theorem charge_le (p : Profile) (q : ℕ) :
    twinDirect * (6 * q) + p.limit * (twinSlack + twinSign p) ≤
      108 * q + 18 * graphReads p + 38 * p.limit := by
  let _ := p.params
  unfold graphReads twinDirect twinSlack twinSign
  nlinarith [Nat.zero_le (p.limit * (limit p + numLayers * 2 ^ 19))]

/-- The credit of the amortized comparison at a zero entry potential. -/
theorem credit_le (p : Profile) (q : ℕ) {E : Type} [Fintype E] (ρ : SubState E) :
    twinScale p * (0 + ((twinDirect * (6 * q) + p.limit * (twinSlack + twinSign p) : ℕ) : ℝ≥0∞) *
      wt ρ) ≤ scanCredit p q := by
  rw [zero_add, scanCredit]
  refine mul_le_mul_right ((mul_le_of_le_one_right zero_le
    (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)).trans ?_) _
  exact Nat.cast_le.mpr (charge_le p q)

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) {b : QuantumGame.Adversary Ports} {q : ℕ}

/-- **Compressed to pruned.** On the static loads, the eager compressed game exceeds the pruned
game by at most `√((108 q + 18 Kp + 38 s) L u)` in amplitude, for an adversary with `q` scalar
queries and at most `s = p.limit` signing requests on every path. -/
theorem window_pruned (h : Good π p P T y f) (hb : QuantumGame.Bounded b q p.limit) :
    avg (compressed π p P T y f us uv m₀ b) ^ (2⁻¹ : ℝ) ≤
      prunedAt π p P T y f us uv m₀ b ^ (2⁻¹ : ℝ) + scanCredit p q ^ (2⁻¹ : ℝ) := by
  refine (qrpm_pruned π p P T y f us uv m₀ (scanPot π p P T y f M) (scanCost π p P T y f M) hb
    (scan_growth π p P T y f m₀ h.1) (scan_direct π p P T y f)
    (fun t m w _ A ↦ scan_sign π p P T y f us t m w A)
    (fun A t m ht ρ ↦ retire π p P T y f h A t m ht ρ)).trans
    (add_le_add le_rfl (Compare.root_mono ?_))
  rw [entry_load]
  exact credit_le p q _

end leanSphincs.QuantumGame.Parallel.Qrpm
