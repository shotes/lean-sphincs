module

public import Proof.Qrpm.Parallel.Incidence
public import Proof.Qrpm.Parallel.Twin

@[expose] public section

/-!
# Retirement of the frozen-label potential at a first request

At a first request for `m` the window of `L` bases starting at a uniform base `w` is cut by
`WindowCut.clear`. A fixed base belongs to at most `L` of the `2^160` windows, so the mean window
mass of a basis register is `L u` times the number of labels of `m` it carries: incident to the
live databases, to the actual hardwire or self-aliased. The request retires the incidences of `m`
from the potential, and the remaining labels are at most `2 + 36` (`Scan.retire_count`). Summing
over the input diagonal,

`E_w [mass(¬clear(m, w), σ) + δ Φ_t'(σ)] ≤ δ Φ_t(σ) + 38 δ wt(σ)`,  `δ = L u`.

* `Scan.retire_window`: the averaged inequality for any record sets and grades.
* `scanPot`, `scanCost`: the QRPM potential at the frozen labels of `keys f`, `π` and
  `rootBytes p y`, off the structural rows, and its port charge (eighteen times `PrunedBound.cost`).
* `retire`: the retirement hypothesis of `qrpm_twin` on `Pruning.Good`.
-/

open Finset

namespace leanSphincs.QuantumGame.Parallel.Qrpm

namespace Scan

open Spec Private QuantumBridge Stopped StaticWave.Cut _root_.Quantum _root_.Quantum.Xmss.Hybrid
  leanSphincs.QuantumGame.Qrpm.Load Parallel.Amortized
open scoped ENNReal

theorem window_fst {m : Req} {b : Base} {L : ℕ} {d : Lab} (hd : d ∈ window (Prod.mk m) b L) :
    d.1 = m := by
  obtain ⟨i, -, rfl⟩ := Diagonal.mem_window.mp hd
  rfl

/-- **The averaged retirement inequality.** If every record set carries, among the labels of `m`,
at most the retired grade plus `38`, the mean window mass plus the scaled new potential is at most
the scaled old potential plus `38 δ` times the weight. -/
theorem retire_window {α : Type} [Fintype α] (U : α → Finset Lab) (g : α → ℕ)
    (g' : Word → α → ℕ) (L : ℕ) (m : Req) (σ : Matrix α α ℂ)
    (hc : ∀ w a, #((U a).filter fun d ↦ d.1 = m) + g' w a ≤ g a + 38) :
    avg (fun w ↦ diagMass {a | ∃ d ∈ U a, d ∈ window (Prod.mk m) (base w) L} σ +
        (L : ℝ≥0∞) / 2^160 * mean (g' w) σ) ≤
      (L : ℝ≥0∞) / 2^160 * mean g σ +
        (L : ℝ≥0∞) / 2^160 * (38 * ∑ a, ENNReal.ofReal (σ a a).re) := by
  set δ : ℝ≥0∞ := (L : ℝ≥0∞) / 2^160
  let R : α → Finset Lab := fun a ↦ (U a).filter fun d ↦ d.1 = m
  have hwin : avg (fun w ↦ diagMass {a | ∃ d ∈ U a, d ∈ window (Prod.mk m) (base w) L} σ) ≤
      δ * ∑ a, ((R a).card : ℝ≥0∞) * ENNReal.ofReal (σ a a).re := by
    refine (avg_equiv base
      (fun b ↦ diagMass {a | ∃ d ∈ U a, d ∈ window (Prod.mk m) b L} σ)).trans_le ?_
    have hsub (b : Base) : {a | ∃ d ∈ U a, d ∈ window (Prod.mk m) b L} ⊆
        {a | ∃ d ∈ R a, d ∈ window (Prod.mk m) b L} := by
      rintro a ⟨d, hd, hw⟩
      refine ⟨d, ?_, hw⟩
      rw [mem_filter]
      exact ⟨hd, window_fst hw⟩
    refine (avg_mono fun b ↦ diagMass_mono (hsub b) σ).trans ?_
    have h := avg_diagMass_window_le_size (fun _ ↦ Prod.mk m) R (m := 1)
      (fun _ d ↦ Diagonal.card_fiber_le_one (Prod.mk_right_injective m) d) L σ
    rwa [Nat.cast_one, one_mul] at h
  rw [avg_add]
  refine (add_le_add hwin le_rfl).trans ?_
  rw [← avg_const (T := Word) (δ * ∑ a, ((R a).card : ℝ≥0∞) * ENNReal.ofReal (σ a a).re),
    ← avg_add, ← avg_const (T := Word) (δ * mean g σ + δ * (38 * ∑ a, ENNReal.ofReal (σ a a).re))]
  refine avg_mono fun w ↦ ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ δ
  unfold mean
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← add_mul, ← add_mul, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 38), ← Nat.cast_add,
    ← Nat.cast_add]
  exact mul_le_mul_left ((Nat.cast_le (α := ℝ≥0∞)).mpr (hc w a)) _

end Scan

open _root_.leanSphincs.QuantumGame.Qrpm
open IPFunctor Paths Core GraphLabels Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Parallel.Amortized StaticWave.Cut GraphRuntime.Staged
  GraphRuntime.Staged.Pruning Load
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)

/-- **The potential of the QRPM scan cut**: the incidences of the frozen digest labels of the
messages not yet requested, at the occupied live cells and at the occupied hardwired cells off the
structural rows. -/
noncomputable def scanPot (M : Type) (t : Memo) (s : Store p M) : ℕ :=
  letI := p.params
  Scan.pot P.toList (rootBytes p y) (keys f).1 (keys f).2 π
    (hwH (material p P T) π (keys f).1 (keys f).2 y) (hwK (material p P T) y)
    (hwK' (material p P T) π (keys f).1 (keys f).2 y) t s

/-- **The port charge of the scan potential**: eighteen on a sponge or read port and on a program
off the structural rows, nothing on a structural program or a record. -/
noncomputable def scanCost (M : Type) (_ : Memo) : (Machine p M).Port → ℕ :=
  letI := p.params
  Scan.wCost (hwH (material p P T) π (keys f).1 (keys f).2 y) (hwK (material p P T) y)
    (hwK' (material p P T) π (keys f).1 (keys f).2 y) 18

/-- **The retirement hypothesis of the QRPM twin cut** on the static loads `Pruning.Good`. -/
theorem retire (h : Good π p P T y f) (A : QReg) (t : Memo) (m : Req) (ht : t m = none)
    (ρ : SubState (A × Store p M)) :
    avg (fun w ↦ diagMass (clear π p P y f M A m w)ᶜ ρ.matrix +
        twinScale p * load (scanPot π p P T y f M) (Function.update t m (some w)) ρ) ≤
      twinScale p * load (scanPot π p P T y f M) t ρ + twinScale p * (twinSlack * wt ρ) := by
  let _ := p.params
  obtain ⟨hs, ha, hw⟩ := h
  have hload := hload_of_hwLoad2 (material p P T) hw (root_length p y) m
  have hwt : wt ρ = ∑ a, ENNReal.ofReal (ρ.matrix a a).re := by
    classical
    have e := wt_retain Set.univ ρ
    rw [keep_univ] at e
    rw [e]
    simp only [diagMass, Set.indicator_univ]
  rw [hwt]
  simp only [clear, compl_compl]
  refine Scan.retire_window _ _ _ (limit p) m ρ.matrix fun w a ↦ ?_
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _)
    (Scan.retire_count _ _ _ ht w hload ha a.2)
  intro d
  simp only [mem_filter, mem_union]
  exact id

end leanSphincs.QuantumGame.Parallel.Qrpm
