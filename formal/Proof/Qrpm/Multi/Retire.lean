module

public import Proof.Qrpm.Multi.Incidence
public import Proof.Quantum.Multi.Twin

@[expose] public section

/-!
# Retirement of the global digest potential at a first keyed request

At a first request for the key `(i, m)` the window of `L` bases of user `i` starting at a uniform
base `w` is cut (`clearKey`: no label of `(i, m)` touched by the live databases, by the actual
hardwire or self-aliased lies in the window). A fixed base belongs to at most `L` of the `2^160`
windows, and the request retires the incidences of `(i, m)` from the **global** potential `gPot`;
the remaining labels of `(i, m)` are at most `2 + 36` (`retire_count`). Summing over the input
diagonal, with `δ = L u`,

`E_w [mass(¬clear(i, m, w), ρ) + δ Φ_t'(ρ)] ≤ δ Φ_t(ρ) + 38 δ wt(ρ)`.

The exclusion sets are arbitrary (the global structural rows); the count `38` has no factor `n`.

* `retire_window_key`: the averaged inequality, in the shape of `Keyed.twin_dir`'s retirement
  hypothesis with `b0 = 38`.
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Spec Private QuantumBridge Stopped StaticWave.Cut _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid Parallel.Amortized
open scoped ENNReal

variable {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))

/-- **The keyed clear event** of a first request for `κ = (i, m)` at the start `w`: no label of
`(i, m)` incident to the live databases or the hardwire, or self-aliased, lies in the window of `L`
bases of user `i` starting at `base w`. -/
def clearKey (L : ℕ) (A : QReg) (N : Type) (κ : Keyed.Key n) (w : Word) :
    Set (A × HwReg X Z N) :=
  {a | ∃ d ∈ touched (P κ.1) (root κ.1) k k' π a.2.1 ∪ touched (P κ.1) (root κ.1) k k' π a.2.2.1 ∪
      aliasLabels (P κ.1) (root κ.1) k k' π κ.2, d ∈ window (Prod.mk κ.2) (base w) L}ᶜ

variable (Hh : Finset Z) (Hk Hk' : Finset X)

/-- **The keyed retirement inequality** for the global potential: at a key not yet requested, the
mean discarded window mass plus the scaled new potential is at most the scaled old potential plus
`38 δ` times the weight, `δ = L / 2^160`. -/
theorem retire_window_key (L : ℕ) {A : QReg} {N : Type} [Fintype N] [DecidableEq N]
    {t : Keyed.Memo (Keyed.Key n)}
    {κ : Keyed.Key n} (ht : t κ = none)
    (hload : ∃ S : Finset Base, #S ≤ 2 ∧
      ∀ b, Hit (P κ.1) (root κ.1) k k' π Hh Hk Hk' (κ.2, b) → b ∈ S)
    (ha : SelfLoad36 (P κ.1) (root κ.1) k k' π) (ρ : SubState (A × HwReg X Z N)) :
    avg (fun w ↦ diagMass (clearKey P root k k' π L A N κ w)ᶜ ρ.matrix +
        (L : ℝ≥0∞) / 2 ^ 160 *
          Keyed.load (gPot P root k k' π Hh Hk Hk') (Function.update t κ (some w)) ρ) ≤
      (L : ℝ≥0∞) / 2 ^ 160 * Keyed.load (gPot P root k k' π Hh Hk Hk') t ρ +
        (L : ℝ≥0∞) / 2 ^ 160 * (38 * wt ρ) := by
  obtain ⟨i, m⟩ := κ
  have hwt : wt ρ = ∑ a, ENNReal.ofReal (ρ.matrix a a).re := by
    classical
    have e := wt_retain Set.univ ρ
    rw [keep_univ] at e
    rw [e]
    simp only [diagMass, Set.indicator_univ]
  rw [hwt]
  simp only [clearKey, compl_compl]
  refine Parallel.Qrpm.Scan.retire_window _ _ _ L m ρ.matrix fun w a ↦ ?_
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _)
    (retire_count Hh Hk Hk' ht w hload ha a.2)
  intro d
  simp only [mem_filter, mem_union]
  exact id

end leanSphincs.QuantumGame.Multi.Qrpm

end
