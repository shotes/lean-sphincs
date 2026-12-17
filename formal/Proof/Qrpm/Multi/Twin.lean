module

public import Proof.Qrpm.Multi.Retire
public import Proof.Qrpm.Multi.ScanGrowth

@[expose] public section

/-!
# The keyed QRPM twin cut of a tagged scalar expansion

`Keyed.twin_dir` on the hardwired record runtime `runtimeR m₀` of any record coordinates `S` and
memory `M` (in particular the global tagged coordinates of all users), with

* the keyed clear family `clearKey` of the frozen digest labels of all users,
* the global potential `gPot` at the incidence weights of the keys not yet requested, off
  arbitrary exclusion sets `Hh, Hk, Hk'` (the global structural rows),
* the port charge `Scan.wCost Hh Hk Hk' G`, `G = 1024`: `G` on every sponge and read port and on
  a program off the exclusion sets, nothing on an excluded program or a record,

at the charges `(G, cs, 38)` and the scale `L u`, `u = 2^-160`. In both directions the uncut
state carries the potential; only the terminal comparison is oriented.

The static side conditions are collected in `CutReady`: global rate injection and cap load
`G` of the digest labels of all users (`DigestLoad1024`), at most two incident bases per key for
the exclusion sets, and the local `SelfLoad36` of every user. These are the conditions on the
reference coordinates paid by `E_cut`; the proof tracks the actual adaptive reads separately.

* `ScanGrowth.gPot_growth`: on `DigestLoad1024` the potential grows by at most the charge at
  every port; `wCost_le_gDirect`: a direct call costs `G`.
* `live_retire`: the retirement hypothesis of the twin, with slack `38`.
* `live_twin`: the comparison in either direction; `live_fwd`, `live_rev`.
* `live_amortized`: from any state, the eager play exceeds the pruned game by at most
  `√(L u (Φ(ρ) + (G q + r (38 + cs)) wt ρ))` in amplitude.
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open IPFunctor Spec Private QuantumBridge Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open StaticWave.Cut (Twin wt)
open Parallel.Amortized (Dir)
open Stopped (Answer wires)
open Keyed (Memo Key load)
open scoped ENNReal

/-- The scale `δ = L u` of the potential. -/
noncomputable abbrev liveScale (L : ℕ) : ℝ≥0∞ := (L : ℝ≥0∞) / 2 ^ 160

section ready

variable {n : ℕ} (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
  (Hh : Finset Z) (Hk Hk' : Finset X)

/-- **The static side conditions of the cut**, on the reference coordinates of all users: global
cap load `G = 1024`, at most two incident bases per key for the exclusion sets, and the local
self-load thirty-six of every user. -/
structure CutReady : Prop where
  digest : DigestLoad1024 P root k k' π
  hw : ∀ κ : Key n, ∃ S : Finset Base, #S ≤ 2 ∧
    ∀ b, Hit (P κ.1) (root κ.1) k k' π Hh Hk Hk' (κ.2, b) → b ∈ S
  self : ∀ i, SelfLoad36 (P i) (root i) k k' π

end ready

variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (m₀ : Finset S × M)

section hyps

variable {P root : Fin n → Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)} {Hh : Finset Z}
  {Hk Hk' : Finset X}

/-- **The retirement hypothesis of the keyed twin.** -/
theorem live_retire (h : CutReady P root k k' π Hh Hk Hk') (L : ℕ) (A : QReg)
    (t : Memo (Key n)) (κ : Key n) (ht : t κ = none)
    (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    avg (fun w ↦ diagMass (clearKey P root k k' π L A (Finset S × M) κ w)ᶜ ρ.matrix +
        liveScale L * load (gPot P root k k' π Hh Hk Hk') (Function.update t κ (some w)) ρ) ≤
      liveScale L * load (gPot P root k k' π Hh Hk Hk') t ρ + liveScale L * (gSlack * wt ρ) :=
  retire_window_key P root k k' π Hh Hk Hk' L ht (h.hw κ) (h.self κ.1) ρ

end hyps

variable (v : (s : S) → D s) (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  {A B C : QReg} {α β : Type}

/-- **The keyed QRPM twin cut**, in either direction. With at most `q` direct calls and `r`
signing requests on every path, each signing block costing at most `cs`, the squared discrepancy
grows by at most `L u (Φ_t(ρ) + (G q + r (38 + cs)) wt ρ)`, on the uncut `ρ`. -/
theorem live_twin (dir : Dir) (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (F : α → SubState (B × HwReg X Z (Finset S × M)) → ℝ≥0∞)
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → dir.Cmp (F a ρ) (F a σ) ε)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × HwReg X Z (Finset S × M))) {ε : ℝ≥0∞}
    (hε : Twin ρ σ ε) :
    dir.Cmp (Keyed.award ports (runtimeR m₀) v sg (fun _ _ _ ↦ Set.univ) F x t ρ)
      (Keyed.award ports (runtimeR m₀) v sg (fun A ↦ clearKey P root k k' π L A (Finset S × M))
        F x t σ)
      (ε + liveScale L * (load (gPot P root k k' π Hh Hk Hk') t ρ +
        ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) :=
  Keyed.twin_dir ports (runtimeR m₀) v sg (fun A ↦ clearKey P root k k' π L A (Finset S × M)) F
    (gPot P root k k' π Hh Hk Hk') (fun _ ↦ Parallel.Qrpm.Scan.wCost Hh Hk Hk' gDirect)
    (liveScale L)
    dir hF (fun t ↦ gPot_growth Hh Hk Hk' hP hr hinj h.digest m₀ t)
    (fun _ _ ↦ wCost_le_gDirect Hh Hk Hk' _)
    (fun _ u m w _ A ↦ hc w u m A) (fun A t κ ht ρ ↦ live_retire h L A t κ ht ρ) x hq
    (fun _ ↦ hs) t ρ σ hε

/-- `live_twin` in the uncut-to-cut direction. -/
theorem live_fwd (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (F : α → SubState (B × HwReg X Z (Finset S × M)) → ℝ≥0∞)
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a ρ ^ (2⁻¹ : ℝ) ≤ F a σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × HwReg X Z (Finset S × M))) {ε : ℝ≥0∞}
    (hε : Twin ρ σ ε) :
    Keyed.award ports (runtimeR m₀) v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) ≤
      Keyed.award ports (runtimeR m₀) v sg (fun A ↦ clearKey P root k k' π L A (Finset S × M))
        F x t σ ^ (2⁻¹ : ℝ) +
      (ε + liveScale L * (load (gPot P root k k' π Hh Hk Hk') t ρ +
        ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  live_twin ports m₀ v sg .fwd P root k k' π Hh Hk Hk' L F hF hP hr hinj h hc x hq hs t ρ σ hε

/-- `live_twin` in the cut-to-uncut direction. The potential stays on the uncut `ρ`. -/
theorem live_rev (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (F : α → SubState (B × HwReg X Z (Finset S × M)) → ℝ≥0∞)
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a σ ^ (2⁻¹ : ℝ) ≤ F a ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × HwReg X Z (Finset S × M))) {ε : ℝ≥0∞}
    (hε : Twin ρ σ ε) :
    Keyed.award ports (runtimeR m₀) v sg (fun A ↦ clearKey P root k k' π L A (Finset S × M))
        F x t σ ^ (2⁻¹ : ℝ) ≤
      Keyed.award ports (runtimeR m₀) v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) +
      (ε + liveScale L * (load (gPot P root k k' π Hh Hk Hk') t ρ +
        ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  live_twin ports m₀ v sg .rev P root k k' π Hh Hk Hk' L F hF hP hr hinj h hc x hq hs t ρ σ hε

variable (suffix : α → QComp (recHwSpec X Z S M) B C β) [MeasurableSpace β] (W : Set β)
  (hW : MeasurableSet W)
include hW

/-- **The keyed QRPM amortized window bound.** The eager play from `ρ`, averaged over the private
words of all keys, exceeds the pruned game by at most `√(L u (Φ(ρ) + (G q + r (38 + cs)) wt ρ))`
in amplitude. -/
theorem live_amortized (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    avg (fun a ↦ (Keyed.play ports (runtimeR m₀) v sg suffix a x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      Keyed.pruned ports (runtimeR m₀) v sg suffix W
        (fun A ↦ clearKey P root k k' π L A (Finset S × M)) x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
        (liveScale L * (load (gPot P root k k' π Hh Hk Hk') (fun _ ↦ none) ρ +
          ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  Keyed.amortized_gen ports (runtimeR m₀) v sg (fun A ↦ clearKey P root k k' π L A (Finset S × M))
    (gPot P root k k' π Hh Hk Hk') (fun _ ↦ Parallel.Qrpm.Scan.wCost Hh Hk Hk' gDirect)
    (liveScale L)
    suffix W hW (fun t ↦ gPot_growth Hh Hk Hk' hP hr hinj h.digest m₀ t)
    (fun _ _ ↦ wCost_le_gDirect Hh Hk Hk' _)
    (fun _ u m w _ A ↦ hc w u m A) (fun A t κ ht ρ ↦ live_retire h L A t κ ht ρ) x hq
    (fun _ ↦ hs) ρ

end leanSphincs.QuantumGame.Multi.Qrpm

end
