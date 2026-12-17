module

public import Proof.Qrpm.Multi.Twin
public import Proof.Qrpm.Multi.Arithmetic

@[expose] public section

/-!
# The credit of the keyed QRPM cut

With `W` permutation slots (`6 W` physical direct calls of charge `G = 1024`), at most
`t = attempts p n B` signing attempts of all users, each costing at most
`gSign p = 3 G (L + 3 J)` (three cells per hash read, `L + 3 J` reads per attempt, charge `G`,
`J = 2^19`) and retiring with slack `38`, at a zero entry potential the squared amplitude of the
cut is

`S² = (6 G W + G Kp + 38 t) L u`,  `Kp = reads p n B = 3 (t (L + 3 J) + 920)`,  `u = 2^-160`

(`liveCredit`, `credit_le`). The live part is `6 G W L u`; honest work only adds
`(G Kp + 38 t) L u`, with no factor of the number of users in the query term.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped _root_.Quantum
open StaticWave.Cut (wt)
open scoped ENNReal

/-- The charge of one signing attempt is `3 G (L + 3 J)`: `G` per cell read, three cells per
hash read, at most `L + 3 J` hash reads (both profiles have three layers). -/
theorem gSign_three (p : Profile) : gSign p = 3072 * (limit p + 3 * 2 ^ 19) := by
  cases p <;> rfl

/-- **The squared amplitude of the cut**, `(6 G W + G Kp + 38 t) L u`. -/
noncomputable def liveCredit (p : Profile) (n B W : ℕ) : ℝ≥0∞ :=
  liveScale (limit p) * ((6144 * W + 1024 * reads p n B + 38 * attempts p n B : ℕ) : ℝ≥0∞)

/-- The charges of the cut at `6 W` direct calls and at most `t` signing attempts. -/
theorem charge_le (p : Profile) (n B W : ℕ) {r : ℕ} (hr : r ≤ attempts p n B) :
    gDirect * (6 * W) + r * (gSlack + gSign p) ≤
      6144 * W + 1024 * reads p n B + 38 * attempts p n B := by
  set t := attempts p n B
  set a := limit p + 3 * 2 ^ 19
  have h1 : r * (gSlack + gSign p) ≤ t * (38 + 3072 * a) := by
    rw [gSign_three]
    exact Nat.mul_le_mul_right _ hr
  have h0 : gDirect * (6 * W) = 6144 * W := by unfold gDirect; ring
  have h2 : 1024 * reads p n B = 3072 * (t * a) + 3072 * 920 := by
    unfold reads readCount
    ring
  have h3 : t * (38 + 3072 * a) = 38 * t + 3072 * (t * a) := by ring
  omega

/-- **The credit at a zero entry potential** is at most `liveCredit`. -/
theorem credit_le (p : Profile) (n B W : ℕ) {r : ℕ} (hr : r ≤ attempts p n B) {E : Type}
    [Fintype E] (ρ : SubState E) :
    liveScale (limit p) * (0 + ((gDirect * (6 * W) + r * (gSlack + gSign p) : ℕ) :
      ℝ≥0∞) * wt ρ) ≤ liveCredit p n B W := by
  rw [zero_add, liveCredit]
  refine mul_le_mul_right ((mul_le_of_le_one_right zero_le
    (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)).trans ?_) _
  exact Nat.cast_le.mpr (charge_le p n B W hr)

open leanSphincs.QuantumGame.Qrpm.Load
open IPFunctor Private QuantumBridge StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Stopped (Answer wires)
open Keyed (Memo Key load)

section game

variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (m₀ : Finset S × M) (v : (s : S) → D s) (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  {A B C : QReg} {α β : Type} (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (hW : MeasurableSet W)
include hW

/-- **The keyed QRPM scan cut at a zero entry potential.** With `6 W'` direct calls, at most
`t = attempts p n B` signing attempts each of charge `gSign p`, the eager play averaged over the
private words of all keys exceeds the pruned game by at most `√((6 G W' + G Kp + 38 t) L u)`. -/
theorem live_amortized_entry (p : Profile) {nU nB W' : ℕ} (P root : Fin n → Bytes)
    (k k' : X → Z) (π : Equiv.Perm (X × Z)) (Hh : Finset Z) (Hk Hk' : Finset X)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk')
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) (gSign p))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) (6 * W'))
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r) (hrt : r ≤ attempts p nU nB)
    (ρ : SubState (A × HwReg X Z (Finset S × M)))
    (h0 : load (gPot P root k k' π Hh Hk Hk') (fun _ ↦ none) ρ = 0) :
    avg (fun a ↦ (Keyed.play ports (runtimeR m₀) v sg suffix a x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      Keyed.pruned ports (runtimeR m₀) v sg suffix W
        (fun A ↦ clearKey P root k k' π (limit p) A (Finset S × M)) x (fun _ ↦ none) ρ
          ^ (2⁻¹ : ℝ) + liveCredit p nU nB W' ^ (2⁻¹ : ℝ) := by
  refine (live_amortized ports m₀ v sg suffix W hW P root k k' π Hh Hk Hk' (limit p) hP hr hinj h
    hc x hq hs ρ).trans (add_le_add le_rfl (Compare.root_mono ?_))
  rw [h0]
  exact credit_le p nU nB W' hrt ρ

end game

/-- The credit is monotone in the number of slots. -/
theorem liveCredit_mono (p : Profile) (n B : ℕ) {W W' : ℕ} (h : W ≤ W') :
    liveCredit p n B W ≤ liveCredit p n B W' := by
  unfold liveCredit
  gcongr

end leanSphincs.QuantumGame.Multi.Qrpm

end
