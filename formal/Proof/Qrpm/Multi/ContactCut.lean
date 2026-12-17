module

public import Proof.Qrpm.Multi.LiveCredit
public import Proof.Qrpm.Assembly.ShadowResidual

@[expose] public section

/-!
# The contact residual of the keyed QRPM cut, in the reverse direction

The contact residual of a tagged scalar expansion is the keyed award whose terminal payoff is the
weight of a contact set `J` after the judge (`keyedResidual`). The keyed twin in the cut-to-uncut
direction bounds the residual with the clear projections by the uncut residual: the uncut state
carries the potential and supplies the discarded diagonal mass, the judge is a common
contraction, and only the terminal comparison is reversed.

* `contact_twin`: from any pair of twin states and any memo.
* `contact_cut`: from a common state, `√(residual clear) ≤ √(residual uncut) + √(credit)`.
* `contact_cut_entry`: at a zero entry potential, `6 W` direct calls and at most `t` attempts,
  `√(residual clear) ≤ √(residual uncut) + √((6 G W + G Kp + 38 t) L u)`, `G = 1024`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open IPFunctor Spec Private QuantumBridge Stopped StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open StaticWave.Cut (Twin wt)
open Stopped (Answer wires)
open Keyed (Memo Key load)
open GraphRuntime.Staged.Pruning (keepPay)
open scoped ENNReal

variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} {M : Type} [Fintype M]
  [DecidableEq M] {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (m₀ : Finset S × M) (v : (s : S) → D s) (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  {A B C : QReg} {α β : Type} (judge : α → QComp (recHwSpec X Z S M) B C β)
  (J : Set (HwReg X Z (Finset S × M)))

/-- **The keyed contact residual**: the keyed award of the clear family `G` whose terminal payoff
is the weight of `J` after the judge. -/
noncomputable def keyedResidual (G : ∀ A : QReg, Key n → Word → Set (A × HwReg X Z (Finset S × M)))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × HwReg X Z (Finset S × M))) : ℝ≥0∞ :=
  Keyed.award ports (runtimeR m₀) v sg G (fun a ↦ keepPay (runtimeR m₀) (judge a) J) x t ρ

/-- The contact payoff after the judge is gentle in the reverse direction. -/
theorem keepPay_twin (a : α) (ρ σ : SubState (B × HwReg X Z (Finset S × M))) {ε : ℝ≥0∞}
    (h : Twin ρ σ ε) :
    keepPay (runtimeR m₀) (judge a) J σ ^ (2⁻¹ : ℝ) ≤
      keepPay (runtimeR m₀) (judge a) J ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ) :=
  Cut.twin_final ((runtimeR m₀).run₂ .instruments (judge a)) {x | x.2 ∈ J} h

/-- **The contact residual twin**: the residual with the clear projections from `σ` exceeds the
uncut residual from its twin `ρ` by the keyed credit on `ρ`. -/
theorem contact_twin (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × HwReg X Z (Finset S × M))) {ε : ℝ≥0∞}
    (hε : Twin ρ σ ε) :
    keyedResidual ports m₀ v sg judge J (fun A ↦ clearKey P root k k' π L A (Finset S × M)) x t σ
        ^ (2⁻¹ : ℝ) ≤
      keyedResidual ports m₀ v sg judge J (fun _ _ _ ↦ Set.univ) x t ρ ^ (2⁻¹ : ℝ) +
      (ε + liveScale L * (load (gPot P root k k' π Hh Hk Hk') t ρ +
        ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  live_rev ports m₀ v sg P root k k' π Hh Hk Hk' L _
    (fun a _ _ _ he ↦ keepPay_twin m₀ judge J a _ _ he) hP hr hinj h hc x hq hs t ρ σ hε

/-- **The contact cut from a common state.** -/
theorem contact_cut (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (Hh : Finset Z) (Hk Hk' : Finset X) (L : ℕ)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk') {cs : ℕ}
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) cs)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    keyedResidual ports m₀ v sg judge J (fun A ↦ clearKey P root k k' π L A (Finset S × M)) x
        (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) ≤
      keyedResidual ports m₀ v sg judge J (fun _ _ _ ↦ Set.univ) x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
      (liveScale L * (load (gPot P root k k' π Hh Hk Hk') (fun _ ↦ none) ρ +
        ((gDirect * q + r * (gSlack + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have H := contact_twin ports m₀ v sg judge J P root k k' π Hh Hk Hk' L hP hr hinj h hc x hq hs
    (fun _ ↦ none) ρ ρ (Twin.refl ρ)
  rwa [zero_add] at H

/-- **The contact cut at a zero entry potential**, with `6 W` direct calls, at most
`t = attempts p n B` signing attempts and the signing charge `gSign p`. -/
theorem contact_cut_entry (p : Profile) {nU nB W : ℕ} (P root : Fin n → Bytes) (k k' : X → Z)
    (π : Equiv.Perm (X × Z)) (Hh : Finset Z) (Hk Hk' : Finset X)
    (hP : ∀ i, (P i).length = N) (hr : ∀ i, (root i).length = N) (hinj : Function.Injective P)
    (h : CutReady P root k k' π Hh Hk Hk')
    (hc : ∀ (w : Word) u m A, IFreeM.IsChargeBound (realizeT v (sg w u m A))
      (portCharge (Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) gDirect)) (gSign p))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) (6 * W))
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) r) (hrt : r ≤ attempts p nU nB)
    (ρ : SubState (A × HwReg X Z (Finset S × M)))
    (h0 : load (gPot P root k k' π Hh Hk Hk') (fun _ ↦ none) ρ = 0) :
    keyedResidual ports m₀ v sg judge J
        (fun A ↦ clearKey P root k k' π (limit p) A (Finset S × M)) x (fun _ ↦ none) ρ
        ^ (2⁻¹ : ℝ) ≤
      keyedResidual ports m₀ v sg judge J (fun _ _ _ ↦ Set.univ) x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
      liveCredit p nU nB W ^ (2⁻¹ : ℝ) := by
  refine (contact_cut ports m₀ v sg judge J P root k k' π Hh Hk Hk' (limit p) hP hr hinj h hc x hq
    hs ρ).trans (add_le_add le_rfl (Compare.root_mono ?_))
  rw [h0]
  exact credit_le p nU nB W hrt ρ

end leanSphincs.QuantumGame.Multi.Qrpm

end
