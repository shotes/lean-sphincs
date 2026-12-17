module

public import Proof.Qrpm.Multi.BookBase
public import Proof.Qrpm.Multi.FreshIssue
public import Proof.Qrpm.Multi.RequestFactor

@[expose] public section

/-!
# The signing request rule of the joint book

* `scan_bookₙ`: **the window of a fresh request in the joint book.** User `u`'s actual stopped scan
  of its window, at the lifted mark on the joint store, guarded by the global guards, is within the
  bound of `bookₙ` at the journal vector `j`, `r + 1` attempts and residual `cap`, as soon as every
  reachable leaf of the transcript `tr` is within the bound of the journals pushed at `u` by the
  page of `tr`, `r` attempts and the post-request residual `cap'`. The scan pays the per-attempt
  fee `fSign p` (crossings `crossings7ₙ`, guard misses `Guards.misses`), the kept view is
  disclosed to `u` only, and the event shrinks with the page.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.Xmss.Hybrid
  leanSphincs.Quantum.Fibers
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge Spec Private Stopped StaticWave
  StaticWave.Cut _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Core
  _root_.leanSphincs.QuantumGame.Qrpm.Live GraphSigner Security
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey)
  (F : Hw X Z) (t : SpongeKeys X Z) (B : Triple.Registry X Z) (P : ℕ)

/-- **The window of a fresh request of user `u` in the joint book.** -/
theorem scan_bookₙ (hA : Function.Injective A) (hπ : PermGood π 18) (hS : SparseLines π)
    (ht : Thin π) (hn : n ≤ 2 ^ 40) (hFg : dbGrade F ≤ 2 ^ 119)
    (hF' : ∀ h x, x ∉ Guards.guardX π p A T y f t h → F.2.2 x = none)
    (m₀ : Fin n → M) (us : Req → GraphRuntime.Staged.Mark M) {Q : Type}
    (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res) {cap cap' : Q → ℕ}
    {u : Fin n} (hr : Tp.Allows (res cap) u) (hres : res cap' = Tp.step (res cap) u)
    (c : ℝ≥0∞) (h r : ℕ) (m : Req) (z : Word) (j : Fin n → @Journal p.params)
    (L : List Trial.Call) {g : ℕ} {D : QReg}
    {G : List (Base × HashOutput) → SubState (D × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    {ρ : SubState (D × QReg.of (StoreJ p n M))} (hpay : ∀ tr, Payoff (G tr))
    (hρ : letI := p.params; QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) (T u) (y u) f m)
        (window id (base z) (limit p)))) ρ.matrix)
    (hoff : letI := p.params; ∀ b ∈ window id (base z) (limit p),
      F.2.1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none)
    (hg : Pages.GradedJ π p A T y f g ρ) (hT : g + 3 * 2 ^ 104 + 3 * limit p ≤ 2 ^ 156)
    (hfin : letI := p.params; ∀ tr (σ : SubState (D × QReg.of (StoreJ p n M))),
      Trial.Reached (((∅ : Finset (Coord n)), m₀)) π (Guards.first π p A T y f t)
        (Guards.second π p A T y f t) (Book.upd π) (Trial.dinp p (A u) (T u) (y u) f m)
        (liftMark u (us m)) digestLands (Book.initialHist π L) (window id (base z) (limit p)) ρ
        tr σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ (bookₙ π p A T y f F t B P Tp res).bound c
        (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m z tr)) h r cap' σ) :
    (letI := p.params; Trial.scanV (((∅ : Finset (Coord n)), m₀)) π
      (Trial.dinp p (A u) (T u) (y u) f m) (liftMark u (us m)) digestLands false
      (window id (base z) (limit p)) G ρ) ^ (2⁻¹ : ℝ) ≤
      (bookₙ π p A T y f F t B P Tp res).bound c j h (r + 1) cap ρ := by
  let _ := p.params
  refine meterTape_attempt c le_rfl ?_
  refine window_tapes π p A T y f t hA hπ hS ht hn hFg hF' (((∅ : Finset (Coord n)), m₀))
    (fun m' ↦ liftMark u (us m')) Tp hr m z j L (4096 + h * c) (((2 : ℝ≥0∞) ^ 42)⁻¹ + r * fSign p)
    hpay hρ hoff (hg.selected hn u) hT fun tr σ hr' _ ↦ ?_
  have hb := hfin tr σ hr'
  rw [bookₙ_bound, hres] at hb
  exact hb

end leanSphincs.QuantumGame.Multi.Qrpm
