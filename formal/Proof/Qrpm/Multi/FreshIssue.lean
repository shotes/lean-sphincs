module

public import Proof.Qrpm.Multi.BookTransfer
public import Proof.Qrpm.Multi.RequestFee
public import Proof.Qrpm.Multi.Port

@[expose] public section

/-!
# The window of a fresh request of one user against the joint forecast

A fresh request of user `u` at message `m` with word `w` scans `u`'s window of `limit p` digest
calls on the joint store. Against the joint event `bookBad7ₙ … F t j d` of the journal vector `j`
and the joint rate `price6ₙ`, both completed by the same tape of a forecast `Tp : Tapes n View`:

* `seen_pushAt_page`: the disclosures after the page of a transcript are the old ones pushed at
  `u` by its kept view (nothing on exhaustion), `pushKept`.
* `window_tapes`: the actual stopped scan of the window, guarded sequentially by the global guards
  `Guards.first`, `Guards.second` (history `Book.initialHist L`, update `Book.upd`), is within
  `reserve (Tp.expect r (seen j) (mass B7 j)) (Tp.expect r (seen j) price6ₙ · wt) wt k
  (err + fSign p)`
  as soon as every reachable leaf is within the reserve of the pushed journal vector at the
  post-request residual `Tp.step r u`. The crossings are `crossings7ₙ`, the guard misses
  `Guards.misses`, the event shrinks with the page (`bookBad7ₙ_anti_pages`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.Xmss.Hybrid
  leanSphincs.Quantum.Fibers
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge Spec Private Stopped StaticWave
  StaticWave.Cut _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Core
  _root_.leanSphincs.QuantumGame.Qrpm.Live GraphSigner Security
open scoped ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ} (A : Fin n → Word) (T : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The disclosures after a page**: pushed at its owner by the kept view of its transcript. -/
theorem seen_pushAt_page (j : Fin n → @Journal p.params) (u : Fin n) (m : Req) (w : Word)
    (tr : List (Base × HashOutput)) :
    letI := p.params
    (fun i ↦ (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr) i).seen) =
      pushKept digestLands outputKept (fun i ↦ (j i).seen) u tr := by
  let _ := p.params
  funext i
  by_cases hi : i = u
  · subst hi
    rw [Pages.seen_pushAt_self, pushKept, Function.update_self]
    rfl
  · rw [Pages.seen_pushAt_ne j hi, pushKept, Function.update_of_ne hi]

/-- **The window of a fresh request of user `u`, against the joint forecast.** -/
theorem window_tapes (hA : Function.Injective A) (hπ : PermGood π 18) (hS : SparseLines π)
    (ht : Thin π) (hn : n ≤ 2 ^ 40) {F : Hw X Z} (hFg : dbGrade F ≤ 2 ^ 119)
    (hF' : ∀ h x, x ∉ Guards.guardX π p A T y f t h → F.2.2 x = none)
    (m₀ : Finset S × M) {D : QReg} (us : Req → GraphRuntime.Staged.Mark M)
    (Tp : Tapes n (@ForsPrice.View p.params)) {r : Tp.Res} {u : Fin n} (hr : Tp.Allows r u)
    (m : Req) (w : Word) (j : Fin n → @Journal p.params) (L : List Trial.Call) (k err : ℝ≥0∞)
    {g : ℕ} {G : List (Base × HashOutput) → SubState (D × Live.State X Z S M) → ℝ≥0∞}
    {ρ : SubState (D × Live.State X Z S M)} (hpay : ∀ tr, Payoff (G tr))
    (hρ : letI := p.params; QuerySupportedOn Prod.snd
      (Trial.FreshAll (Trial.cells (Trial.dinp p (A u) (T u) (y u) f m)
        (window id (base w) (limit p)))) ρ.matrix)
    (hoff : letI := p.params; ∀ b ∈ window id (base w) (limit p),
      F.2.1 (Trial.inState (Trial.dinp p (A u) (T u) (y u) f m b)).1 = none)
    (hg : Trial.Graded π p (material p (A u) (T u)) (y u) f g ρ)
    (hT : g + 3 * limit p ≤ 2 ^ 156)
    (hG : letI := p.params; ∀ tr (σ : SubState (D × Live.State X Z S M)),
      Trial.Reached m₀ π (Guards.first π p A T y f t) (Guards.second π p A T y f t) (Book.upd π)
        (Trial.dinp p (A u) (T u) (y u) f m) (us m) digestLands (Book.initialHist π L)
        (window id (base w) (limit p)) ρ tr σ →
      Trial.Graded π p (material p (A u) (T u)) (y u) f (2 ^ 156) σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r u)
            (fun i ↦ (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr) i).seen)
            fun e ↦ mass (bookBad7ₙ (M := Finset S × M) π p A T y F t
              (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr)) e) σ)
          (Tp.expect (Tp.step r u)
            (fun i ↦ (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr) i).seen)
            price6ₙ * wt σ) (wt σ) k err) :
    letI := p.params
    Trial.scanV m₀ π (Trial.dinp p (A u) (T u) (y u) f m) (us m) digestLands
      false (window id (base w) (limit p)) G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r (fun i ↦ (j i).seen)
          fun e ↦ mass (bookBad7ₙ (M := Finset S × M) π p A T y F t j e) ρ)
        (Tp.expect r (fun i ↦ (j i).seen) price6ₙ * wt ρ) (wt ρ) k (err + fSign p) := by
  let _ := p.params
  have hlim : limit p ≤ 2 ^ 20 := limit_le p
  have hlen : (window id (base w) (limit p)).length ≤ limit p := by
    rw [Trial.length_window]
  refine tapes_fresh_fSign m₀ π (Guards.first π p A T y f t) (Guards.second π p A T y f t)
    (Book.upd π) (Trial.dinp p (A u) (T u) (y u) f m) (us m) digestLands p
    (material p (A u) (T u)) (y u) f Tp (view := outputKept) fibers_landedHit hr
    (fun e ↦ bookBad7ₙ (M := Finset S × M) π p A T y F t j e)
    (fun tr e ↦ bookBad7ₙ (M := Finset S × M) π p A T y F t
      (Shared.pushAt j u (DeployTrial.page π p (A u) (T u) (y u) f t m w tr)) e)
    (fun tr _ ↦ bookBad7ₙ_anti_pages fun i _ hx ↦ Shared.mem_pushAt_pages.mpr (.inr hx))
    price6ₙ price6ₙ_mono (fun i ↦ (j i).seen) k err le_rfl le_rfl
    (window id (base w) (limit p)) hlen (Book.initialHist π L) hpay
    (Trial.cells_nodup p (A u) (T u) (y u) f m w (hlim.trans (by norm_num))) hρ hg
    (by rw [Trial.length_window]; exact hT)
    (Guards.misses π p A T y f t hn u m₀ _ ht le_rfl _)
    (fun _ _ h ↦ mass_subset _ ρ (shadow7ₙ_mono h))
    (fun tr e hsub ↦ crossings7ₙ hA hπ hS hFg hF' m₀ (us m) u m w j tr e
      (fun b hb ↦ hoff b (hsub b hb)) le_rfl) fun tr σ hr' hσ ↦ ?_
  rw [← seen_pushAt_page π p A T y f t j u m w tr]
  exact hG tr σ hr' hσ

end leanSphincs.QuantumGame.Multi.Qrpm
