module

public import Proof.Qrpm.Multi.BookIssue
public import Proof.Qrpm.Multi.Repeat

@[expose] public section

/-!
# A repeated request of one user in the joint book

A memo hit at `(u, m)` reruns user `u`'s signer at the memoized word on its saved page: the actual
scan answers the page digests with no new sample (`Pages.scan_repeat_bookJ`), keeping every
completion of the memory-blind joint event and the weight; the request consumes the residual and
discloses nothing, so the unused forecast head is discarded (`tapes_memo`).

* `memBlind_bookBad7ₙ`: the joint event reads only the databases.
* `repeat_scan_bookₙ`: if every state the repeated scan reaches (book state at the same saved
  list, grade raised by the window reads) has its continuation within the bound of the same
  journal vector at the post-request residual `cap'` and `r` attempts, the repeated scan is within
  the reserve of the current residual `cap` at `r` attempts, with no fee.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short _root_.Quantum.Xmss.Hybrid
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge Spec Private Stopped StaticWave
  StaticWave.Cut _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Core
  _root_.leanSphincs.QuantumGame.Qrpm.Live GraphSigner Security
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey)
  (F : Hw X Z) (t : SpongeKeys X Z) (B : Triple.Registry X Z) (P : ℕ)

/-- **The joint event reads only the databases.** -/
theorem memBlind_bookBad7ₙ (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    Trial.MemBlind
      (bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d) := by
  rintro ⟨D, W, m⟩ ⟨D', W', m'⟩ h1 _
  cases h1
  exact evₙ_blind j d

/-- **A repeated request of user `u` in the joint book**: the repeated scan of its saved page `pg`
consumes the residual, discloses nothing and pays no fee. -/
theorem repeat_scan_bookₙ (m₀ : Fin n → M) (us : Req → GraphRuntime.Staged.Mark M) {Q : Type}
    (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res) {cap cap' : Q → ℕ}
    {u : Fin n} (hr : Tp.Allows (res cap) u) (hres : res cap' = Tp.step (res cap) u)
    (c : ℝ≥0∞) (h r : ℕ) (m : Req) {j : Fin n → @Journal p.params} {L : List Trial.Call}
    {bs : Fin n → List (@Batch p.params)} {pg : @Page p.params}
    (hpg : letI := p.params; pg ∈ (j u).pages)
    {g : ℕ} {D : QReg}
    {G : List (Base × HashOutput) → SubState (D × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    {ρ : SubState (D × QReg.of (StoreJ p n M))} (hpay : ∀ tr, Payoff (G tr))
    (hst : Pages.StateJ π p A T y f t B bs L ρ) (hsav : Pages.SavedJ π p A T y f j L)
    (hg : Pages.GradedJ π p A T y f g ρ)
    (hfin : letI := p.params; ∀ σ : SubState (D × QReg.of (StoreJ p n M)),
      Pages.StateJ π p A T y f t B bs L σ → Pages.GradedJ π p A T y f (g + 3 * limit p) σ →
      G pg.scan σ ^ (2⁻¹ : ℝ) ≤ (bookₙ π p A T y f F t B P Tp res).bound c j h r cap' σ) :
    (letI := p.params; Trial.scanV (((∅ : Finset (Coord n)), m₀)) π
      (Trial.dinp p (A u) (T u) (y u) f pg.msg) (liftMark u (us m)) digestLands false
      (window id (base pg.word) (limit p)) G ρ) ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect (res cap) (@Shared.seenₙ p.params n j)
          fun e ↦ evₙ π p A T y F t j e ρ)
        (Tp.expect (res cap) (@Shared.seenₙ p.params n j) (@price6ₙ p.params n) * wt ρ) (wt ρ)
        (4096 + h * c) (((2 : ℝ≥0∞) ^ 42)⁻¹ + r * fSign p) := by
  let _ := p.params
  have hscan := Pages.scan_repeat_bookJ (((∅ : Finset (Coord n)), m₀))
    (liftMark u (us m)) hst hsav hpg hg hpay
    (Pages.kept_bankOf (D := D) (((∅ : Finset (Coord n)), m₀)) π (fun τ : Tp.Tape (res cap') ↦
      bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j
        (Tp.complete (res cap') τ (Shared.seenₙ j)))
      fun _ ↦ memBlind_bookBad7ₙ π p A T y F t j _)
    (c := Tp.expect (res cap') (Shared.seenₙ j) price6ₙ) (κ := 4096 + h * c)
    (e := ((2 : ℝ≥0∞) ^ 42)⁻¹ + r * fSign p) fun σ hσ hgσ ↦ by
      have hb := hfin σ hσ hgσ
      rw [bookₙ_bound] at hb
      exact hb
  refine (tapes_memo Tp hr (evₙ_mono j ρ) price6ₙ_mono (Shared.seenₙ j) ?_)
  rw [← hres]
  exact hscan

end leanSphincs.QuantumGame.Multi.Qrpm
