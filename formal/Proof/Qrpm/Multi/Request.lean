module

public import Proof.Qrpm.Multi.Trajectory

@[expose] public section

/-!
# A signing request of one user against the forecast

The three outcomes of a request of user `i` at the residual `r` of a forecast `Tp : Tapes N V`,
each consuming the residual (`Tp.step r i`), with the bank `Tp.expect r d (mass (B ·))` and the
rate `Tp.expect r d ε` under the same completion:

* `tapes_fresh`: a fresh key memo runs the **actual** stopped scan `scanV` through all rejections
  and the first landing, or all misses. Guarding it sequentially (`Trial.scanG_cut`) costs
  `|bs| (√γ₁ + √γ₂)`; the guarded scan is the stopped reserve of `scanG_tapes`. The kept view
  is disclosed to `i`, a failed search discloses nothing (`pushKept_none`).
* `tapes_repeat`: a repeat answers from the memo on its page with no new sample
  (`scan_repeat_reserveC`); the unused head of the forecast is discarded (`Tapes.memo`).
* `tapes_memo`: any other attempt that discloses nothing, e.g. a failed signature, consumes the
  residual at no cost.

`tapes_fresh_fee` states the fresh rule with one per-attempt amplitude fee bounding the crossings,
witnesses and guards of the window.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open Matrix leanSphincs.QuantumGame.StaticWave leanSphincs.QuantumGame.StaticWave.Cut
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid _root_.leanSphincs.QuantumGame.Qrpm.Live leanSphincs.QuantumBridge
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.Trial
  leanSphincs.QuantumGame.Stopped leanSphincs.Spec leanSphincs.QuantumGame.Private
  _root_.leanSphincs.QuantumGame.Qrpm.Paths _root_.leanSphincs.QuantumGame.Qrpm.Load
  leanSphincs.Base.Domination
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (DSupp)
open scoped Kronecker ENNReal ComplexOrder

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  {κ : Type} (G₁ : κ → X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
    Set (Live.State X Z S M))
  (upd : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → κ)
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)
  (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
  {N : ℕ} {V : Type} [Fintype V] [Nonempty V] (Tp : Tapes N V)

local notation "St" => Live.State X Z S M

/-- An amplitude added to a reserve joins its additive coefficient. -/
theorem reserve_add_amp (x r w k e c : ℝ≥0∞) :
    reserve x r w k e + c * w ^ (2⁻¹ : ℝ) = reserve x r w k (e + c) := by
  unfold reserve
  ring

/-- **A fresh request of user `i`**: the actual stopped scan, guarded sequentially, against the
forecast. Every transcript (landing or exhaustion) continues at the post-request residual and the
disclosure vector pushed by its kept view. -/
theorem tapes_fresh {view : HashOutput → V} {cF : ℕ} (hfib : Fibers hit view cF)
    {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i) (B : (Fin N → Multiset V) → Set St)
    (B' : List (Base × HashOutput) → (Fin N → Multiset V) → Set St)
    (hBB : ∀ tr e, B' tr e ⊆ B e) (ε : (Fin N → Multiset V) → ℝ≥0∞) (hε : Monotone ε)
    (d : Fin N → Multiset V) (k err : ℝ≥0∞) {T : ℕ} {ηK ηK' ηH γ₁ γ₂ : ℝ≥0∞} (bs : List Base)
    (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)}
    {t : ℕ} (hpay : ∀ tr, Payoff (G tr)) (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hm : Misses (A := A) m₀ π G₁ G₂ inp p mat y f T bs γ₁ γ₂)
    (hB : Monotone fun e ↦ mass (B e) ρ)
    (hc : ∀ tr e, (∀ b ∈ tr.map Prod.fst, b ∈ bs) →
      Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr.map Prod.fst) ηK ηK' ηH (B' tr e))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r i) (pushKept hit view d i tr) fun e ↦ mass (B' tr e) σ)
          (Tp.expect (Tp.step r i) (pushKept hit view d i tr) ε * wt σ) (wt σ) k err) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r d fun e ↦ mass (B e) ρ) (Tp.expect r d ε * wt ρ) (wt ρ) k
        (err + bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) +
            (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)))) := by
  have hcut := scanG_cut m₀ π G₁ G₂ upd inp u hit p mat y f bs h hpay hnd hρ hg hT hm
  have hs := scanG_tapes m₀ π G₁ G₂ upd inp u hit p mat y f Tp hfib hr B B' hBB ε hε d k err bs h
    hnd hρ hg hT hB hc hG
  refine hcut.trans ((add_le_add hs le_rfl).trans_eq ?_)
  rw [reserve_add_amp]
  congr 1
  ring

/-- **A fresh request paid by one fee**: the reads, witnesses and guards of the window cost at
most `fee` in amplitude. -/
theorem tapes_fresh_fee {view : HashOutput → V} {cF : ℕ} (hfib : Fibers hit view cF)
    {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i) (B : (Fin N → Multiset V) → Set St)
    (B' : List (Base × HashOutput) → (Fin N → Multiset V) → Set St)
    (hBB : ∀ tr e, B' tr e ⊆ B e) (ε : (Fin N → Multiset V) → ℝ≥0∞) (hε : Monotone ε)
    (d : Fin N → Multiset V) (k err fee : ℝ≥0∞) {T : ℕ} {ηK ηK' ηH γ₁ γ₂ : ℝ≥0∞}
    (bs : List Base)
    (hfee : bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
      2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) + (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ))) ≤ fee)
    (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)}
    {t : ℕ} (hpay : ∀ tr, Payoff (G tr)) (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hm : Misses (A := A) m₀ π G₁ G₂ inp p mat y f T bs γ₁ γ₂)
    (hB : Monotone fun e ↦ mass (B e) ρ)
    (hc : ∀ tr e, (∀ b ∈ tr.map Prod.fst, b ∈ bs) →
      Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr.map Prod.fst) ηK ηK' ηH (B' tr e))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r i) (pushKept hit view d i tr) fun e ↦ mass (B' tr e) σ)
          (Tp.expect (Tp.step r i) (pushKept hit view d i tr) ε * wt σ) (wt σ) k err) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r d fun e ↦ mass (B e) ρ) (Tp.expect r d ε * wt ρ) (wt ρ) k
        (err + fee) :=
  (tapes_fresh m₀ π G₁ G₂ upd inp u hit p mat y f Tp hfib hr B B' hBB ε hε d k err bs h hpay hnd
    hρ hg hT hm hB hc hG).trans (reserve_mono le_rfl le_rfl le_rfl le_rfl (add_le_add le_rfl hfee))

/-- **A memo attempt**: any value bounded at the post-request residual with the same disclosures
is bounded at the residual before the request. -/
theorem tapes_memo {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i)
    {ev ε : (Fin N → Multiset V) → ℝ≥0∞} (hev : Monotone ev) (hε : Monotone ε)
    (d : Fin N → Multiset V) {x w k err : ℝ≥0∞}
    (hx : x ≤ reserve (Tp.expect (Tp.step r i) d ev) (Tp.expect (Tp.step r i) d ε * w) w k err) :
    x ≤ reserve (Tp.expect r d ev) (Tp.expect r d ε * w) w k err :=
  hx.trans (reserve_mono (Tapes.memo hr hev) (mul_le_mul' (Tapes.memo hr hε) le_rfl) le_rfl le_rfl
    le_rfl)

/-- **A repeated request of user `i`** on its page: the actual scan answers the memoized digests
with no new sample, keeps every completion of the memory-blind events and the weight, and
consumes the residual. -/
theorem tapes_repeat {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i)
    (B : (Fin N → Multiset V) → Set St) (hE : ∀ e, MemBlind (B e))
    (ε : (Fin N → Multiset V) → ℝ≥0∞) (hε : Monotone ε) (d : Fin N → Multiset V)
    (q : Base → Ans) (bs : List Base) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    (hG : ∀ tr, Payoff (G tr)) {k err : ℝ≥0∞} (I : ℕ → SubState (A × St) → Prop)
    (hI : ∀ n s u' (ρ : SubState (A × St)) r₁ r₂ r₃, I n ρ →
      I (n + 3) (t₃ m₀ π false s u' ρ r₁ r₂ r₃))
    (hmono : ∀ n n' (σ : SubState (A × St)), n ≤ n' → I n σ → I n' σ) (n : ℕ)
    (hc : ∀ σ : SubState (A × St), I (n + 3 * bs.length) σ →
      G (grindR hit (yq π inp q) bs) σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r i) d fun e ↦ mass (B e) σ)
          (Tp.expect (Tp.step r i) d ε * wt σ) (wt σ) k err)
    {ρ : SubState (A × St)} (hB : Monotone fun e ↦ mass (B e) ρ) (hI₀ : I n ρ)
    (hρ : DSupp (RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r d fun e ↦ mass (B e) ρ) (Tp.expect r d ε * wt ρ) (wt ρ) k err :=
  tapes_memo Tp hr hB hε d (scan_repeat_reserveC m₀ π inp u hit
    (fun ω : Tp.Tape (Tp.step r i) ↦ B (Tp.complete (Tp.step r i) ω d)) (fun _ ↦ hE _) q bs hG
    (c := Tp.expect (Tp.step r i) d ε) I hI hmono n hc hI₀ hρ)

end leanSphincs.QuantumGame.Multi.Qrpm
