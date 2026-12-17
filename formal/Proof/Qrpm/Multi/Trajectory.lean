module

public import Proof.Qrpm.Multi.ScanG
public import Proof.Qrom.Multi.Tapes

@[expose] public section

/-!
# The stopped reserve of one user's guarded scan against a forecast over all users

A signing request of user `i` runs the guarded stopped scan `Trial.scanG` on fresh cells. The
bank is the completion average `Tp.expect r d` of an event mass of the completed disclosure
vector, over the finite uniform tapes of a forecast `Tp : Tapes N V` at the residual `r`; the rate
is the completion average of a monotone rate under the **same** completion.

`scanG_tapes`: fix a physical transcript `tr` of the scan first. At the post-request residual
`Tp.step r i` and the disclosure vector pushed at `i` by the kept view of `tr` (nothing on
rejections followed by exhaustion), the next tape is the completion space of
`scanG_claimC`, with the child event `B' tr e` at each completion `e`; the same tape completes the
rate. The child event at any completion is inside the parent event at that same completion
(`B' tr e ⊆ B e`, page antitonicity). Only then the transcripts recombine under their exact
stopped law by `Tapes.reserve_request` (`Fibers` of the kept view, nodup window): bank, rate and
weight are aggregated before taking roots. This dominates the weighted transcript sum under the
reference trajectory law by the current forecast; no conditional uniformity of a postselected
output is used. Each call pays its three crossings and two cell witnesses in amplitude.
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

/-- The disclosure vector after a request of `i` whose stopped transcript is `tr`: the kept view
of a landing is disclosed to `i`, a search exhausted by rejections discloses nothing. -/
noncomputable def pushKept (view : HashOutput → V) (d : Fin N → Multiset V) (i : Fin N)
    (tr : List (Base × HashOutput)) : Fin N → Multiset V :=
  Function.update d i (d i + disclose (kept hit view tr))

theorem le_pushKept (view : HashOutput → V) (d : Fin N → Multiset V) (i : Fin N)
    (tr : List (Base × HashOutput)) : d ≤ pushKept hit view d i tr := by
  intro w
  by_cases hw : w = i
  · subst hw
    simp only [pushKept, Function.update_self]
    exact Multiset.le_add_right _ _
  · simp only [pushKept, Function.update_of_ne hw, le_rfl]

/-- Transcripts without a landing push nothing: failed searches have empty disclosure. -/
theorem pushKept_none (view : HashOutput → V) (d : Fin N → Multiset V) (i : Fin N)
    (tr : List (Base × HashOutput)) (h : kept hit view tr = none) :
    pushKept hit view d i tr = d := by
  rw [pushKept, h]
  change Function.update d i (d i + 0) = d
  rw [add_zero, Function.update_eq_self]

/-- **The stopped reserve of a guarded scan of user `i` against the forecast.** -/
theorem scanG_tapes {view : HashOutput → V} {cF : ℕ} (hfib : Fibers hit view cF)
    {r : Tp.Res} {i : Fin N} (hr : Tp.Allows r i) (B : (Fin N → Multiset V) → Set St)
    (B' : List (Base × HashOutput) → (Fin N → Multiset V) → Set St)
    (hBB : ∀ tr e, B' tr e ⊆ B e) (ε : (Fin N → Multiset V) → ℝ≥0∞) (hε : Monotone ε)
    (d : Fin N → Multiset V) (k err : ℝ≥0∞) {T : ℕ} {ηK ηK' ηH : ℝ≥0∞} (bs : List Base)
    (h : κ) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)}
    {t : ℕ} (hnd : (cells inp bs).Nodup)
    (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hB : Monotone fun e ↦ mass (B e) ρ)
    (hc : ∀ tr e, (∀ b ∈ tr.map Prod.fst, b ∈ bs) →
      Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr.map Prod.fst) ηK ηK' ηH (B' tr e))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤
        reserve (Tp.expect (Tp.step r i) (pushKept hit view d i tr) fun e ↦ mass (B' tr e) σ)
          (Tp.expect (Tp.step r i) (pushKept hit view d i tr) ε * wt σ) (wt σ) k err) :
    scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (Tp.expect r d fun e ↦ mass (B e) ρ) (Tp.expect r d ε * wt ρ) (wt ρ) k
        (err + bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ))) := by
  have hbs : bs.Nodup := List.Nodup.of_map _ hnd
  have hsplit : scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ =
      ∑' tr, scanG m₀ π G₁ G₂ upd inp u hit h bs
        (fun tr' σ ↦ if tr' = tr then G tr σ else 0) ρ := by
    rw [← scanG_tsum]
    congr 1
    funext tr' σ
    rw [tsum_eq_single tr' (fun i hi ↦ by simp [Ne.symm hi])]
    simp
  rw [hsplit]
  refine Tapes.reserve_request hfib hbs hr (d := d) hB hε (w := wt ρ) fun tr ↦ ?_
  have hcl := scanG_claimC m₀ π G₁ G₂ upd inp u hit p mat y f
    (fun ω : Tp.Tape (Tp.step r i) ↦ B' tr (Tp.complete (Tp.step r i) ω (pushKept hit view d i tr)))
    (Tp.expect (Tp.step r i) (pushKept hit view d i tr) ε) k err bs h tr
    (G := fun tr' σ ↦ if tr' = tr then G tr σ else 0) hnd hρ hg hT
    (fun hs _ ↦ hc tr _ hs) fun tr' σ hr' hσ ↦ by
      by_cases ht : tr' = tr
      · subst ht
        simp only [↓reduceIte, one_mul]
        exact hG tr' σ hr' hσ
      · simp only [ht, ↓reduceIte, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact zero_le
  refine hcl.trans (reserve_mono (mul_le_mul' le_rfl ?_) le_rfl le_rfl le_rfl le_rfl)
  exact scanPot_mono (fun _ ↦ hBB tr _) ρ

end leanSphincs.QuantumGame.Multi.Qrpm
