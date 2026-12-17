module

public import Proof.Qrpm.Assembly.TrialScanG
public import Proof.Qrpm.Assembly.BookRepeatScan

@[expose] public section

/-!
# The guarded stopped scan over an arbitrary finite completion space

The scalar reserve `Trial.scanG_claim` averages its events over the uniform completions
`Fin n → V` of one multiset of views. Here the completion space is any finite nonempty type `Ω`,
uniformly averaged, with an arbitrary event `E ω` at every completion `ω` (for a user vector, the
event of the completed disclosure vector at the tape `ω`).

The scalar proof is reused, not copied: an event family on `Ω` is read as an event family on
multisets of `Ω` through the one-view multisets (`oneView`), and its scalar forecast of one view
from the empty multiset is exactly the completion average (`pot_oneView`, `predicted_oneView`).
Every event of the encoded family is one of the events `E ω` (`oneView_range`), so crossing and
memory-blindness hypotheses transfer verbatim. Hence

* `scanG_claimC`: the reserve of the guarded scan at one whole transcript `tr₀`, with the event
  mass averaged over `Ω`, weighted by the exact stopped law `trajectory hit bs tr₀` (rejections,
  landing, exhaustion), paying the three crossing estimates and the two cell witnesses per call;
* `scan_repeat_reserveC`: a repeated scan on its page keeps every completion average of
  memory-blind events and the weight.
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

/-! ## Events on one-view multisets -/

section oneView

variable {Ω α : Type} [Nonempty Ω]

open Classical in
/-- A family on a completion space, read on multisets: a one-view multiset `{ω}` reads `E ω`,
every other multiset an arbitrary member of the family. -/
noncomputable def oneView (E : Ω → α) (m : Multiset Ω) : α :=
  if h : ∃ ω, m = {ω} then E h.choose else E (Classical.arbitrary Ω)

theorem oneView_singleton (E : Ω → α) (ω : Ω) : oneView E {ω} = E ω := by
  unfold oneView
  split
  · next h => exact congrArg E (Multiset.singleton_inj.mp h.choose_spec).symm
  · next h => exact absurd ⟨ω, rfl⟩ h

/-- Every member of the encoded family is a member of the family. -/
theorem oneView_range (E : Ω → α) (m : Multiset Ω) : ∃ ω, oneView E m = E ω := by
  unfold oneView
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end oneView

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  {κ : Type} (G₁ : κ → X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) →
    Set (Live.State X Z S M))
  (upd : κ → X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → κ)
  (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)
  (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

local notation "St" => Live.State X Z S M

/-! ## The completion average -/

section average

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- **The completion average** of the masses of an event family on a finite completion space. -/
noncomputable def scanPot (E : Ω → Set St) {B : QReg} (σ : SubState (B × St)) : ℝ≥0∞ :=
  avg fun ω : Ω ↦ mass (E ω) σ

theorem scanPot_le_wt (E : Ω → Set St) {B : QReg} (σ : SubState (B × St)) :
    scanPot E σ ≤ wt σ :=
  avg_le fun _ ↦ by rw [mass_diag]; exact diagMass_le (σ := σ.matrix) _ σ.posSemidef

theorem scanPot_mono {E E' : Ω → Set St} (h : ∀ ω, E ω ⊆ E' ω) {B : QReg}
    (σ : SubState (B × St)) : scanPot E σ ≤ scanPot E' σ :=
  avg_mono fun ω ↦ mass_subset _ σ (h ω)

/-- The scalar forecast of one view of the encoded family is the completion average. -/
theorem pot_oneView (E : Ω → Set St) {B : QReg} (σ : SubState (B × St)) :
    pot (oneView E) 0 1 σ = scanPot E σ := by
  rw [pot, forecast_succ]
  refine avg_congr fun ω ↦ ?_
  simp only [forecast_zero, zero_add, oneView_singleton, mass_diag]

theorem predicted_oneView (E : Ω → Set St) {B : QReg} (σ : SubState (B × St)) :
    predicted (oneView E) 0 1 σ = scanPot E σ := by
  rw [predicted, forecast_succ]
  refine avg_congr fun ω ↦ ?_
  simp only [forecast_zero, zero_add, oneView_singleton]

/-- The scalar forecast potential is the completion average over `Fin n → V`. -/
theorem pot_eq_scanPot {V : Type} [Fintype V] [Nonempty V] (E : Multiset V → Set St)
    (e₀ : Multiset V) (n : ℕ) {B : QReg} (σ : SubState (B × St)) :
    pot E e₀ n σ = scanPot (fun t : Fin n → V ↦ E (e₀ + (List.ofFn t : Multiset V))) σ := by
  simp only [pot, scanPot, forecast_eq, mass_diag]

end average

/-! ## The reserve through the guarded scan -/

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- **The reserve through the guarded scan, over an arbitrary finite completion space**, for one
whole transcript `tr₀`. The continuation is bounded only on reachable leaves and only at `tr₀`;
crossings are needed only at the candidates of `tr₀`, into every completion event. The weight of
`tr₀` is its exact stopped law. -/
theorem scanG_claimC (E : Ω → Set St) (c k e : ℝ≥0∞) {T : ℕ} {ηK ηK' ηH : ℝ≥0∞}
    (bs : List Base) (h : κ) (tr₀ : List (Base × HashOutput))
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} {ρ : SubState (A × St)} {t : ℕ}
    (hnd : (cells inp bs).Nodup) (hρ : QuerySupportedOn Prod.snd (FreshAll (cells inp bs)) ρ.matrix)
    (hg : Graded π p mat y f t ρ) (hT : t + 3 * bs.length ≤ T)
    (hc : (∀ b ∈ tr₀.map Prod.fst, b ∈ bs) →
      ∀ ω, Crossings (A := A) m₀ π G₁ G₂ inp u p mat y f T (tr₀.map Prod.fst) ηK ηK' ηH (E ω))
    (hG : ∀ tr (σ : SubState (A × St)), Reached m₀ π G₁ G₂ upd inp u hit h bs ρ tr σ →
      Graded π p mat y f T σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ reserve ((if tr = tr₀ then 1 else 0) * scanPot E σ)
        ((if tr = tr₀ then 1 else 0) * (c * wt σ)) ((if tr = tr₀ then 1 else 0) * wt σ) k e) :
    scanG m₀ π G₁ G₂ upd inp u hit h bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (trajectory hit bs tr₀ * scanPot E ρ) (trajectory hit bs tr₀ * (c * wt ρ))
        (trajectory hit bs tr₀ * wt ρ) k
        (e + bs.length * (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ))) := by
  have hcl := scanG_claim m₀ π G₁ G₂ upd inp u hit p mat y f (oneView E) 0 1 c k e bs h tr₀
    hnd hρ hg hT
    (fun hs v ↦ by
      obtain ⟨ω, hω⟩ := oneView_range E v
      rw [hω]
      exact hc hs ω)
    (fun tr σ hr hσ ↦ by
      rw [pot_oneView]
      exact hG tr σ hr hσ)
  rwa [pot_oneView, trLaw_indicator hit (List.Nodup.of_map _ hnd)] at hcl

/-! ## Repeated scans -/

/-- **A repeated scan on its page keeps every completion average** of memory-blind events and the
weight, for an invariant `I n` kept by every actual call and monotone in `n`. -/
theorem scan_repeat_reserveC (E : Ω → Set St) (hE : ∀ ω, MemBlind (E ω)) (q : Base → Ans)
    (bs : List Base) {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞}
    (hG : ∀ tr, Payoff (G tr)) {c k e : ℝ≥0∞} (I : ℕ → SubState (A × St) → Prop)
    (hI : ∀ n s u' (ρ : SubState (A × St)) r₁ r₂ r₃, I n ρ →
      I (n + 3) (t₃ m₀ π false s u' ρ r₁ r₂ r₃))
    (hmono : ∀ n n' (σ : SubState (A × St)), n ≤ n' → I n σ → I n' σ) (n : ℕ)
    (hc : ∀ σ : SubState (A × St), I (n + 3 * bs.length) σ →
      G (grindR hit (yq π inp q) bs) σ ^ (2⁻¹ : ℝ) ≤ reserve (scanPot E σ) (c * wt σ) (wt σ) k e)
    {ρ : SubState (A × St)} (hI₀ : I n ρ) (hρ : DSupp (RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (scanPot E ρ) (c * wt ρ) (wt ρ) k e := by
  have h := scan_repeat_reserve m₀ π inp u hit (oneView E)
    (fun m ↦ by obtain ⟨ω, hω⟩ := oneView_range E m; rw [hω]; exact hE ω) 0 1 q bs hG I hI hmono n
    (fun σ hσ ↦ by rw [predicted_oneView]; exact hc σ hσ) hI₀ hρ
  rwa [predicted_oneView] at h

end leanSphincs.QuantumGame.Multi.Qrpm
