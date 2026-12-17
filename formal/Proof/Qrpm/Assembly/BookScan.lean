module

public import Proof.Qrpm.Assembly.BookPage
public import Proof.Qrpm.Assembly.BookCharge

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial leanSphincs.Quantum.Fibers
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M)
  (B : @Journal p.params → Multiset (@ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

local notation "I₀" => ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀)
local notation "Aw" => accountWith (M := M) π p P T y f t B price v C room

/-- Backwards transport on one unrecorded window. The induction hypothesis is required
only on reachable transcripts and gets the exact updated journal, not a fresh digest. -/
def WindowRuleWith : Prop :=
  letI := p.params
  Prepared π p P T y f t → ∀ {A : QReg} (m : Req) (w : Word) (j : Journal)
    (L : List Trial.Call) (q s n : ℕ) (ρ : SubState (A × Store p M))
    (G : List (Base × HashOutput) → SubState (A × Store p M) → ℝ≥0∞),
    n + 3 * limit p ≤ C → State π p P T y f t j.batches L ρ →
    Trial.Graded π p (material p P T) y f n ρ →
    QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m)
      (window id (base w) (limit p)))) ρ.matrix → (∀ tr, Payoff (G tr)) →
    (∀ tr σ, Trial.Reached I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) (us m) digestLands (initialHist π L) (window id (base w) (limit p)) ρ tr σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ (Aw).bound (j.push (page π p P T y f t m w tr)) q s σ) →
    Trial.scanV I₀ π (Trial.dinp p P T y f m) (us m) digestLands false
      (window id (base w) (limit p)) G ρ ^ (2⁻¹ : ℝ) ≤ (Aw).bound j q (s+1) ρ

theorem fresh_of_windowWith (hB : Laws (M := M) π p P T y t B)
    (h : WindowRuleWith π p P T y f t us m₀ B price v C room) :
    FreshRuleWith π p P T y f t us m₀ B price v C room := by
  let _ := p.params
  intro hp A E m e w F hF j l mo q s L ρ hm hcont hfit hs hst hroom hf
  obtain ⟨hl, n, hn, hg⟩ := hroom
  rw [Trial.request_eq π p P T y f us m₀ m w e hF ρ]
  refine scanSum_fresh_reserveB (π := π) (t := t) us m w e false F (B j)
    (fun d _ _ e hs ↦ (hB.blind j d).db e hs) j.seen (s+1)
    ((Aw).rate j (s+1)) ((Aw).verify + q) (baseFee (s+1)) ?_ hst hg hf
  intro σ hσ hgr hfσ
  rw [Trial.scanCutoff_eq]
  have hle := space_finishAt p C n (room q) s hn
  exact h hp m w j L q s n σ (finish π p P T y f us m₀ m e F) (by omega) hσ hgr hfσ
    (payoff_finish π p P T y f us m₀ m e hF) fun _ _ hr ↦
      page_boundWith π p P T y f t us m₀ m w e B price v C room hB hp hF hm hn hcont hfit hs hl hσ
        hgr hfσ hr

/-- Backwards transport on one unrecorded window for the scalar account. -/
def WindowRule : Prop :=
  letI := p.params
  WindowRuleWith π p P T y f t us m₀ (bad π p P T y f t)
    (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) (2^12) (2^72) id

theorem fresh_of_window (h : WindowRule π p P T y f t us m₀) : FreshRule π p P T y f t us m₀ :=
  fresh_of_windowWith π p P T y f t us m₀ _ _ _ _ _ (laws_bad π p P T y f t) h

end leanSphincs.QuantumGame.Qrpm.Book
