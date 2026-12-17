module

public import Proof.Qrpm.Assembly.BookReached
public import Proof.Qrpm.Assembly.BookFinish
public import Proof.Qrpm.Assembly.BookFreshRule

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M) (m : Req) (w : Word) {A E : QReg} (e : A ≃ U × E)
  {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
  (B : @Journal p.params → Multiset (@ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

local notation "I₀" => ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀)
local notation "Ac" => account (M := M) π p P T y f t
local notation "Aw" => accountWith (M := M) π p P T y f t B price v C room
local notation "Inp" => Trial.dinp p P T y f m
local notation "Bs" => window id (base w) (limit p)

theorem save_page {j : @Journal p.params} {L L' : List Trial.Call}
    (hs : Saved π p P T y f j L) (hL : L ⊆ L')
    (hoff : OffW (Trial.pageReg π L') (Deploy.full π p P T y f)) (a : Base → Trial.Ans)
    (hc : letI := p.params; Trial.scanCalls π Inp digestLands a Bs ⊆ L') :
    letI := p.params
    Saved π p P T y f (j.push (page π p P T y f t m w (grindR digestLands (Trial.yq π Inp a) Bs))) L' := by
  let _ := p.params
  refine ⟨hoff, fun r hr ↦ ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨a, rfl, hc⟩
  obtain ⟨b, he, hb⟩ := hs.record r hr
  exact ⟨b, he, fun _ h ↦ hL (hb h)⟩

/-- A nonzero branch adds precisely the prefix through the first acceptance (or all
rejections). In particular, a failed request enters the memo and spends the request. -/
theorem page_boundWith (hB : Laws (M := M) π p P T y t B)
    (hp : Prepared π p P T y f t) (hF : ∀ r, Payoff (F r))
    {j : @Journal p.params} {l : Log} {mo : Memo} {n q s : ℕ} {L : List Trial.Call}
    (hm : mo m = none) (hn : n + room q + calls p (s+1) ≤ C)
    (hcont : ∀ r j' σ, ValidAt π p P T y f t C (room q) j' (l ++ [(m,r)])
      (Function.update mo m (some w)) s (A := QReg.of (U × E)) σ →
        F r σ ^ (2⁻¹ : ℝ) ≤ (Aw).bound (A := QReg.of (U × E)) j' q s σ)
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo)
    (hs : Saved π p P T y f j L) (hl : L.length + (s+1) * limit p ≤ 2^37)
    {ρ : SubState (A × Store p M)} (hst : letI := p.params; State π p P T y f t j.batches L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    (hf : QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells Inp Bs)) ρ.matrix)
    {tr : List (Base × HashOutput)} {σ : SubState (A × Store p M)}
    (hr : letI := p.params; Trial.Reached I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      Inp (us m) digestLands (initialHist π L) Bs ρ tr σ) :
    letI := p.params
    finish π p P T y f us m₀ m e F tr σ ^ (2⁻¹ : ℝ) ≤
      (Aw).bound (j.push (page π p P T y f t m w tr)) q s σ := by
  let _ := p.params
  rcases reached_page π p P T y f t I₀ (us m) m w j L ρ hs hst j.batch_root
      (by omega) hf hr with hz | ⟨L', a, rfl, hc, hL, hlen, hoff, hσ⟩
  · refine (Compare.root_mono ((payoff_finish π p P T y f us m₀ m e hF tr).le σ)).trans ?_
    rw [hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  have hgr := Trial.Reached.graded I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
    Inp (us m) digestLands p (material p P T) y f hr hg
  rw [Trial.length_window] at hgr
  refine finish_boundWith π p P T y f t us m₀ m e B price v C room hB hp hF hn hcont ?_ ?_
    (save_page π p P T y f t m w hs hL hoff a hc) ?_ hσ hgr
  · rw [responseR_eq_reply π p P T y f t m w]
    exact hfit.push _ (page_valid π p P T y f t hp.ok.2.2.2.2.2.1 m w _) hm
  · intro g
    rw [mem_push π p P T y f t j.batch_root, Journal.batches_push, List.mem_cons, or_comm]
    rfl
  · rw [Nat.succ_mul] at hl
    omega

/-- A nonzero branch adds precisely the prefix through the first acceptance (or all
rejections). In particular, a failed request enters the memo and spends the request. -/
theorem page_bound (hp : Prepared π p P T y f t) (hF : ∀ r, Payoff (F r))
    {j : @Journal p.params} {l : Log} {mo : Memo} {n q s : ℕ} {L : List Trial.Call}
    (hm : mo m = none) (hn : n + q + calls p (s+1) ≤ 2^72)
    (hcont : ∀ r j' σ, Valid π p P T y f t j' (l ++ [(m,r)]) (Function.update mo m (some w))
      q s (A := QReg.of (U × E)) σ → F r σ ^ (2⁻¹ : ℝ) ≤ (Ac).bound (A := QReg.of (U × E)) j' q s σ)
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo)
    (hs : Saved π p P T y f j L) (hl : L.length + (s+1) * limit p ≤ 2^37)
    {ρ : SubState (A × Store p M)} (hst : letI := p.params; State π p P T y f t j.batches L ρ)
    (hg : Trial.Graded π p (material p P T) y f n ρ)
    (hf : QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells Inp Bs)) ρ.matrix)
    {tr : List (Base × HashOutput)} {σ : SubState (A × Store p M)}
    (hr : letI := p.params; Trial.Reached I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      Inp (us m) digestLands (initialHist π L) Bs ρ tr σ) :
    letI := p.params
    finish π p P T y f us m₀ m e F tr σ ^ (2⁻¹ : ℝ) ≤
      (Ac).bound (j.push (page π p P T y f t m w tr)) q s σ :=
  letI := p.params
  page_boundWith π p P T y f t us m₀ m w e (bad π p P T y f t)
    (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) (2^12) (2^72) id (laws_bad π p P T y f t)
    hp hF hm hn hcont hfit hs hl hst hg hf hr

/-- Setup has already installed every frozen K cell which could be a digest input.
Read the fact from one nonzero diagonal component, not from any distribution on messages. -/
theorem window_off {j : @Journal p.params} {L : List Trial.Call} {ρ : SubState (A × Store p M)}
    (hs : letI := p.params; State π p P T y f t j.batches L ρ)
    (hf : QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells Inp Bs)) ρ.matrix)
    (hw : wt ρ ≠ 0) (b : Base) (hb : b ∈ Bs) :
    letI := p.params
    (frozen (material p P T) π y f).2.1 (Trial.inState (Inp b)).1 = none := by
  let _ := p.params
  obtain ⟨a, ha⟩ := exists_diag_ne_zero hw
  have hk := (hf a a ha).1 (Trial.inState (Inp b)).1 (List.mem_map_of_mem hb)
  exact frozen_k_free π p P T y f (s := a.2) ((hs.safe a a ha).1.2.1 none j.batch_root) m b hk.2

end leanSphincs.QuantumGame.Qrpm.Book
