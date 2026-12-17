module

public import Proof.Qrpm.Assembly.BookScan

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

noncomputable def readAllowance : ℝ≥0∞ := 5 * ((2 : ℝ≥0∞)^120)⁻¹

/-- The guards miss at most `γ₁` and `γ₂` per read on every digest window, at grades up to `C`. -/
def MissesAt (C : ℕ) (γ₁ γ₂ : ℝ≥0∞) : Prop :=
  letI := p.params
  Prepared π p P T y f t → ∀ {A : QReg} (m : Req) (w : Word),
    Trial.Misses (A := A) I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (Trial.dinp p P T y f m) p
      (material p P T) y f C (window id (base w) (limit p)) γ₁ γ₂

/-- A window whose reads and guards cost at most `2^-60` in total is paid by one signing step. -/
theorem absorbWith {a b : ℝ≥0∞} {n : ℕ} (h : (n : ℝ≥0∞) * a + n * b ≤ ((2 : ℝ≥0∞)^60)⁻¹)
    (s : ℕ) (x r w k : ℝ≥0∞) :
    reserve x r w k (baseFee s + n * a) + n * b * w ^ (2⁻¹ : ℝ) ≤
      reserve x r w k (baseFee (s+1)) := by
  unfold reserve
  rw [add_assoc, ← add_mul, add_assoc (baseFee s)]
  refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
  refine (add_le_add le_rfl h).trans_eq ?_
  simp only [baseFee, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

/-- The inductive estimate for the guarded branches of `accountWith B price v C room`, with
per-read allowance `a`, uses no assumption on the
retained message. On a nonzero fresh branch the K rows really are free. -/
def GuardedRuleWith (a : ℝ≥0∞) : Prop :=
  letI := p.params
  Prepared π p P T y f t → ∀ {A : QReg} (m : Req) (w : Word) (j : Journal)
    (L : List Trial.Call) (q s n : ℕ) (ρ : SubState (A × Store p M))
    (G : List (Base × HashOutput) → SubState (A × Store p M) → ℝ≥0∞),
    n + 3 * limit p ≤ C → Trial.Graded π p (material p P T) y f n ρ →
    QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m)
      (window id (base w) (limit p)))) ρ.matrix →
    (∀ b ∈ window id (base w) (limit p), (frozen (material p P T) π y f).2.1
      (Trial.inState (Trial.dinp p P T y f m b)).1 = none) →
    (∀ tr σ, Trial.Reached I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) (us m) digestLands (initialHist π L) (window id (base w) (limit p)) ρ tr σ →
      G tr σ ^ (2⁻¹ : ℝ) ≤ (Aw).bound (j.push (page π p P T y f t m w tr)) q s σ) →
    Trial.scanG I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
      (Trial.dinp p P T y f m) (us m) digestLands (initialHist π L) (window id (base w) (limit p)) G ρ
      ^ (2⁻¹ : ℝ) ≤ reserve ((Aw).bank j (s+1) ρ) ((Aw).rate j (s+1) * wt ρ) (wt ρ)
        ((Aw).verify + q) (baseFee s + limit p * a)

/-- The guarded rule gives the window rule, paying the guard misses from the signing step. -/
theorem window_of_guardedWith {a γ₁ γ₂ : ℝ≥0∞} (hmiss : MissesAt π p P T y f t m₀ C γ₁ γ₂)
    (hab : (limit p : ℝ≥0∞) * a + limit p * (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)) ≤
      ((2 : ℝ≥0∞)^60)⁻¹)
    (h : GuardedRuleWith π p P T y f t us m₀ B price v C room a) :
    WindowRuleWith π p P T y f t us m₀ B price v C room := by
  let _ := p.params
  intro hp A m w j L q s n ρ G hn hs hg hf hpay hG
  let inp := Trial.dinp p P T y f m
  let bs := window id (base w) (limit p)
  by_cases hw : wt ρ = 0
  · refine (Compare.root_mono ((Trial.payoff_scanV I₀ π inp (us m) digestLands false bs hpay).le ρ)).trans ?_
    rw [hw, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  have hb : limit p ≤ 2^20 := by cases p <;> simp [limit]
  have hnd := Trial.cells_nodup p P T y f m w (n := limit p) (hb.trans (by decide))
  have hc := Trial.scanG_cut I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π)
    inp (us m) digestLands p (material p P T) y f bs (initialHist π L) hpay hnd hf hg
    (by rw [Trial.length_window]; exact hn : n + 3 * bs.length ≤ C)
    (hmiss hp m w)
  rw [Trial.length_window] at hc
  have hr := h hp m w j L q s n ρ G hn hg hf (window_off π p P T y f t m w (j := j) hs hf hw) hG
  exact hc.trans ((add_le_add hr le_rfl).trans (absorbWith hab s _ _ _ _))

/-- The inductive estimate for the guarded branches of the scalar account. -/
def GuardedRule : Prop :=
  letI := p.params
  GuardedRuleWith π p P T y f t us m₀ (bad π p P T y f t)
    (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) (2^12) (2^72) id readAllowance

theorem window_of_guarded (h : GuardedRule π p P T y f t us m₀) :
    WindowRule π p P T y f t us m₀ := by
  have hb : limit p ≤ 2^20 := by cases p <;> simp [limit]
  have hn : (limit p : ℝ≥0∞) ≤ 2^20 := by exact_mod_cast hb
  refine window_of_guardedWith π p P T y f t us m₀ _ _ _ _ _
    (fun hp _ m _ ↦ misses π p P T y f t I₀ (Trial.dinp p P T y f m) hp.thin le_rfl _) ?_ h
  exact (add_le_add (mul_le_mul' hn le_rfl) (mul_le_mul' hn guards_small)).trans
    (by unfold readAllowance; ennreal_num)

end leanSphincs.QuantumGame.Qrpm.Book
