module

public import Proof.Qrpm.Assembly.BookGuarded
public import Proof.Qrpm.Assembly.BookCross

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

/-- The crossing interface of a bank event `B` under the ceiling `C`: the three reads of every
candidate of a specified trajectory enter the event of the pushed page with masses `ηK, ηK', 0`. -/
def CrossingsAt (C : ℕ) (ηK ηK' : ℝ≥0∞) : Prop :=
  letI := p.params
  Prepared π p P T y f t → ∀ {A : QReg} (m : Req) (w : Word) (j : Journal)
    (tr : List (Base × HashOutput)) (d : Multiset ForsPrice.View),
    (∀ b ∈ tr.map Prod.fst, (frozen (material p P T) π y f).2.1
      (Trial.inState (Trial.dinp p P T y f m b)).1 = none) →
    Trial.Crossings (A := A) I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (Trial.dinp p P T y f m)
      (us m) p (material p P T) y f C (tr.map Prod.fst) ηK ηK' 0
      (B (j.push (page π p P T y f t m w tr)) d)

/-- The static table fixes each selection. The post-event ignores precisely the pairs on
this scan. Prices are averaged over its stopped kept view; the remaining cost is uniform.
For every bank event with `Laws`, monotone price and crossing interface. -/
theorem guardedWith (hB : Laws (M := M) π p P T y t B) (hprice : Base.Domination.Monotone' price)
    {ηK ηK' a : ℝ≥0∞} (hcross : CrossingsAt π p P T y f t us m₀ B C ηK ηK')
    (ha : ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
      2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤ a) :
    GuardedRuleWith π p P T y f t us m₀ B price v C room a := by
  let _ := p.params
  let _ : Nonempty ForsPrice.View := ⟨outputKept default⟩
  intro hp A m w j L q s n ρ G hn hg hf hoff hG
  let r := page π p P T y f t m w
  let inp := Trial.dinp p P T y f m
  let bs := window id (base w) (limit p)
  have hlim : limit p ≤ 2^20 := by cases p <;> simp [limit]
  have hnd := Trial.cells_nodup p P T y f m w (n := limit p) (hlim.trans (by decide))
  have hbb : ∀ tr d, B (j.push (r tr)) d ⊆ B j d :=
    fun _ d ↦ hB.anti d (fun _ hx ↦ List.mem_cons_of_mem _ hx)
  have hbudget : n + 3 * bs.length ≤ C := by rw [Trial.length_window]; exact hn
  refine (Trial.scan_reserve I₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) (upd π) inp (us m)
    digestLands p (material p P T) y f (view := outputKept) fibers_landedHit (B j)
    (fun tr ↦ B (j.push (r tr))) hbb price hprice j.seen s ((Aw).verify + q) (baseFee s)
    (ηK := ηK) (ηK' := ηK') (ηH := 0) bs (initialHist π L) (G := G)
    hnd hf hg hbudget (fun _ _ hd ↦ mass_subset _ ρ (hB.mono j hd)) ?_ ?_).trans ?_
  · exact fun tr d hsub ↦ hcross hp m w j tr d (fun b hb ↦ hoff b (hsub b hb))
  · intro tr σ hr _
    have h := hG tr σ hr
    change _ ≤ reserve (predicted (B (j.push (r tr))) (j.push (r tr)).seen s σ)
      (forecast price (j.push (r tr)).seen s * wt σ) (wt σ) ((Aw).verify + q) (baseFee s) at h
    rw [Journal.seen_push] at h
    exact h
  · rw [Trial.length_window]
    exact reserve_mono le_rfl le_rfl le_rfl le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl ha))

/-- **The fresh-request rule** of `accountWith B price v C room` from the laws of `B`, the
monotone price, the guard misses, the crossing interface and the per-read fee arithmetic. -/
theorem fresh_ruleWith (hB : Laws (M := M) π p P T y t B) (hprice : Base.Domination.Monotone' price)
    {γ₁ γ₂ ηK ηK' a : ℝ≥0∞} (hmiss : MissesAt π p P T y f t m₀ C γ₁ γ₂)
    (hcross : CrossingsAt π p P T y f t us m₀ B C ηK ηK')
    (ha : ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
      2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ) ≤ a)
    (hab : (limit p : ℝ≥0∞) * a + limit p * (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)) ≤
      ((2 : ℝ≥0∞)^60)⁻¹) :
    FreshRuleWith π p P T y f t us m₀ B price v C room :=
  fresh_of_windowWith π p P T y f t us m₀ B price v C room hB
    (window_of_guardedWith π p P T y f t us m₀ B price v C room hmiss hab
      (guardedWith π p P T y f t us m₀ B price v C room hB hprice hcross ha))

theorem guarded : GuardedRule π p P T y f t us m₀ :=
  letI := p.params
  guardedWith π p P T y f t us m₀ _ _ _ _ _ (laws_bad π p P T y f t) price_mono
    (fun hp _ m w j tr d hoff ↦ crossings π p P T y f t hp I₀ (us m) m w j tr d hoff)
    (crossing_small witness_small)

theorem fresh_rule : FreshRule π p P T y f t us m₀ :=
  fresh_of_window π p P T y f t us m₀
    (window_of_guarded π p P T y f t us m₀ (guarded π p P T y f t us m₀))

end leanSphincs.QuantumGame.Qrpm.Book
