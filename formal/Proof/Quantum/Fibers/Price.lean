module

public import Proof.Quantum.Fibers.Rate
public import Proof.CoverPotential.Price

@[expose] public section

/-!
# The unconditional fresh fraction is the FORS price

For disclosed leaf sets `S i κ` at the kept instances `i < 2^r`, a fresh digest output `y` is covered
when it lands (`Landed (outputView y).1`, the index `blockIndex y`) and its kept view selects a disclosed leaf in every tree. The
covered outputs are exactly the fraction

    coverFraction S = 2^-(h + k a) · Σ_{i kept} Π_κ |S i κ|

of all outputs (`freshFraction_eq_coverFraction`, `2^-200` for both keys): each kept view has
`2^(256 - (h + k a))` landed outputs, and the outputs that do not land contribute nothing. The
`2^(h - r)` landing factor sits in the denominator once.

For a multiset `d` of disclosed kept views, `keptLeaves d` are its disclosed leaves and
`ForsPrice.price d = coverFraction (keptLeaves d)` (`price_eq_coverFraction`). `ForsPrice.price`
already includes landing: the fresh fraction of outputs, of 1088-bit rates, or of the points of
any space mapping onto outputs with equal fibers, is `price d` itself
(`freshFraction_eq_price`, `freshRateFraction_eq_price`, `freshFraction_comp_eq_price`,
`probEvent_fresh_eq_price`), with no further landing factor: a landed kept view still costs
`2^-200`.
-/

open Finset ENNReal OracleComp

namespace leanSphincs.Quantum.Fibers

variable [Params]

open Concrete Lifetime leanSphincs.Security leanSphincs.Base.Domination

/-! ## Disclosed leaves at the kept instances -/

/-- The disclosed leaves of every kept instance and tree. -/
abbrev KeptDisclosures := Fin (2 ^ subtreeHeight) → FTree → Finset FLeaf

/-- The kept view selects a disclosed leaf in every tree. -/
def KeptCovered (S : KeptDisclosures) (view : KeptDigestView) : Prop :=
  ∀ κ, view.2 κ ∈ S view.1 κ

instance (S : KeptDisclosures) : DecidablePred (KeptCovered S) :=
  fun _ => inferInstanceAs (Decidable (∀ _, _))

/-- `Σ_i Π_κ |S i κ|`, the number of covered kept views. -/
def coverMass (S : KeptDisclosures) : ℕ := ∑ i, ∏ κ, #(S i κ)

theorem card_keptCovered (S : KeptDisclosures) : #(univ.filter (KeptCovered S)) = coverMass S := by
  rw [card_filter, Fintype.sum_prod_type, coverMass]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, Nat.cast_id, ← Fintype.card_piFinset]
  refine congrArg card (Finset.ext fun s => ?_)
  rw [mem_filter_univ, Fintype.mem_piFinset]
  rfl

/-- `2^-(h + k a) Σ_{i kept} Π_κ |S i κ|`: the fraction of outputs that land and are covered. -/
noncomputable def coverFraction (S : KeptDisclosures) : ℝ≥0∞ :=
  (coverMass S : ℝ≥0∞) / 2 ^ viewBits

theorem coverFraction_eq_of_viewBits (hbits : viewBits = 200) (S : KeptDisclosures) :
    coverFraction S = (∑ i, ∏ κ, (#(S i κ) : ℝ≥0∞)) / 2 ^ 200 := by
  rw [coverFraction, hbits, coverMass]
  push_cast
  rfl

theorem two_pow_ne_zero' (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero

theorem two_pow_ne_top' (n : ℕ) : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-! ## The fresh fraction -/

/-- **The fresh fraction through equal fibers.** Points of `Y` mapping onto outputs with `c ≠ 0`
points each: the landed covered points are the fraction `coverFraction S` of `Y`. -/
theorem freshFraction_comp_eq_coverFraction {Y : Type*} [Fintype Y] (g : Y → HashOutput) {c : ℕ}
    (hc : c ≠ 0) (hg : ∀ y, #(univ.filter fun x => g x = y) = c)
    (hY : Fintype.card Y = c * Fintype.card HashOutput) (S : KeptDisclosures) :
    (#(univ.filter fun x : Y => Landed (outputView (g x)).1 ∧ KeptCovered S (outputKept (g x))) :
        ℝ≥0∞) / Fintype.card Y = coverFraction S := by
  rw [card_filter_comp g c hg (fun y => Landed (outputView y).1 ∧ KeptCovered S (outputKept y)),
    card_landed_outputKept, card_keptCovered, hY, card_hashOutput_eq, card_fullDigestView,
    card_outputRest, coverFraction]
  push_cast
  rw [ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hc) (ENNReal.natCast_ne_top c),
    mul_comm ((2 : ℝ≥0∞) ^ viewBits),
    ENNReal.mul_div_mul_left _ _ (two_pow_ne_zero' _) (two_pow_ne_top' _)]

/-- **The fresh fraction of outputs**: `coverFraction S` of all `2^256` outputs land and are
covered. -/
theorem freshFraction_eq_coverFraction (S : KeptDisclosures) :
    (#(univ.filter fun y : HashOutput => Landed (outputView y).1 ∧ KeptCovered S (outputKept y)) :
        ℝ≥0∞) / Fintype.card HashOutput = coverFraction S := by
  rw [card_landed_outputKept, card_keptCovered, card_hashOutput_eq, card_fullDigestView,
    card_outputRest, coverFraction]
  push_cast
  rw [mul_comm ((2 : ℝ≥0∞) ^ viewBits),
    ENNReal.mul_div_mul_left _ _ (two_pow_ne_zero' _) (two_pow_ne_top' _)]

theorem card_rate_eq : Fintype.card Rate = 2 ^ 832 * Fintype.card HashOutput := by
  rw [card_rate, card_hashOutput, hashOutputBits, ← pow_add]

/-- **The fresh fraction of rates**: `coverFraction S` of all `2^1088` rates land and are
covered. -/
theorem freshRateFraction_eq_coverFraction (S : KeptDisclosures) :
    (#(univ.filter fun x : Rate => Landed (rateView x).1 ∧ KeptCovered S (rateKept x)) : ℝ≥0∞) /
        Fintype.card Rate = coverFraction S :=
  freshFraction_comp_eq_coverFraction rateOutput (by positivity) card_rateOutput_fiber card_rate_eq S

/-! ## The FORS price -/

/-- The disclosed leaves of a multiset of disclosed kept views. -/
def keptLeaves (disclosed : Multiset ForsPrice.View) : KeptDisclosures := fun i κ =>
  univ.filter fun leaf => ∃ v ∈ disclosed, v.1 = i ∧ v.2 κ = leaf

theorem coverAll_iff (target : ForsPrice.View) (disclosed : Multiset ForsPrice.View) :
    ForsPrice.CoverAll target disclosed ↔ KeptCovered (keptLeaves disclosed) target := by
  simp only [ForsPrice.CoverAll, ForsPrice.TreeCovered, KeptCovered, keptLeaves, mem_filter,
    mem_univ, true_and]

instance (disclosed : Multiset ForsPrice.View) :
    DecidablePred fun target => ForsPrice.CoverAll target disclosed :=
  fun target => decidable_of_iff _ (coverAll_iff target disclosed).symm

/-- **The price is the cover fraction** of the disclosed leaves:
`price d = 2^-(h + k a) Σ_{i kept} Π_κ |S i κ|`, landing included. -/
theorem price_eq_coverFraction (disclosed : Multiset ForsPrice.View) :
    ForsPrice.price disclosed = coverFraction (keptLeaves disclosed) := by
  have hsum : (∑ t : KeptDigestView, ForsPrice.witness t disclosed) =
      (coverMass (keptLeaves disclosed) : ℝ≥0∞) := by
    have hw : ∀ t, ForsPrice.witness t disclosed =
        if KeptCovered (keptLeaves disclosed) t then 1 else 0 := fun t => by
      unfold ForsPrice.witness
      by_cases h : ForsPrice.CoverAll t disclosed
      · simp only [h, (coverAll_iff t disclosed).1 h, ↓reduceIte]
      · simp only [h, mt (coverAll_iff t disclosed).2 h, ↓reduceIte]
    rw [← card_keptCovered, sum_congr rfl fun t _ => hw t, sum_boole]
  have hfactor : ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞) *
      (Fintype.card KeptDigestView : ℝ≥0∞) = 2 ^ viewBits := by
    rw [← Nat.cast_mul, ← fullDigestView_card_factor, card_fullDigestView]
    push_cast
    rfl
  unfold ForsPrice.price ForsPrice.landing freshAvg
  rw [hsum, card_univ, coverFraction, ← mul_assoc,
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    hfactor, div_eq_mul_inv, mul_comm]

theorem price_eq_of_viewBits (hbits : viewBits = 200) (disclosed : Multiset ForsPrice.View) :
    ForsPrice.price disclosed =
      (∑ i, ∏ κ, (#(keptLeaves disclosed i κ) : ℝ≥0∞)) / 2 ^ 200 := by
  rw [price_eq_coverFraction, coverFraction_eq_of_viewBits hbits]

/-- **The unconditional fresh fraction is the price**: of all `2^256` outputs, the fraction that
lands and whose kept view is covered by the disclosed kept views is `price d`. -/
theorem freshFraction_eq_price (disclosed : Multiset ForsPrice.View) :
    (#(univ.filter fun y : HashOutput =>
        Landed (outputView y).1 ∧ ForsPrice.CoverAll (outputKept y) disclosed) : ℝ≥0∞) /
      Fintype.card HashOutput = ForsPrice.price disclosed := by
  rw [price_eq_coverFraction, ← freshFraction_eq_coverFraction,
    filter_congr fun y _ => and_congr Iff.rfl (coverAll_iff (outputKept y) disclosed)]

/-- **The same over 1088-bit rates.** -/
theorem freshRateFraction_eq_price (disclosed : Multiset ForsPrice.View) :
    (#(univ.filter fun x : Rate =>
        Landed (rateView x).1 ∧ ForsPrice.CoverAll (rateKept x) disclosed) : ℝ≥0∞) /
      Fintype.card Rate = ForsPrice.price disclosed := by
  rw [price_eq_coverFraction, ← freshRateFraction_eq_coverFraction,
    filter_congr fun x _ => and_congr Iff.rfl (coverAll_iff (rateKept x) disclosed)]

/-- **The same through any map with equal fibers.** -/
theorem freshFraction_comp_eq_price {Y : Type*} [Fintype Y] (g : Y → HashOutput) {c : ℕ}
    (hc : c ≠ 0) (hg : ∀ y, #(univ.filter fun x => g x = y) = c)
    (hY : Fintype.card Y = c * Fintype.card HashOutput) (disclosed : Multiset ForsPrice.View) :
    (#(univ.filter fun x : Y =>
        Landed (outputView (g x)).1 ∧ ForsPrice.CoverAll (outputKept (g x)) disclosed) : ℝ≥0∞) /
      Fintype.card Y = ForsPrice.price disclosed := by
  rw [price_eq_coverFraction, ← freshFraction_comp_eq_coverFraction g hc hg hY,
    filter_congr fun x _ => and_congr Iff.rfl (coverAll_iff (outputKept (g x)) disclosed)]

/-- **A uniform output** lands and is covered with probability exactly `price d`. -/
theorem probEvent_fresh_eq_price (disclosed : Multiset ForsPrice.View) :
    Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[
        Landed (outputView y).1 ∧ ForsPrice.CoverAll (outputKept y) disclosed] =
      ForsPrice.price disclosed := by
  rw [SampleableType.prEvent_uniformSample]
  exact freshFraction_eq_price disclosed

end leanSphincs.Quantum.Fibers

end

