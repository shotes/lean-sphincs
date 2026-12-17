module

public import Proof.Qrpm.Multi.Backward
public import Proof.Qrpm.Multi.Reserve
public import Proof.Qrom.Multi.Forecast
public import Proof.Qrpm.Parallel.Arithmetic

@[expose] public section

/-!
# The surviving bank and judge amplitude of both forecasts

At zero initial bank the metered induction leaves
`(verify + q c) √(rate wt) + (fixed + t fee) √wt`. With the terminal verifier
coefficient `4096`, the whole-macro layer coefficient `c = 6 √P`, the fixed terminal amplitude
`2^-42`, a per-attempt fee at most `φ` and an initial rate at most `6 (u + d + 2^-168)`, this is
`bankAmp P q t d φ · √wt` with

`bankAmp P q t d φ = (6 q √P + 4096) √(6 (u + d + 2^-168)) + 2^-42 + t φ`

(`bound_le_bankAmp`). The constant part of the rate is `rateFloor = u + 2^-168`.

For the forecast-averaged metered books at an empty journal the initial rate is the completion
average of the rate, of the pooled tapes at the residual total `t = min B (n * 2^27)`
(`d = streamPrice t`) or of the separate tapes at `fun _ => s + 1` (`d = coverMax`): an expectation of
a maximum, not a maximum of expectations. Both analyses run on the **same** valuation and the
minimum is taken after both full inequalities (`forecast_bankAmp`); for a profile it is the
forecast price `d★ = forecastPrice p n B` (`profile_bankAmp`).
-/

namespace leanSphincs.QuantumGame.Multi

open Spec Security ForsPrice Quantum.Expectation
open scoped ENNReal

theorem forecastPrice_eq_min (p : Profile) (n B : ℕ) :
    forecastPrice p n B = min (@streamPrice p.params (min B (n * 2^27)))
      (@MultiUser.Cover.coverMax _ _ (@MultiUser.Fors.Covers (@forsTrees p.params) (@forsHeight p.params))
        (@totalHeight p.params) (@subtreeHeight p.params) n p.limit) := by
  cases p <;> rfl

end leanSphincs.QuantumGame.Multi

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum StaticWave.Cut Security ForsPrice Quantum.Expectation Spec
open scoped ENNReal

/-- The constant part `u + 2^-168` of the fresh rate. -/
noncomputable abbrev rateFloor : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 160)⁻¹ + ((2 : ℝ≥0∞) ^ 168)⁻¹

/-- The bank and judge amplitude `(6 q √P + 4096) √(6 (u + d + 2^-168)) + 2^-42 + t φ`. -/
noncomputable def bankAmp (P q t : ℕ) (d φ : ℝ≥0∞) : ℝ≥0∞ :=
  (6 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 4096) * Parallel.Qrpm.portRateAt d + (2 ^ 42)⁻¹ + t * φ

theorem bankAmp_mono_price (P q t : ℕ) (φ : ℝ≥0∞) : Monotone fun d ↦ bankAmp P q t d φ :=
  fun _ _ h ↦ by
    simp only [bankAmp, Parallel.Qrpm.portRateAt]
    gcongr

/-- **The initial metered reserve is the bank amplitude.** -/
theorem bound_le_bankAmp {D : QReg} {C H Q : Type} (book : MeterBook D C H Q) {P q t : ℕ}
    {g : H} {cap : Q → ℕ} {A : QReg} {ρ : SubState (A × D)} {d φ : ℝ≥0∞}
    (hv : book.verify ≤ 4096) (hf : book.fixed ≤ (2 ^ 42)⁻¹) (hfee : book.fee ≤ φ)
    (hr : book.rate g cap ≤ 6 * (rateFloor + d)) (h0 : book.bank g cap ρ = 0) :
    book.bound (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) g q t cap ρ ≤ bankAmp P q t d φ * wt ρ ^ (2⁻¹ : ℝ) := by
  rw [book.bound_zero_bank _ q t h0, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have hr' : book.rate g cap ≤ 6 * (((2 : ℝ≥0∞) ^ 160)⁻¹ + d + ((2 : ℝ≥0∞) ^ 168)⁻¹) :=
    hr.trans_eq (by rw [add_right_comm])
  calc (book.verify + q * (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ))) *
        (book.rate g cap ^ (2⁻¹ : ℝ) * wt ρ ^ (2⁻¹ : ℝ)) + (book.fixed + t * book.fee) * wt ρ ^ (2⁻¹ : ℝ)
      ≤ (4096 + q * (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ))) *
          ((6 * (((2 : ℝ≥0∞) ^ 160)⁻¹ + d + ((2 : ℝ≥0∞) ^ 168)⁻¹)) ^ (2⁻¹ : ℝ) *
            wt ρ ^ (2⁻¹ : ℝ)) + ((2 ^ 42)⁻¹ + t * φ) * wt ρ ^ (2⁻¹ : ℝ) := by
        gcongr
    _ = bankAmp P q t d φ * wt ρ ^ (2⁻¹ : ℝ) := by
        rw [bankAmp, Parallel.Qrpm.portRateAt]
        ring

/-! ## Initial rates of the two forecasts -/

section rates

variable [Params] {n : ℕ} {H : Type} (seen : H → Fin n → Multiset View)
  {rt : (Fin n → Multiset View) → ℝ≥0∞} {x : ℝ≥0∞}

/-- The initial pooled rate at the residual total `cap ()`. -/
theorem pooled_startRate (hr : ∀ d, rt d ≤ freshRate x d) {g : H} (h0 : seen g = 0)
    (cap : Unit → ℕ) :
    tapeRate (Tapes.pooled n View) pooledRes seen rt g cap ≤ 6 * (x + streamPrice (cap ())) := by
  unfold tapeRate
  rw [h0]
  refine (Tapes.expect_mono hr).trans ?_
  rw [expect_freshRate]
  gcongr
  exact pooled_start _

/-- The initial separate rate at the residual vector `fun _ => s + 1`. -/
theorem separate_startRate (hr : ∀ d, rt d ≤ freshRate x d) {g : H} (h0 : seen g = 0) (s : ℕ) :
    tapeRate (Tapes.separate n View) separateRes seen rt g (fun _ ↦ s + 1) ≤
      6 * (x + MultiUser.Cover.coverMax
        (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight)) totalHeight subtreeHeight n s) := by
  unfold tapeRate
  rw [h0]
  refine (Tapes.expect_mono hr).trans ?_
  rw [expect_freshRate]
  exact le_of_eq (by rw [separateRes, id, separate_start])

end rates

/-! ## Bounded adversaries -/

variable [Params] {n P : ℕ} {I : Type} {R : I → QReg} {D : QReg} {C : Type}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}
  {φ : ℝ≥0∞}

section pooled

variable {H : Type} {seen : H → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {rt : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Unit → ℕ) → SubState (A × D) → Prop}
  {verify fixed fee : ℝ≥0∞}

/-- **The pooled forecast** at the residual total `t = min B (n * 2^27)`. -/
theorem pooled_bankAmp (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.pooled n View) pooledRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹)
    (hfee : fee ≤ φ) {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK)
    (g : H) (cl : C) (ρ : SubState (U × D))
    (hi : valid g cl q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev g (fun _ ↦ min B (n * 2^27)) ρ = 0)
    (hseen : seen g = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      bankAmp P q (min B (n * 2^27)) (streamPrice (min B (n * 2^27))) φ * wt ρ ^ (2⁻¹ : ℝ) :=
  (metered_pooled hv rules ha pk g cl ρ hi).trans
    (bound_le_bankAmp _ hver hfix hfee (pooled_startRate seen hr hseen _) h0)

end pooled

section separate

variable {H : Type} {seen : H → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {rt : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Fin n → ℕ) → SubState (A × D) → Prop}
  {verify fixed fee : ℝ≥0∞}

/-- **The separate forecast** at the residual vector `fun _ => s + 1`, metered at `t = min B (n * 2^27)`. -/
theorem separate_bankAmp (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.separate n View) separateRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹)
    (hfee : fee ≤ φ) {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK)
    (g : H) (cl : C) (ρ : SubState (U × D)) (hi : valid g cl q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ)
    (h0 : tapeBank (Tapes.separate n View) separateRes seen ev g (fun _ ↦ s + 1) ρ = 0)
    (hseen : seen g = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      bankAmp P q (min B (n * 2^27)) (MultiUser.Cover.coverMax
        (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight)) totalHeight subtreeHeight n s) φ *
        wt ρ ^ (2⁻¹ : ℝ) :=
  (metered_separate hv rules ha pk g cl ρ hi).trans
    (bound_le_bankAmp _ hver hfix hfee (separate_startRate seen hr hseen s) h0)

end separate

section both

variable {H H' : Type} {seen : H → Fin n → Multiset View} {seen' : H' → Fin n → Multiset View}
  {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {ev' : H' → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
  {rt rt' : (Fin n → Multiset View) → ℝ≥0∞}
  {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Unit → ℕ) → SubState (A × D) → Prop}
  {valid' : ∀ {A : QReg}, H' → C → ℕ → ℕ → (Fin n → ℕ) → SubState (A × D) → Prop}
  {verify fixed fee verify' fixed' fee' : ℝ≥0∞}

/-- **Both forecasts, one valuation**: the bank amplitude at the minimum of the two initial
prices. -/
theorem forecast_bankAmp (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.pooled n View) pooledRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    (rules' : MeterRules val layer iss
      (meterTape (Tapes.separate n View) separateRes seen' ev' rt' valid' verify' fixed' fee')
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hr' : ∀ d, rt' d ≤ freshRate rateFloor d)
    (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹) (hfee : fee ≤ φ)
    (hver' : verify' ≤ 4096) (hfix' : fixed' ≤ (2 ^ 42)⁻¹) (hfee' : fee' ≤ φ)
    {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK) (g : H) (g' : H')
    (cl : C) (ρ : SubState (U × D))
    (hi : valid g cl q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev g (fun _ ↦ min B (n * 2^27)) ρ = 0)
    (hseen : seen g = 0) (hi' : valid' g' cl q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ)
    (h0' : tapeBank (Tapes.separate n View) separateRes seen' ev' g' (fun _ ↦ s + 1) ρ = 0)
    (hseen' : seen' g' = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      bankAmp P q (min B (n * 2^27)) (min (streamPrice (min B (n * 2^27)))
        (MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
          totalHeight subtreeHeight n s)) φ * wt ρ ^ (2⁻¹ : ℝ) := by
  rcases min_choice (streamPrice (min B (n * 2^27)))
    (MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
      totalHeight subtreeHeight n s) with e | e <;> rw [e]
  · exact pooled_bankAmp hv rules hr hver hfix hfee ha pk g cl ρ hi h0 hseen
  · exact separate_bankAmp hv rules' hr' hver' hfix' hfee' ha pk g' cl ρ hi' h0' hseen'

end both

end leanSphincs.QuantumGame.Multi.Qrpm
