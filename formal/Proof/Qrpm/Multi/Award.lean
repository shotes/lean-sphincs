module

public import Proof.Qrpm.Multi.Forecast
public import Proof.Qrpm.Multi.Arithmetic

@[expose] public section

/-!
# The surviving bank and judge at the forecast price

For a profile `p` with forged-user cap `s = p.limit` and `t = attempts p n B = min B (n * 2^27)` signing
attempts, the two metered analyses of the same valuation (pooled tapes at `t`, separate tapes at
`fun _ => s + 1`) give the bank amplitude at the forecast price `d★ = forecastPrice p n B`
(`profile_bankAmp`), and with the per-attempt fee `fSign p` of every signing attempt
(`profile_fSign`). In probability this is `bankAmp² · wt` (`profile_fSign_sq`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum StaticWave.Cut Security ForsPrice Quantum.Expectation Spec
open scoped ENNReal

variable {n P : ℕ} {I : Type} {R : I → QReg} {D : QReg} {C : Type}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}
  {H H' : Type} {φ : ℝ≥0∞} {verify fixed fee verify' fixed' fee' : ℝ≥0∞}

/-- **The forecast price.** Under the parameters of a profile `p`, the pooled and the separate
metered analyses of the same valuation give the bank amplitude at `forecastPrice p n B`. -/
theorem profile_bankAmp (p : Profile) [inst : Params] (hp : inst = p.params)
    {seen : H → Fin n → Multiset View} {seen' : H' → Fin n → Multiset View}
    {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {ev' : H' → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {rt rt' : (Fin n → Multiset View) → ℝ≥0∞}
    {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Unit → ℕ) → SubState (A × D) → Prop}
    {valid' : ∀ {A : QReg}, H' → C → ℕ → ℕ → (Fin n → ℕ) → SubState (A × D) → Prop}
    (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.pooled n View) pooledRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    (rules' : MeterRules val layer iss
      (meterTape (Tapes.separate n View) separateRes seen' ev' rt' valid' verify' fixed' fee')
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hr' : ∀ d, rt' d ≤ freshRate rateFloor d)
    (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹) (hfee : fee ≤ φ)
    (hver' : verify' ≤ 4096) (hfix' : fixed' ≤ (2 ^ 42)⁻¹) (hfee' : fee' ≤ φ)
    {a : Adversary n P R} {q B : ℕ} (ha : Capped a q B p.limit) (pk : Fin n → PK) (g : H)
    (g' : H') (cl : C) (ρ : SubState (U × D))
    (hi : valid g cl q (attempts p n B) (fun _ ↦ attempts p n B) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev g (fun _ ↦ attempts p n B) ρ = 0)
    (hseen : seen g = 0) (hi' : valid' g' cl q (attempts p n B) (fun _ ↦ p.limit + 1) ρ)
    (h0' : tapeBank (Tapes.separate n View) separateRes seen' ev' g' (fun _ ↦ p.limit + 1) ρ = 0)
    (hseen' : seen' g' = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      bankAmp P q (attempts p n B) (forecastPrice p n B) φ * wt ρ ^ (2⁻¹ : ℝ) := by
  subst hp
  let := p.params
  rw [forecastPrice_eq_min]
  exact forecast_bankAmp hv rules rules' hr hr' hver hfix hfee hver' hfix' hfee' ha pk g g' cl ρ
    hi h0 hseen hi' h0' hseen'

/-- **The per-attempt fee `fSign`.** Both books charge at most `fSign p` per signing attempt. -/
theorem profile_fSign (p : Profile) [inst : Params] (hp : inst = p.params)
    {seen : H → Fin n → Multiset View} {seen' : H' → Fin n → Multiset View}
    {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {ev' : H' → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {rt rt' : (Fin n → Multiset View) → ℝ≥0∞}
    {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Unit → ℕ) → SubState (A × D) → Prop}
    {valid' : ∀ {A : QReg}, H' → C → ℕ → ℕ → (Fin n → ℕ) → SubState (A × D) → Prop}
    (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.pooled n View) pooledRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    (rules' : MeterRules val layer iss
      (meterTape (Tapes.separate n View) separateRes seen' ev' rt' valid' verify' fixed' fee')
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hr' : ∀ d, rt' d ≤ freshRate rateFloor d)
    (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹) (hfee : fee ≤ fSign p)
    (hver' : verify' ≤ 4096) (hfix' : fixed' ≤ (2 ^ 42)⁻¹) (hfee' : fee' ≤ fSign p)
    {a : Adversary n P R} {q B : ℕ} (ha : Capped a q B p.limit) (pk : Fin n → PK) (g : H)
    (g' : H') (cl : C) (ρ : SubState (U × D))
    (hi : valid g cl q (attempts p n B) (fun _ ↦ attempts p n B) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev g (fun _ ↦ attempts p n B) ρ = 0)
    (hseen : seen g = 0) (hi' : valid' g' cl q (attempts p n B) (fun _ ↦ p.limit + 1) ρ)
    (h0' : tapeBank (Tapes.separate n View) separateRes seen' ev' g' (fun _ ↦ p.limit + 1) ρ = 0)
    (hseen' : seen' g' = 0) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤
      bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) * wt ρ ^ (2⁻¹ : ℝ) :=
  profile_bankAmp p hp hv rules rules' hr hr' hver hfix hfee hver' hfix' hfee' ha pk g g' cl ρ
    hi h0 hseen hi' h0' hseen'

/-- **In probability**: the value is at most `bankAmp² · wt` at the forecast price and `fSign`. -/
theorem profile_fSign_sq (p : Profile) [inst : Params] (hp : inst = p.params)
    {seen : H → Fin n → Multiset View} {seen' : H' → Fin n → Multiset View}
    {ev : H → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {ev' : H' → (Fin n → Multiset View) → ∀ {A : QReg}, SubState (A × D) → ℝ≥0∞}
    {rt rt' : (Fin n → Multiset View) → ℝ≥0∞}
    {valid : ∀ {A : QReg}, H → C → ℕ → ℕ → (Unit → ℕ) → SubState (A × D) → Prop}
    {valid' : ∀ {A : QReg}, H' → C → ℕ → ℕ → (Fin n → ℕ) → SubState (A × D) → Prop}
    (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss
      (meterTape (Tapes.pooled n View) pooledRes seen ev rt valid verify fixed fee)
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) pooledCost (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    (rules' : MeterRules val layer iss
      (meterTape (Tapes.separate n View) separateRes seen' ev' rt' valid' verify' fixed' fee')
      (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)) separateCost (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    (hr : ∀ d, rt d ≤ freshRate rateFloor d) (hr' : ∀ d, rt' d ≤ freshRate rateFloor d)
    (hver : verify ≤ 4096) (hfix : fixed ≤ (2 ^ 42)⁻¹) (hfee : fee ≤ fSign p)
    (hver' : verify' ≤ 4096) (hfix' : fixed' ≤ (2 ^ 42)⁻¹) (hfee' : fee' ≤ fSign p)
    {a : Adversary n P R} {q B : ℕ} (ha : Capped a q B p.limit) (pk : Fin n → PK) (g : H)
    (g' : H') (cl : C) (ρ : SubState (U × D))
    (hi : valid g cl q (attempts p n B) (fun _ ↦ attempts p n B) ρ)
    (h0 : tapeBank (Tapes.pooled n View) pooledRes seen ev g (fun _ ↦ attempts p n B) ρ = 0)
    (hseen : seen g = 0) (hi' : valid' g' cl q (attempts p n B) (fun _ ↦ p.limit + 1) ρ)
    (h0' : tapeBank (Tapes.separate n View) separateRes seen' ev' g' (fun _ ↦ p.limit + 1) ρ = 0)
    (hseen' : seen' g' = 0) :
    val (a pk) cl ρ ≤ bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2 * wt ρ :=
  le_sq_of_root (profile_fSign p hp hv rules rules' hr hr' hver hfix hfee hver' hfix' hfee' ha pk
    g g' cl ρ hi h0 hseen hi' h0' hseen')

end leanSphincs.QuantumGame.Multi.Qrpm
