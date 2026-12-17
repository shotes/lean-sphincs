module

public import Proof.Qrpm.Assembly.TrialWitCross
public import Proof.Quantum.StaticWave.StoppedPay
public import Proof.Quantum.StaticWave.Diagonal

@[expose] public section

/-!
# The reserve through a guarded digest call

`call_reserve`: let the continuation `F` of a guarded call be bounded, on the leaves, by
`reserve (a y · Φ) (a y · c · wt) (a y · wt) k e`, where `y` is the digest the call answers, `a`
any digest weights and `Φ σ = forecast (fun v ↦ mass (E v) σ) e₀ n` a forecast of 0/1 events.
If the three reads enter every `E v` from outside only with masses `ηK, ηK', ηH` (`CrossK`,
`CrossK'`, `CrossH`), the call is bounded by
`reserve (avg a · Φ) (avg a · c · wt) (avg a · wt) k (e + √ηK + √ηK' + √ηH + 2√(2/|Z|))` at its input; the `k'` and `h`
crossings are needed only on the states witnessing the measured records (`WG₁`, `WG₂`).
No stability of the events under the reads is assumed: the mass already in `E v` keeps its
correlation with the uniform digest, and only the reads pay for new mass.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

theorem mul_avg {T : Type} [Fintype T] (c : ℝ≥0∞) (f : T → ℝ≥0∞) :
    c * avg f = avg fun t ↦ c * f t :=
  (avg_mul c f).symm

theorem forecast_eq {V : Type} [Fintype V] (φ : Multiset V → ℝ≥0∞) (d : Multiset V) (n : ℕ) :
    forecast φ d n = avg fun t : Fin n → V ↦ φ (d + (List.ofFn t : Multiset V)) :=
  rfl

theorem sq_root (δ w : ℝ≥0∞) : (δ ^ 2 * w) ^ (2⁻¹ : ℝ) = δ * w ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))
  (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)
  (G₁ : X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  {V : Type} [Fintype V] [Nonempty V]

local notation "St" => Live.State X Z S M

/-- The forecast potential of a family of events. -/
noncomputable def pot (E : Multiset V → Set (Live.State X Z S M)) (e₀ : Multiset V) (n : ℕ)
    {B : QReg} (σ : SubState (B × Live.State X Z S M)) : ℝ≥0∞ :=
  forecast (fun v ↦ diagMass {x : B × Live.State X Z S M | x.2 ∈ E v} σ.matrix) e₀ n

theorem pot_le_wt (E : Multiset V → Set St) (e₀ : Multiset V) (n : ℕ) {B : QReg}
    (σ : SubState (B × St)) : pot E e₀ n σ ≤ wt σ :=
  avg_le fun _ ↦ diagMass_le (σ := σ.matrix) _ σ.posSemidef

/-- **The reserve through one guarded call.** -/
theorem call_reserve (s : X × Z) (u : X × Z → M → Option X → M) (a : HashOutput → ℝ≥0∞)
    (E : Multiset V → Set St) (e₀ : Multiset V) (n : ℕ) (c k e : ℝ≥0∞) {T : ℕ}
    {ηK ηK' ηH : ℝ≥0∞}
    (hG₁ : ∀ r₁, G₁ s r₁ ⊆ {t | Fresh true (wv π s r₁).1 t})
    (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hK : ∀ v, CrossK (A := A) m₀ π p mat y f s T ηK (E v))
    (hK' : ∀ v, CrossK' (A := A) m₀ π p mat y f (WG₁ G₁) s T ηK' (E v))
    (hH : ∀ v, CrossH (A := A) m₀ π p mat y f (WG₂ π G₁ G₂) s u T ηH (E v)) {t : ℕ}
    (ht : t + 2 ≤ T)
    {ρ : SubState (A × St)} (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix)
    (hg : Graded π p mat y f t ρ)
    {F : Option Z × (Finset S × M) → Option Z × (Finset S × M) → HashOutput → SubState (A × St) → ℝ≥0∞}
    (hF : ∀ r₁ r₂ r₃, F r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      reserve (a (tout π s r₁ r₂ r₃) * pot E e₀ n (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃))
        (a (tout π s r₁ r₂ r₃) * (c * wt (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃)))
        (a (tout π s r₁ r₂ r₃) * wt (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃)) k e) :
    trialG m₀ π G₁ G₂ s u F ρ ^ (2⁻¹ : ℝ) ≤
      reserve (avg a * pot E e₀ n ρ) (avg a * (c * wt ρ)) (avg a * wt ρ) k
        (e + (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ))) := by
  set δ := ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
    2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)
  let g := g₃ m₀ π G₁ G₂ s u ρ
  let tt := tout (S := S) (M := M) π s
  have h₀ := reserve_tsum fun r₁ ↦ reserve_tsum fun r₂ ↦ reserve_tsum fun r₃ ↦ hF r₁ r₂ r₃
  -- the weight
  have hW : ∑' r₁, ∑' r₂, ∑' r₃, a (tt r₁ r₂ r₃) * wt (g r₁ r₂ r₃) ≤ avg a * wt ρ := by
    have h := crossV_univ m₀ π G₁ u a hG₂ ρ (A := A)
    rw [crossV_eq] at h
    simp only [diag_univ] at h
    exact h
  have hR : ∑' r₁, ∑' r₂, ∑' r₃, a (tt r₁ r₂ r₃) * (c * wt (g r₁ r₂ r₃)) ≤ avg a * (c * wt ρ) := by
    simp only [mul_left_comm _ c, ENNReal.tsum_mul_left]
    exact mul_le_mul_right hW _
  -- the event
  have hP : (∑' r₁, ∑' r₂, ∑' r₃, a (tt r₁ r₂ r₃) * pot E e₀ n (g r₁ r₂ r₃)) ^ (2⁻¹ : ℝ) ≤
      (avg a * pot E e₀ n ρ) ^ (2⁻¹ : ℝ) + δ * (avg a * wt ρ) ^ (2⁻¹ : ℝ) := by
    have he : (∑' r₁, ∑' r₂, ∑' r₃, a (tt r₁ r₂ r₃) * pot E e₀ n (g r₁ r₂ r₃)) =
        avg fun t : Fin n → V ↦ crossV m₀ π G₁ G₂ s u a (E (e₀ + (List.ofFn t : Multiset V))) ρ := by
      simp only [pot, forecast_eq, mul_avg, crossV_eq]
      rw [avg_tsum]
      refine tsum_congr fun r₁ ↦ ?_
      rw [avg_tsum]
      refine tsum_congr fun r₂ ↦ ?_
      rw [avg_tsum]
    have h₂ := Compare.avg_two
      (fun t : Fin n → V ↦ crossV m₀ π G₁ G₂ s u a (E (e₀ + (List.ofFn t : Multiset V))) ρ)
      (fun t ↦ avg a * diagMass {x : A × St | x.2 ∈ E (e₀ + (List.ofFn t : Multiset V))} ρ.matrix)
      (fun _ ↦ δ ^ 2 * (avg a * wt ρ)) fun t ↦ by
        exact (cross_leW m₀ π p mat y f a _ hG₁ hG₂ (hK _) (hK' _) (hH _) ht hρ hg).trans
          (add_le_add le_rfl (le_of_eq (sq_root _ _).symm))
    rw [he]
    refine h₂.trans (le_of_eq ?_)
    rw [avg_const, avg_mul, sq_root]
    rfl
  refine h₀.trans ((reserve_mono le_rfl hR hW le_rfl le_rfl).trans ?_)
  exact reserve_pay k e δ hP

end leanSphincs.QuantumGame.Qrpm.Trial
