module

public import Proof.Quantum.StaticWave.Reserve
public import Proof.Quantum.Stopped.ViewStream
public import Proof.Quantum.Curves.Rates

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped Security Base.Domination Spec _root_.Quantum _root_.Quantum.QuantumRuntime
open scoped ENNReal

variable {V : Type} [Fintype V] {d : Multiset V} {n : ℕ}

noncomputable def forecast (φ : Multiset V → ℝ≥0∞) (d : Multiset V) (n : ℕ) : ℝ≥0∞ :=
  avg fun t : Fin n → V ↦ φ (d + (List.ofFn t : Multiset V))

theorem forecast_zero (φ : Multiset V → ℝ≥0∞) (d : Multiset V) : forecast φ d 0 = φ d := by
  unfold forecast
  simp only [List.ofFn_zero, Multiset.coe_nil, add_zero, avg_const]

theorem forecast_succ (φ : Multiset V → ℝ≥0∞) (d : Multiset V) (n : ℕ) :
    forecast φ d (n+1) = avg fun v ↦ forecast φ (d + {v}) n := by
  unfold forecast
  rw [← avg_equiv (Fin.consEquiv fun _ => V), avg_prod]
  refine avg_congr fun v => avg_congr fun t => ?_
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    ← Multiset.cons_coe, add_assoc, Multiset.singleton_add]

theorem forecast_mono {φ : Multiset V → ℝ≥0∞} (h : Monotone' φ) (n : ℕ) :
    Monotone' (fun d ↦ forecast φ d n) := fun _ _ hab ↦
  avg_mono fun _ ↦ h _ _ (Multiset.add_le_add_right hab)

variable [Nonempty V]

theorem forecast_weaken {φ : Multiset V → ℝ≥0∞} (h : Monotone' φ) :
    forecast φ d n ≤ forecast φ d (n+1) := by
  rw [forecast_succ, ← avg_const (T := V) (forecast φ d n)]
  exact avg_mono fun v ↦ forecast_mono h n _ _ (Multiset.le_add_right d {v})

theorem forecast_le {φ : Multiset V → ℝ≥0∞} (h : Monotone' φ) : φ d ≤ forecast φ d n := by
  rw [← avg_const (T := Fin n → V) (φ d)]
  exact avg_mono fun _ ↦ h _ _ (Multiset.le_add_right _ _)

theorem forecast_stopped {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y]
    {hit : Y → Bool} {view : Y → V} {c : ℕ} (hc : Fibers hit view c)
    {ds : List D} (hds : ds.Nodup) {φ : Multiset V → ℝ≥0∞} (hφ : Monotone' φ) :
    avg (fun f : D → Y ↦ forecast φ (d + disclose (kept hit view (grindR hit f ds))) n) ≤
      forecast φ d (n+1) := by
  rw [forecast_succ]
  exact avg_kept_le hc hds (forecast_mono hφ n) d

theorem forecast_two {φ ψ η : Multiset V → ℝ≥0∞}
    (h : ∀ t : Fin n → V, φ (d + (List.ofFn t : Multiset V)) ^ (2⁻¹ : ℝ) ≤
      ψ (d + (List.ofFn t : Multiset V)) ^ (2⁻¹ : ℝ) + η (d + (List.ofFn t : Multiset V)) ^ (2⁻¹ : ℝ)) :
    forecast φ d n ^ (2⁻¹ : ℝ) ≤ forecast ψ d n ^ (2⁻¹ : ℝ) + forecast η d n ^ (2⁻¹ : ℝ) :=
  Compare.avg_two _ _ _ h

theorem forecast_mul (φ : Multiset V → ℝ≥0∞) (d : Multiset V) (n : ℕ) (x : ℝ≥0∞) :
    forecast (fun v ↦ φ v * x) d n = forecast φ d n * x := by
  simp only [forecast, avg, ← Finset.sum_mul, mul_assoc]

theorem forecast_rate [Params] (c e : ℝ≥0∞) (n : ℕ) :
    forecast (fun v ↦ c * (e + ForsPrice.price v)) 0 n =
      c * (e + Quantum.Expectation.streamPrice n) := by
  simp only [forecast, zero_add, avg_mul, avg_add, avg_const]
  rw [avg_eq_freshAvg]
  rfl

theorem forecast_price_le (p : Profile) {s : ℕ} (hs : s ≤ p.limit) :
    letI := p.params
    Quantum.Expectation.streamPrice s ≤ Curves.priceBound p := by
  cases p with
  | automated => exact Quantum.Expectation.streamPrice_automated_le_of_le hs
  | standard => exact Quantum.Expectation.streamPrice_standard_le_of_le hs

end leanSphincs.QuantumGame.StaticWave.Cut
