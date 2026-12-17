module

public import Proof.Qrpm.Assembly.MassHybrid

@[expose] public section

/-!
# First-meeting estimates inside the joint mass

On the good set the game at a padded table is the realized template at hidden values `w t`
agreeing, off a set `B t` of charged coordinates, with the reparametrized data `v t`. Mismatch's
`totalWeight_portMass_le_mismatch` then pays the hidden mass at the table by the mass at the data
plus `N` times the first-meeting record mass `revW (B t)` (records meeting `B t` from labels
avoiding it).

* `uavg_mask_portMass_le_mismatch`: masked over the good set, for any ports `Q`.
* `uavg_mask_portMass_le_joint`: with `N = 6q` sponge calls, a data mass at most `6q κ₀` and an
  averaged first-meeting mass at most `c`, the table mass is at most `6q (κ₀ + c)`: the mismatch
  enters the **same** per-call weight, under the one square root of `hybTermS`.
* `avg_le_of_injOn_coords`: an average over a good set through an injection into
  `P × (V × K)`, and `uavg_mask_revW_le` (**the first-meeting estimate**):
  when the charged sets are indexed by a coordinate `k` the run ignores, every candidate lies in
  at most `ε |K|` of them and every path records at most `R` candidates, the masked first-meeting
  mass is at most `R ε`.
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

/-! ## Averages through an injection into coordinates -/

section coords

/-- **An average through an injection on a good set**: `e` maps `Θ` into `P × (V × K)`, injectively
on `G`, with `|P| |V × K| ≤ |Θ|`; if `r ≤ g ∘ e` on `G` and `g` sums over `V × K` to at most
`μ |V| |K|` for every `p`, the average of `r` over `G` (`0` elsewhere) is at most `μ`. -/
theorem avg_le_of_injOn_coords {Θ P V K : Type*} [Fintype Θ] [Fintype P] [Fintype V]
    [Fintype K] (e : Θ → P × (V × K)) (G : Θ → Prop) [DecidablePred G]
    (hinj : Set.InjOn e {t | G t})
    (hcard : Fintype.card P * Fintype.card (V × K) ≤ Fintype.card Θ)
    (r : Θ → ℝ≥0∞) (g : P → V → K → ℝ≥0∞) (hr : ∀ t, G t → r t ≤ g (e t).1 (e t).2.1 (e t).2.2)
    (μ : ℝ≥0∞) (hg : ∀ p, ∑ v, ∑ k, g p v k ≤ μ * (Fintype.card V * Fintype.card K)) :
    uavg (fun t ↦ if G t then r t else 0) ≤ μ := by
  classical
  unfold uavg
  have hsum : ∑ t, (if G t then r t else 0) ≤ μ * Fintype.card Θ := by
    rw [← Finset.sum_filter]
    have himg : ∑ t ∈ Finset.univ.filter G, g (e t).1 (e t).2.1 (e t).2.2 =
        ∑ y ∈ (Finset.univ.filter G).image e, g y.1 y.2.1 y.2.2 :=
      (Finset.sum_image (f := fun y : P × (V × K) ↦ g y.1 y.2.1 y.2.2) fun a ha b hb h ↦
        hinj (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 h).symm
    calc ∑ t ∈ Finset.univ.filter G, r t
        ≤ ∑ t ∈ Finset.univ.filter G, g (e t).1 (e t).2.1 (e t).2.2 :=
          Finset.sum_le_sum fun t ht ↦ hr t (Finset.mem_filter.mp ht).2
      _ ≤ ∑ y : P × (V × K), g y.1 y.2.1 y.2.2 := by
          rw [himg]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ p, ∑ v, ∑ k, g p v k := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun p _ ↦ Fintype.sum_prod_type _
      _ ≤ ∑ _p : P, μ * (Fintype.card V * Fintype.card K) := Finset.sum_le_sum fun p _ ↦ hg p
      _ = μ * ((Fintype.card P : ℝ≥0∞) * Fintype.card (V × K)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
          ring
      _ ≤ μ * Fintype.card Θ := mul_le_mul' le_rfl (by exact_mod_cast hcard)
  by_cases h0 : (Fintype.card Θ : ℝ≥0∞) = 0
  · have hΘ : IsEmpty Θ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    simp [Finset.univ_eq_empty]
  · calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ t, (if G t then r t else 0)
        ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * (μ * Fintype.card Θ) := mul_le_mul' le_rfl hsum
      _ = μ := by
          rw [mul_comm μ, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _),
            one_mul]

end coords

/-! ## The mismatch, masked -/

section mismatch

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {L : LocalSig.{u, v}} {Ω : QReg → Type w}
  {Θ : Type*} [Fintype Θ]

/-- **The masked mismatch for port masses.** On the good set `G` let the hidden values `w t` of
the table agree off the charged coordinates `B t` with the data `v t`, the templates reveal
before they program and keep the label, the initial states sit on the memory label `m₀.1`,
disjoint from every `B t`, and every path call the ports `Q` at most `N` times. Then the masked
mass at the table is at most the masked mass at the data plus `N` times the masked first-meeting
record mass. -/
theorem uavg_mask_portMass_le_mismatch (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (G : Θ → Prop) [DecidablePred G] (y : Θ → QuantumComp L (tmplSpec X Z S D M good) Ω A)
    (hdisc : ∀ t, Disc (y t) ∅) (hy : ∀ t, KeepsLab (y t))
    (ρ : Θ → Matrix (A × QReg.of (HwReg X Z (Finset S × M)))
      (A × QReg.of (HwReg X Z (Finset S × M))) ℂ) (hρ : ∀ t, (ρ t).PosSemidef)
    (hs : ∀ t, QuerySupportedOn (fun p : A × QReg.of (HwReg X Z (Finset S × M)) ↦ p.2.2.2.1)
      {m₀.1} (ρ t))
    (B : Θ → Finset S) (hB : ∀ t, Disjoint m₀.1 (B t))
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q] (Hh : Θ → Set Z) (Hk Hk' : Θ → Set X)
    (w v : Θ → (s : S) → D s) (hv : ∀ t, G t → Agree (Finset.univ \ B t) (w t) (v t)) {N : ℕ}
    (hN : ∀ t, IFreeM.IsChargeBound (realizeT (w t) (y t))
      (portCharge fun i ↦ if Q i then 1 else 0) N) :
    uavg (fun t ↦ if G t then (runtimeR m₀).totalWeight I (portMass Q (Hh t) (Hk t) (Hk' t))
        (realizeT (w t) (y t)) (ρ t) else 0) ≤
      uavg (fun t ↦ if G t then (runtimeR m₀).totalWeight I (portMass Q (Hh t) (Hk t) (Hk' t))
        (realizeT (v t) (y t)) (ρ t) else 0) +
      N * uavg (fun t ↦ if G t then revW m₀ I (B t) (realizeT (v t) (y t)) (ρ t) else 0) := by
  rw [← uavg_const_mul, ← uavg_add]
  refine uavg_mono fun t ↦ ?_
  by_cases hG : G t
  · simp only [hG, ↓reduceIte]
    exact totalWeight_portMass_le_mismatch m₀ I (y t) (hdisc t) (hy t) (ρ t) (hρ t) (hs t) (B t)
      (hB t) Q (Hh t) (Hk t) (Hk' t) (hv t hG) (hN t)
  · simp [hG]

/-- **The mismatch inside the joint weight**: with at most `6q` calls of the ports `Q`, a masked
data mass at most `6q κ₀` and a masked first-meeting mass at most `c`, the masked table mass is
at most `6q (κ₀ + c)`. -/
theorem uavg_mask_portMass_le_joint (m₀ : Finset S × M) (I : L.Interp) {A : QReg}
    (G : Θ → Prop) [DecidablePred G] (y : Θ → QuantumComp L (tmplSpec X Z S D M good) Ω A)
    (hdisc : ∀ t, Disc (y t) ∅) (hy : ∀ t, KeepsLab (y t))
    (ρ : Θ → Matrix (A × QReg.of (HwReg X Z (Finset S × M)))
      (A × QReg.of (HwReg X Z (Finset S × M))) ℂ) (hρ : ∀ t, (ρ t).PosSemidef)
    (hs : ∀ t, QuerySupportedOn (fun p : A × QReg.of (HwReg X Z (Finset S × M)) ↦ p.2.2.2.1)
      {m₀.1} (ρ t))
    (B : Θ → Finset S) (hB : ∀ t, Disjoint m₀.1 (B t))
    (Q : (recHwSpec X Z S M).Port → Prop) [DecidablePred Q] (Hh : Θ → Set Z) (Hk Hk' : Θ → Set X)
    (w v : Θ → (s : S) → D s) (hv : ∀ t, G t → Agree (Finset.univ \ B t) (w t) (v t)) (q : ℕ)
    (hN : ∀ t, IFreeM.IsChargeBound (realizeT (w t) (y t))
      (portCharge fun i ↦ if Q i then 1 else 0) (6 * q)) (κ₀ c : ℝ≥0∞)
    (hκ₀ : uavg (fun t ↦ if G t then (runtimeR m₀).totalWeight I
      (portMass Q (Hh t) (Hk t) (Hk' t)) (realizeT (v t) (y t)) (ρ t) else 0) ≤
        ((6 * q : ℕ) : ℝ≥0∞) * κ₀)
    (hc : uavg (fun t ↦ if G t then revW m₀ I (B t) (realizeT (v t) (y t)) (ρ t) else 0) ≤ c) :
    uavg (fun t ↦ if G t then (runtimeR m₀).totalWeight I (portMass Q (Hh t) (Hk t) (Hk' t))
        (realizeT (w t) (y t)) (ρ t) else 0) ≤ ((6 * q : ℕ) : ℝ≥0∞) * (κ₀ + c) :=
  (uavg_mask_portMass_le_mismatch m₀ I G y hdisc hy ρ hρ hs B hB Q Hh Hk Hk' w v hv hN).trans
    ((add_le_add hκ₀ (mul_le_mul_of_nonneg_left hc zero_le)).trans_eq (mul_add _ _ _).symm)

/-- **The first-meeting estimate.** The table `Θ` maps by `e` into data `P`, hidden values `V` and
a coordinate `K` the game ignores, injectively on the good set `G` with `|P| |V × K| ≤ |Θ|`. On
`G` the first-meeting mass at `t` is that of the game `x p v` at the image for the charged set
`Bk k` of its coordinate. If the charged sets lie in candidates `J`, each candidate lies in at most
`ε |K|` of them, every path records at most `R` candidates, and the traces are at most `1`, then
the masked first-meeting mass is at most `R ε`. -/
theorem uavg_mask_revW_le {P V K : Type*} [Fintype P] [Fintype V] [Fintype K]
    (m₀ : Finset S × M) (I : L.Interp) {A : QReg} (e : Θ → P × (V × K)) (G : Θ → Prop)
    [DecidablePred G] (hinj : Set.InjOn e {t | G t})
    (hcard : Fintype.card P * Fintype.card (V × K) ≤ Fintype.card Θ)
    (x : P → V → QuantumComp L (recHwSpec X Z S M) Ω A)
    (ρ : Matrix (A × QReg.of (HwReg X Z (Finset S × M))) (A × QReg.of (HwReg X Z (Finset S × M)))
      ℂ) (hρ : ρ.PosSemidef) (hρ1 : ENNReal.ofReal ρ.trace.re ≤ 1)
    (r : Θ → ℝ≥0∞) (Bk : K → Finset S)
    (hr : ∀ t, G t → r t ≤ revW m₀ I (Bk (e t).2.2) (x (e t).1 (e t).2.1) ρ)
    (J : Finset S) (hBJ : ∀ k, Bk k ⊆ J) (ε : ℝ≥0∞)
    (hε : ∀ s ∈ J, ((Finset.univ.filter fun k ↦ s ∈ Bk k).card : ℝ≥0∞) ≤ ε * Fintype.card K)
    {R : ℕ} (hR : ∀ p v, IFreeM.IsChargeBound (x p v) (portCharge (candCharge X Z M J)) R) :
    uavg (fun t ↦ if G t then r t else 0) ≤ R * ε := by
  refine avg_le_of_injOn_coords e G hinj hcard r (fun p v k ↦ revW m₀ I (Bk k) (x p v) ρ) hr
    (R * ε) fun p ↦ ?_
  calc ∑ v, ∑ k, revW m₀ I (Bk k) (x p v) ρ
      ≤ ∑ _v : V, Fintype.card K * (R * ε * ENNReal.ofReal ρ.trace.re) :=
        Finset.sum_le_sum fun v _ ↦ sum_revW_le m₀ I (x p v) hρ Bk J hBJ ε hε (hR p v)
    _ ≤ ∑ _v : V, Fintype.card K * (R * ε * 1) := by gcongr
    _ = R * ε * (Fintype.card V * Fintype.card K) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end mismatch

end leanSphincs.QuantumGame.Qrpm.Mass

end
