module

public import Proof.Qrpm.Parallel.Round

@[expose] public section

/-!
# The graded comparison of the mixed sublayers

The two grouped runtimes `mix1R` and `mixR` differ, at a sublayer with ports `b`, only where some
lane queries a hidden cell of **its own** port that is not hardwired (`layerSet`): no gate changes
the address vector or the hardwired cells, and off this set every lane reads the same value in
both runtimes. The bound is on the norm of the difference of the **whole layer operators**, with
one bad-support union, not a sum of `P` scalar distances; lanes may repeat addresses, mix the
three ports and query related inputs. Only the union bound on masses (`layerMass_le_sum`) is
linear in the lanes.

* **Layer difference** (`tsum_layer_sub_le`): `‖(V₂ - V₁) σ‖² ≤ 4 · mass(⋃ⱼ Eⱼ, σ)`.
* **Lane masses do not see the ports** (`laneMass_conj_hwPort`): a lane set reads only the
  addresses and the hardwired cells, which every port keeps.
* **The graded hybrid** (`sqrt_win_mix1R_le_graded`): one square root per quantum call, so one per
  **sublayer** of a grouped program, while the read mass is summed over all calls.
* **Sublayers summed** (`sqrt_win_mix1R_le_total`, `uavg_win_mix1R_le_total`): with at most `n`
  quantum calls on every path, Cauchy-Schwarz over the sublayers only gives
  `√P₁ ≤ √P₂ + √(4 n μ) + √ν`, with `μ` the total lane mass.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Round

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Parallel

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-! ## Union of the lanes -/

section sets

variable {M : Type} [Fintype M] [DecidableEq M]

theorem layerSet_eq_iUnion (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort) :
    layerSet (M := M) Hh Hk Hk' b = ⋃ j, laneSet Hh Hk Hk' b j := by
  ext p
  simp [layerSet, laneSet]

/-- **The union bound**: the layer mass is at most the sum of the lane masses, even when lanes
repeat addresses or mix ports. -/
theorem layerMass_le_sum (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ) :
    layerMass Hh Hk Hk' b σ ≤ ∑ j, laneMass Hh Hk Hk' b j σ := by
  rw [layerMass, layerSet_eq_iUnion]
  exact diagMass_iUnion_le _ σ

/-- Lane sets depend only on the addresses and the hardwired cells. -/
theorem mem_laneSet_congr (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P) (q q' : Lane X Z b × HwReg X Z M) (h1 : q.1.1 = q'.1.1) (h2 : q.2.2 = q'.2.2) :
    q ∈ laneSet Hh Hk Hk' b j ↔ q' ∈ laneSet Hh Hk Hk' b j := by
  simp [laneSet, h1, h2]

theorem mem_layerSet_congr (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (q q' : Lane X Z b × HwReg X Z M) (h1 : q.1.1 = q'.1.1) (h2 : q.2.2 = q'.2.2) :
    q ∈ layerSet Hh Hk Hk' b ↔ q' ∈ layerSet Hh Hk Hk' b := by
  simp [layerSet, h1, h2]

end sets

variable [AddCommGroup X] [AddCommGroup Z]

/-! ## The difference of the layer operators -/

section layer

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Off the hidden cells that are not hardwired, both runtimes read the same value. -/
theorem read2_eq_read1 {Hh : Set Z} {Hk Hk' : Set X} {L : Hw X Z} (hL : Covers L Hh Hk Hk')
    (i : SpongePort) (s : HwReg X Z M) (a : Addr X Z i) (h : ¬ hidAt Hh Hk Hk' i a s.2.1) :
    read2 i s a = read1 L i s a := by
  obtain ⟨hLh, hLk, hLk'⟩ := hL
  cases i with
  | h => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.1) (a := a) hLh h]; rfl
  | k => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.2.1) (a := a) hLk h]; rfl
  | k' => simp only [read2, read1, hwView, hwView_or_eq (w := s.2.1.2.2) (a := a) hLk' h]; rfl

/-- **The layer difference.** The layer operators of runtime 2 and runtime 1 agree off the layer
set, so the weight of their difference is at most `4` times the layer mass. -/
theorem tsum_layer_sub_le {Hh : Set Z} {Hk Hk' : Set X} (L : Hw X Z) (hL : Covers L Hh Hk Hk')
    {P : ℕ} (b : Fin P → SpongePort)
    {σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    ∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj
      (hwPort (layerRead (read2 (X := X) (Z := Z) (M := M)) b) -
        hwPort (layerRead (read1 (M := M) L) b)) σ).trace.re ≤ 4 * layerMass Hh Hk Hk' b σ := by
  have hu : ∀ read : HwReg X Z M → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j),
      ∑ _ : Unit, (hwPort read)ᴴ * hwPort read = 1 := fun read ↦ by
    have h := Matrix.mem_unitaryGroup_iff'.mp (hwPort_mem_unitaryGroup read)
    rw [star_eq_conjTranspose] at h
    simpa using h
  refine tsum_ofReal_trace_conj_sub_le _ _ (hu _) (hu _) (layerSet Hh Hk Hk' b)
    (fun _ ↦ hwPort_sub_eq _ _ _ (fun q q' h1 h2 ↦
      mem_layerSet_congr Hh Hk Hk' b q q' (congrArg Prod.fst h1) h2)
      fun q hq ↦ funext fun j ↦ ?_) hσ
  exact read2_eq_read1 hL (b j) q.2 (q.1.1 j) fun h ↦ hq ⟨j, h⟩

/-- **A lane mass does not see the ports.** Conjugation by any port on the layer register, in
particular by the other lanes, keeps the mass of lane `j`. -/
theorem laneMass_conj_hwPort (Hh : Set Z) (Hk Hk' : Set X) {P : ℕ} (b : Fin P → SpongePort)
    (j : Fin P)
    (read : HwReg X Z M → ((j : Fin P) → Addr X Z (b j)) → (j : Fin P) → Resp X Z (b j))
    {σ : Matrix (Lane X Z b × HwReg X Z M) (Lane X Z b × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    laneMass Hh Hk Hk' b j (MatrixMap.conj (hwPort read) σ) = laneMass Hh Hk Hk' b j σ :=
  diagMass_conj_hwPort read _ (mem_laneSet_congr Hh Hk Hk' b j) hσ

end layer

/-! ## The grouped weights -/

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

section weights

theorem mixQMass_eq (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    mixQMass S M' P Hh Hk Hk' = fun i σ ↦
      if mixCls X Z S M' P i then 0 else mixWeight S M' P Hh Hk Hk' i σ := by
  funext i σ
  rcases i with i | b
  · exact congrFun (congrFun (spongeMass_eq (S := S) (M' := M') Hh Hk Hk') i) σ
  · rfl

theorem mixQMass_le_mixLaneMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (mixSpec X Z S M' P).Port) (σ) :
    mixQMass S M' P Hh Hk Hk' i σ ≤ mixLaneMass S M' P Hh Hk Hk' i σ := by
  rcases i with i | b
  · exact le_rfl
  · exact layerMass_le_sum Hh Hk Hk' b σ

theorem mixWeight_inl (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) (i : (recHwSpec X Z S M').Port)
    (σ : Matrix ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M')))
      ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ) :
    mixWeight S M' P Hh Hk Hk' (.inl i) σ =
      extWeight (t := recSpec S M') (hiddenMass Hh Hk Hk') i σ :=
  rfl

variable [Nonempty X] [Nonempty Z]

/-- **The Kraus weights of the grouped hybrid**: at most `4` times `mixWeight`. -/
theorem krausWeight_mix_le {Hh : Set Z} {Hk Hk' : Set X} (P : ℕ) (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (mixSpec X Z S M' P).Port)
    {σ : Matrix ((mixSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M')))
      ((mixSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ}
    (hσ : σ.PosSemidef) :
    krausWeight (fun i r ↦ mixKraus2 X Z S M' P m₀ i r - mixKraus1 X Z S M' P L m₀ i r) i σ ≤
      4 * mixWeight S M' P Hh Hk Hk' i σ := by
  rcases i with i | b
  · refine (krausWeight_sumKraus_sub_inl (s := recHwSpec X Z S M') (t := layerSpec X Z P)
      (D := QReg.of (HwReg X Z (Finset S × M'))) _ _ _ _ i σ).trans_le ?_
    have h := krausWeight_le_hidden_extend (t := recSpec S M') L m₀ hL
      (fun T m ↦ recKraus (X := X) (Z := Z) T m) i hσ
    exact h.trans_eq (congrArg (4 * ·) (mixWeight_inl P Hh Hk Hk' i σ).symm)
  · refine (krausWeight_sum_inr (s := recHwSpec X Z S M') (t := layerSpec X Z P) _ b σ).trans_le ?_
    exact tsum_layer_sub_le L hL b hσ

end weights

variable [Nonempty X] [Nonempty Z]

variable {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ] {Hh : Set Z} {Hk Hk' : Set X}

/-- **The grouped graded hybrid.** `√P₁ ≤ √P₂ + ∑ₙ √(4 μₙ) + √ν`, where `μₙ` is the weight of the
`n`-th quantum call (a sublayer, or a scalar sponge call) of the run against `mixR`, and `ν` the
read mass summed over all calls. Program and record ports cost nothing. -/
theorem sqrt_win_mix1R_le_graded (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (mixSpec X Z S M' P) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) :
    (mix1R X Z P L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (mixR X Z P m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        ∑' n, (4 * kindWeight (mixR X Z P m₀) I (mixCls X Z S M' P)
          (mixWeight S M' P Hh Hk Hk') x
            (ρ.matrix ⊗ₖ (mixR X Z P m₀).init.matrix) n) ^ (2⁻¹ : ℝ) +
        (mixR X Z P m₀).totalWeight I (mixReadMass P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (mixR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_outcomeLawWith_le_graded I (initHw X Z m₀)
    (mixR_branch P m₀) (mix1R_branch P L m₀)
    (cls := mixCls X Z S M' P) (κ := hwLab) (F := mixLabMap S M' P)
    (S := mixHidSet S M' P Hh Hk Hk') (hwLab_mixKraus2 P m₀) (hwLab_mixKraus1 P L m₀)
    (mixKraus_eq_of_not_mem_mixHidSet P L m₀ hL) (hwEmpty X Z) (querySupportedOn_initHw m₀)
    x ρ f hE
  rw [clsMass_mixHidSet] at h
  refine h.trans (add_le_add (add_le_add le_rfl
    (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
  refine le_of_le_of_eq ?_ (kindWeight_const_mul (mixR X Z P m₀) I (mixCls X Z S M' P)
    (w := mixWeight S M' P Hh Hk Hk') 4 x _ n)
  exact kindWeight_mono _ I _ (fun i σ hσ ↦ krausWeight_mix_le P L m₀ hL i hσ) x
    (ρ.prod (mixR X Z P m₀).init).posSemidef n

/-- **Sublayers summed.** With at most `n` quantum calls on every path, Cauchy-Schwarz over the
quantum calls only: `√P₁ ≤ √P₂ + √(4 n μ) + √ν`, with `μ` the total layer mass. -/
theorem sqrt_win_mix1R_le_total (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (mixSpec X Z S M' P) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (n : ℕ)
    (hn : IFreeM.IsChargeBound x (portCharge (mixClock X Z S M' P)) n) :
    (mix1R X Z P L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (mixR X Z P m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        (4 * (n * (mixR X Z P m₀).totalWeight I (mixQMass S M' P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (mixR X Z P m₀).init.matrix))) ^ (2⁻¹ : ℝ) +
        (mixR X Z P m₀).totalWeight I (mixReadMass P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (mixR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  refine (sqrt_win_mix1R_le_graded I P L m₀ hL x ρ f hE).trans
    (add_le_add (add_le_add le_rfl ((tsum_rpow_kindWeight_le (mixR X Z P m₀) I _ x hn
      _ 4).trans_eq ?_)) le_rfl)
  rw [mixQMass_eq, mul_left_comm]
  rfl

/-- The total layer mass is at most the total lane mass. -/
theorem totalWeight_mixQMass_le (P : ℕ) (m₀ : Finset S × M')
    (x : QuantumComp Λ (mixSpec X Z S M' P) Xf A) {ρ : Matrix (A × QReg.of (HwReg X Z
      (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ} (hρ : ρ.PosSemidef) :
    (mixR X Z P m₀).totalWeight I (mixQMass S M' P Hh Hk Hk') x ρ ≤
      (mixR X Z P m₀).totalWeight I (mixLaneMass S M' P Hh Hk Hk') x ρ :=
  totalWeight_mono_weight I _ (fun i σ _ ↦ mixQMass_le_mixLaneMass P Hh Hk Hk' i σ) x hρ

/-- **Sublayers summed, averaged.** If the averaged total lane mass is at most `μ` and the
averaged read mass at most `ν`, then `E P₁ ≤ (√(E P₂) + √(4 n μ) + √ν)²`. -/
theorem uavg_win_mix1R_le_total {Θ : Type*} [Fintype Θ] (P : ℕ) (L : Θ → Hw X Z)
    (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X) (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (mixSpec X Z S M' P) Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (n : ℕ)
    (hn : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge (mixClock X Z S M' P)) n)
    (μ ν : ℝ≥0∞)
    (hμ : uavg (fun θ ↦ (mixR X Z P m₀).totalWeight I
      (mixLaneMass S M' P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤ μ)
    (hν : uavg (fun θ ↦ (mixR X Z P m₀).totalWeight I
      (mixReadMass P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (mixR X Z P m₀).init.matrix)) ≤ ν) :
    uavg (fun θ ↦ (mix1R X Z P (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (mixR X Z P m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (n * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 := by
  set T : Θ → ℝ≥0∞ := fun θ ↦ (mixR X Z P m₀).totalWeight I
    (mixLaneMass S M' P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
      ((ρ θ).matrix ⊗ₖ (mixR X Z P m₀).init.matrix) with hT
  have hz : ∀ (c : ℝ≥0∞), ∑' k : ℕ, (4 * if k = 0 then c else 0) ^ (2⁻¹ : ℝ) =
      (4 * c) ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun k hk ↦ by
      simp [hk, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]]
    simp
  have hθ : ∀ θ, (mix1R X Z P (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) ≤
      (mixR X Z P m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) +
        ∑' k : ℕ, (4 * if k = 0 then (n : ℝ≥0∞) * T θ else 0) ^ (2⁻¹ : ℝ) +
        (mixR X Z P m₀).totalWeight I (mixReadMass P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
          ((ρ θ).matrix ⊗ₖ (mixR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
    intro θ
    rw [hz]
    refine (sqrt_win_mix1R_le_total I P (L θ) m₀ (hL θ) (x θ) (ρ θ) (f θ) hE n (hn θ)).trans
      (add_le_add (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
    gcongr
    exact totalWeight_mixQMass_le I P m₀ (x θ) ((ρ θ).prod (mixR X Z P m₀).init).posSemidef
  refine (uavg_le_of_hybrid_graded _ _ _ _ hθ).trans ?_
  have hu : ∀ k : ℕ, uavg (fun θ ↦ if k = 0 then (n : ℝ≥0∞) * T θ else 0) =
      if k = 0 then (n : ℝ≥0∞) * uavg T else 0 := fun k ↦ by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, uavg_const_mul]
    · simp [hk, uavg]
  simp only [hu, hz]
  exact pow_le_pow_left₀ zero_le (add_le_add (add_le_add le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ zero_le)
      zero_le) (by norm_num)))
    (ENNReal.rpow_le_rpow hν (by norm_num))) 2

end leanSphincs.QuantumGame.Parallel.Qrpm.Round

end
