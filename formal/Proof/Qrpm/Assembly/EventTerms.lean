module

public import Proof.Qrpm.Assembly.EventFresh
public import Proof.Quantum.Read.Sqrt
public import Proof.Quantum.Stopped.Costs
public import Proof.Quantum.Sponge.Assembly.Collision

@[expose] public section

/-!
# The fresh and verifier terms of the QRPM event, linear in the price

The event bound is `event = (fresh + verifier + √(classical + linear))² + errors`. With fewer than
`2^68` database entries including the hardwired cells, every fresh density is at most
`freshK + price d` (`qrpmRate_le_freshK`). Here `freshK = 2^-160 + 2 · 2^-302` accounts for the
fixed 160-bit target and both capacity ports under `PermGood π 18`.

* **Adversary calls** (`sum_sqrt_six_qrpmRate_le`): the `q` sponge calls of the hardwired event bound
  (`ε n = qrpmRate (Nh + (n + K + 1)) d` from `freshBound_slice_qrpmBad`) cost at most
  `q (√(6 freshK) + √6 √(price d))`: Gate 0's `n √6 (√(u + 2ε) + √p)` with **no** half-view `2^16`.
* **Verifier reads** (`sqrt_qrpmRate_le`, `keepCost_qrpmRate_le`): `v` reads cost
  `v (√freshK + √(price d))` in amplitude and `v (keepCost freshK + price d)` linearly.
* **Linear in the price** (`freshAmp_le`): `q √(6 ε) + v √ε ≤ A + B √(price d)` with
  `A = q √(6 freshK) + v √freshK`, `B = q √6 + v`.
* **Averaged over the stream** (`uavg_sq_add_sqrt_add_sqrt_le`, `uavg_event_le`): Jensen and
  Minkowski in `L²`: `E (A + B √(price) + √c)² ≤ (A + B √(E price) + √(E c))²`, so the expected price
  enters once, under its square root, as Gate 0 requires (not a mean substituted pointwise).
* **The graded event bound on `qrpmBad`** (`eventWeight_qrpmBad_le`): the hardwired runtime from no
  hardwired cell, `q` sponge calls and `K` classical calls with `Nh + q + K ≤ 2^68`:
  `w ≤ (q (√(6 freshK) + √6 √(price d)) + √(∑ d))²`.
* **The `PermGood` tail** (`avg_le_of_permGood_keccak`): a quantity at most `1`, and at most `B` at
  `PermGood π 18`, averages over a uniform inner permutation to at most `2^-777 + B`.
-/

open scoped ENNReal Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Qrpm.Event

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid

/-! ## Averages -/

section avg

variable {Θ : Type*} [Fintype Θ]

/-- **Jensen for `(a + √g + √f)²`**: the average is at most `(a + √(E g) + √(E f))²`. -/
theorem uavg_sq_add_sqrt_add_sqrt_le (a : ℝ≥0∞) (g f : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ (a + g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (a + uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hc : uavg (fun _ : Θ ↦ a ^ 2) ^ (2⁻¹ : ℝ) ≤ a :=
    (ENNReal.rpow_le_rpow (Stopped.Costs.uavg_const_le _) (by norm_num)).trans_eq
      (sq_rpow_inv_two a)
  have hs : uavg (fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) ≤
      uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ) :=
    (ENNReal.rpow_le_rpow (Stopped.Costs.uavg_sq_add_le g f) (by norm_num)).trans_eq
      (sq_rpow_inv_two _)
  calc uavg (fun θ ↦ (a + g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2)
      = uavg (fun θ ↦ ((a ^ 2) ^ (2⁻¹ : ℝ) +
          ((g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2) :=
        congrArg uavg (funext fun θ ↦ by rw [sq_rpow_inv_two, sq_rpow_inv_two, add_assoc])
    _ ≤ (uavg (fun _ : Θ ↦ a ^ 2) ^ (2⁻¹ : ℝ) +
          uavg (fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ)) ^ 2 :=
        Stopped.Costs.uavg_sq_add_le (fun _ ↦ a ^ 2) fun θ ↦ (g θ ^ (2⁻¹ : ℝ) + f θ ^ (2⁻¹ : ℝ)) ^ 2
    _ ≤ (a + (uavg g ^ (2⁻¹ : ℝ) + uavg f ^ (2⁻¹ : ℝ))) ^ 2 :=
        pow_le_pow_left₀ zero_le (add_le_add hc hs) 2
    _ = _ := by rw [add_assoc]

/-- **The event stage averaged over the stream**: with a price `p θ` and a classical mass `c θ`,
`E (A + B √(p θ) + √(c θ))² ≤ (A + B √(E p) + √(E c))²`. -/
theorem uavg_event_le (A B : ℝ≥0∞) (p c : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ (A + B * p θ ^ (2⁻¹ : ℝ) + c θ ^ (2⁻¹ : ℝ)) ^ 2) ≤
      (A + B * uavg p ^ (2⁻¹ : ℝ) + uavg c ^ (2⁻¹ : ℝ)) ^ 2 := by
  have hB : ∀ y : ℝ≥0∞, B * y ^ (2⁻¹ : ℝ) = (B ^ 2 * y) ^ (2⁻¹ : ℝ) := fun y ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_inv_two]
  have h := uavg_sq_add_sqrt_add_sqrt_le A (fun θ ↦ B ^ 2 * p θ) c
  rw [uavg_const_mul, ← hB] at h
  simpa only [hB] using h

end avg

/-! ## The fresh densities below `2^68` entries -/

variable [Params]

/-- The price-free part of the fresh density at Keccak sizes: `2^-160 + 2 · 2^-302`. -/
noncomputable def freshK : ℝ≥0∞ :=
  (2 ^ 160 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 302 : ℝ≥0∞)⁻¹

theorem freshK_ne_top : freshK ≠ ⊤ := by
  unfold freshK
  exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (by simp)⟩

/-- **Every fresh density below `2^68` entries** is at most `freshK + price d`. -/
theorem qrpmRate_le_freshK {T : ℕ} (hT : T ≤ 2 ^ 68) (d : Multiset Security.ForsPrice.View) :
    qrpmRate T d ≤ freshK + Security.ForsPrice.price d :=
  (qrpmRate_le hT d).trans_eq (by unfold freshK; rw [add_right_comm])

/-- The amplitude of one verifier read: `√ε ≤ √freshK + √(price d)`. -/
theorem sqrt_qrpmRate_le {T : ℕ} (hT : T ≤ 2 ^ 68) (d : Multiset Security.ForsPrice.View) :
    qrpmRate T d ^ (2⁻¹ : ℝ) ≤ freshK ^ (2⁻¹ : ℝ) + Security.ForsPrice.price d ^ (2⁻¹ : ℝ) :=
  (ENNReal.rpow_le_rpow (qrpmRate_le_freshK hT d) (by norm_num)).trans
    (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))

/-- The amplitude of one adversary sponge call: `√(6 ε) ≤ √(6 freshK) + √6 √(price d)`. -/
theorem sqrt_six_qrpmRate_le {T : ℕ} (hT : T ≤ 2 ^ 68) (d : Multiset Security.ForsPrice.View) :
    (6 * qrpmRate T d) ^ (2⁻¹ : ℝ) ≤
      (6 * freshK) ^ (2⁻¹ : ℝ) + 6 ^ (2⁻¹ : ℝ) * Security.ForsPrice.price d ^ (2⁻¹ : ℝ) := by
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  calc (6 * qrpmRate T d) ^ (2⁻¹ : ℝ)
      ≤ (6 * freshK + 6 * Security.ForsPrice.price d) ^ (2⁻¹ : ℝ) := by
        rw [← mul_add]
        exact ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (qrpmRate_le_freshK hT d) zero_le)
          (by norm_num)
    _ ≤ _ := ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

/-- **The adversary's calls**: with at most `Nh` hardwired cells, `K` classical calls and `q` sponge
calls, `Nh + q + K ≤ 2^68`, the fresh densities `qrpmRate (Nh + (n + K + 1)) d` of the hardwired
event bound sum to at most `q (√(6 freshK) + √6 √(price d))`. -/
theorem sum_sqrt_six_qrpmRate_le {Nh q K : ℕ} (h : Nh + (q + K) ≤ 2 ^ 68)
    (d : Multiset Security.ForsPrice.View) :
    ∑ n ∈ Finset.range q, (6 * qrpmRate (Nh + (n + K + 1)) d) ^ (2⁻¹ : ℝ) ≤
      q * ((6 * freshK) ^ (2⁻¹ : ℝ) +
        6 ^ (2⁻¹ : ℝ) * Security.ForsPrice.price d ^ (2⁻¹ : ℝ)) := by
  refine (Finset.sum_le_sum fun n hn ↦ sqrt_six_qrpmRate_le
    (by have := Finset.mem_range.mp hn; omega) d).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The verifier's linear keep cost** at a fresh density below `2^68` entries:
`keepCost ε ≤ keepCost freshK + price d`. -/
theorem keepCost_qrpmRate_le {T : ℕ} (hT : T ≤ 2 ^ 68) (d : Multiset Security.ForsPrice.View) :
    keepCost KeccakRate KeccakCapacity (qrpmRate T d) ≤
      keepCost KeccakRate KeccakCapacity freshK + Security.ForsPrice.price d := by
  unfold keepCost
  calc qrpmRate T d + 2 / (Fintype.card KeccakRate : ℝ≥0∞) + 2 / (Fintype.card KeccakCapacity : ℝ≥0∞)
      ≤ freshK + Security.ForsPrice.price d + 2 / (Fintype.card KeccakRate : ℝ≥0∞) +
          2 / (Fintype.card KeccakCapacity : ℝ≥0∞) := by
        gcongr
        exact qrpmRate_le_freshK hT d
    _ = _ := by ring

/-- **Fresh and verifier amplitudes, linear in the price**: `q` adversary calls at `√(6 ε)` and
`v` verifier reads at `√ε` cost at most `A + B √(price d)`, `A = q √(6 freshK) + v √freshK`,
`B = q √6 + v`. -/
theorem freshAmp_le {Nh q K : ℕ} (h : Nh + (q + K) ≤ 2 ^ 68) {T : ℕ} (hT : T ≤ 2 ^ 68) (v : ℕ)
    (d : Multiset Security.ForsPrice.View) :
    ∑ n ∈ Finset.range q, (6 * qrpmRate (Nh + (n + K + 1)) d) ^ (2⁻¹ : ℝ) +
        v * qrpmRate T d ^ (2⁻¹ : ℝ) ≤
      ((q : ℝ≥0∞) * (6 * freshK) ^ (2⁻¹ : ℝ) + v * freshK ^ (2⁻¹ : ℝ)) +
        ((q : ℝ≥0∞) * 6 ^ (2⁻¹ : ℝ) + v) * Security.ForsPrice.price d ^ (2⁻¹ : ℝ) := by
  refine (add_le_add (sum_sqrt_six_qrpmRate_le h d)
    (mul_le_mul_of_nonneg_left (sqrt_qrpmRate_le hT d) zero_le)).trans_eq ?_
  ring

/-! ## The graded event bound on the QRPM event -/

section bound

universe u v w

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {Nh : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (_root_.Quantum.Qrom.Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **The graded event bound on the QRPM event.** From no hardwired cell, a program of at most `q`
sponge calls and `K` read and program calls, with at most `Nh` hardwired cells in the event and
`Nh + q + K ≤ 2^68`, ends in `qrpmBad` with weight at most
`(q (√(6 freshK) + √6 √(price d)) + √(∑ d))²`, `∑ d` the read and program costs along the run. -/
theorem eventWeight_qrpmBad_le [DecidablePred (· ∈ qrpmBad π Nh structTgt covTail d)]
    (hπ : PermGood π 18) (m₀ : M) {q K : ℕ} (hsize : Nh + (q + K) ≤ 2 ^ 68)
    (dR : HwRead KeccakRate KeccakCapacity M → Matrix (Unit × HwReg KeccakRate KeccakCapacity M)
      (Unit × HwReg KeccakRate KeccakCapacity M) ℂ → ℝ≥0∞)
    (dP : HwProg KeccakRate KeccakCapacity → Matrix (Unit × HwReg KeccakRate KeccakCapacity M)
      (Unit × HwReg KeccakRate KeccakCapacity M) ℂ → ℝ≥0∞)
    (hdR : ∀ c σ, σ.PosSemidef → ∑' r, QuantumRuntime.potential
      (hwProjector (qrpmBad π Nh structTgt covTail d)) (MatrixMap.conj (hwReadKraus c r) σ) ≤
        QuantumRuntime.potential (hwProjector (qrpmBad π Nh structTgt covTail d)) σ + dR c σ)
    (hdP : ∀ c σ, σ.PosSemidef → ∑' r, QuantumRuntime.potential
      (hwProjector (qrpmBad π Nh structTgt covTail d)) (MatrixMap.conj (hwProgKraus c r) σ) ≤
        QuantumRuntime.potential (hwProjector (qrpmBad π Nh structTgt covTail d)) σ + dP c σ)
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L (hwSpec KeccakRate KeccakCapacity M) W A)
    (hxq : IPFunctor.IFreeM.IsChargeBound x (portCharge fun i ↦ if hwCls i then 0 else 1) q)
    (hxK : IPFunctor.IFreeM.IsChargeBound x (portCharge fun i ↦ if hwCls i then 1 else 0) K)
    (ρ : SubState A) :
    (spongeHardwiredRuntime KeccakRate KeccakCapacity (hwEmpty KeccakRate KeccakCapacity) m₀).eventWeight
        I (hwProjector (qrpmBad π Nh structTgt covTail d)) x
        (ρ.matrix ⊗ₖ (spongeHardwiredRuntime KeccakRate KeccakCapacity
          (hwEmpty KeccakRate KeccakCapacity) m₀).init.matrix) ≤
      ((q : ℝ≥0∞) * ((6 * freshK) ^ (2⁻¹ : ℝ) +
          6 ^ (2⁻¹ : ℝ) * Security.ForsPrice.price d ^ (2⁻¹ : ℝ)) +
        (spongeHardwiredRuntime KeccakRate KeccakCapacity (hwEmpty KeccakRate KeccakCapacity)
            m₀).totalWeight I (hwCost dR dP) x
          (ρ.matrix ⊗ₖ (spongeHardwiredRuntime KeccakRate KeccakCapacity
            (hwEmpty KeccakRate KeccakCapacity) m₀).init.matrix) ^ (2⁻¹ : ℝ)) ^ 2 :=
  (eventWeight_spongeHardwiredRuntime_le (qrpmBad π Nh structTgt covTail d)
    (fun W m ↦ upClosed_slice_qrpmBad W m) (hwEmpty KeccakRate KeccakCapacity) m₀
    (not_mem_qrpmBad_empty m₀) (fun n ↦ qrpmRate (Nh + (n + K + 1)) d)
    (fun _ _ ↦ qrpmRate_ne_top _ d) (fun n _ W m ↦ freshBound_slice_qrpmBad hπ (n + K + 1) W m)
    dR dP hdR hdP I x hxq hxK ρ).trans
    (pow_le_pow_left₀ zero_le (add_le_add (sum_sqrt_six_qrpmRate_le hsize d) le_rfl) 2)

end bound

/-! ## The `PermGood` tail -/

/-- **Averaging over the inner permutation at Keccak sizes**: a quantity at most `1`, and at most
`B` at `PermGood π 18`, averages to at most `2^-777 + B`. -/
theorem avg_le_of_permGood_keccak {B : ℝ≥0∞}
    (p : Equiv.Perm (KeccakRate × KeccakCapacity) → ℝ≥0∞) (hp : ∀ π, p π ≤ 1)
    (hB : ∀ π, PermGood π 18 → p π ≤ B) :
    (Fintype.card (Equiv.Perm (KeccakRate × KeccakCapacity)) : ℝ≥0∞)⁻¹ * ∑ π, p π ≤
      ENNReal.ofReal (1 / 2 ^ 777) + B :=
  (average_le p hp hB).trans (add_le_add_left keccak256_permBadFrac_le B)

end leanSphincs.QuantumGame.Qrpm.Event

end
