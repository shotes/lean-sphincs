module

public import Proof.Qrpm.Assembly.RoomGrade
public import Proof.Quantum.StaticWave.Diagonal

@[expose] public section

/-!
# The QRPM event on the actual runtime: exposure of one sponge call

The QRPM event `qrpmBad π Nh structTgt covTail d` at `Nh = 2^79` hardwired cells per function,
indexed by the disclosure `d`, for arbitrary structural targets and coverage tails.

* `covOut_mono`, `qrpmBad_mono`: **inflation** — more disclosed views, a larger event.
* `covTgt_mono`, `qrpmBad_shrink`: fewer targets (more exemptions) and a smaller hardwired cap, a
  smaller event.
* `predicted_access_room`: `Cut.predicted_access` on the actual `runtimeR` at Keccak sizes, with
  charge `6 · qrpmRate (2^79 + (2^79 - 1)) d` per call, from database grade `N` with
  `N + 1 ≤ 2^79 - 1`; `predicted_access_grade` from the actual grade `Pruning.grade`.
* `forecast_room_le`: the predicted charge at empty disclosure over `n ≤ p.limit` signatures is
  at most `6 ((2^-160 + 2^-168) + priceBound p)`, via `Room.qrpmRate_le_wide`;
  `fresh_room_le`: `6 q √(forecast) ≤ (Curves.Qrpm.budget p q).fresh`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open _root_.Quantum _root_.Quantum.Sponge StaticWave StaticWave.Cut Event
open _root_.Quantum.Qrom (Bits)

/-! ## Inflation and shrinking -/

section mono

variable [Params] {M' : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}

theorem covOut_mono {d d' : Multiset Security.ForsPrice.View} (h : d ≤ d') {x : KeccakRate}
    (hx : covOut d x = true) : covOut d' x = true := by
  rw [covOut_eq_true_iff] at hx ⊢
  exact ⟨hx.1, fun κ ↦ Security.ForsPrice.treeCovered_mono h (hx.2 κ)⟩

/-- **Inflation**: more disclosed views, a larger event. -/
theorem qrpmBad_mono {N : ℕ}
    {structTgt : Hw KeccakRate KeccakCapacity → M' → List KeccakRate → Option (Bits 160)}
    {covTail : Hw KeccakRate KeccakCapacity → M' → List KeccakRate → Bool}
    {d d' : Multiset Security.ForsPrice.View} (h : d ≤ d') :
    qrpmBad π N structTgt covTail d ⊆ qrpmBad π N structTgt covTail d' := by
  rintro x (hx | ⟨hN, hx | ⟨t, y, ht, z, xi, w, hht, hw, hy⟩⟩)
  · exact .inl hx
  · exact .inr ⟨hN, .inl hx⟩
  · have hc : covTail x.2.1 x.2.2 t = true ∧ y = true := by
      unfold covTgt at ht
      by_cases h' : covTail x.2.1 x.2.2 t = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h')] at ht
        exact ⟨h', (Option.some_inj.mp ht).symm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h')] at ht
        exact absurd ht (by simp)
    obtain ⟨hc, rfl⟩ := hc
    exact .inr ⟨hN, .inr ⟨t, true, ht, z, xi, w, hht, hw, (covOut_mono h hy.symm).symm⟩⟩

theorem covTgt_mono {c c' : Hw KeccakRate KeccakCapacity → M' → List KeccakRate → Bool}
    (hc : ∀ W m t, c' W m t = true → c W m t = true) (W : Hw KeccakRate KeccakCapacity) (m : M')
    (t : List KeccakRate) (y : Bool) (h : covTgt c' W m t = some y) : covTgt c W m t = some y := by
  unfold covTgt at h ⊢
  by_cases h' : c' W m t = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc W m t h'))]
    rwa [ite_eq_left_of_eq_true _ _ (eq_true h')] at h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h')] at h
    exact absurd h (by simp)

/-- **Shrinking**: fewer structural targets, fewer coverage tails and a smaller hardwired cap give
a smaller event. -/
theorem qrpmBad_shrink {N N' : ℕ} (hN : N ≤ N')
    {s s' : Hw KeccakRate KeccakCapacity → M' → List KeccakRate → Option (Bits 160)}
    (hs : ∀ W m t y, s' W m t = some y → s W m t = some y)
    {c c' : Hw KeccakRate KeccakCapacity → M' → List KeccakRate → Bool}
    (hc : ∀ W m t, c' W m t = true → c W m t = true) (d : Multiset Security.ForsPrice.View) :
    qrpmBad π N s' c' d ⊆ qrpmBad π N' s c d := by
  rintro x (⟨hx, hb⟩ | ⟨hx, hb⟩)
  · exact .inl ⟨hx.trans hN, targetBad_mono (hs x.2.1 x.2.2) hb⟩
  · exact .inr ⟨hx.trans hN, targetBad_mono (covTgt_mono hc x.2.1 x.2.2) hb⟩

end mono

/-! ## One sponge call of the actual runtime -/

section access

open scoped Classical

variable [Params] {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  (structTgt : Hw KeccakRate KeccakCapacity → Finset S × M → List KeccakRate → Option (Bits 160))
  (covTail : Hw KeccakRate KeccakCapacity → Finset S × M → List KeccakRate → Bool)

/-- **`predicted_access` on the actual runtime** at `Nh = 2^79`, charge
`6 · qrpmRate (2^79 + (2^79 - 1)) d`. -/
theorem predicted_access_room (hπ : PermGood π 18) (m₀ : Finset S × M) (i : SpongePort)
    {A : QReg} (E : QReg) (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Reg KeccakRate KeccakCapacity S M)) (d : Multiset Security.ForsPrice.View)
    (n : ℕ) {N : ℕ} (hN : N + 1 ≤ 2^79 - 1)
    (hg : QuerySupportedOn (fun a : A × Reg KeccakRate KeccakCapacity S M ↦ dbGrade a.2.1)
      (Set.Iic N) ρ.matrix) :
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ qrpmBad π (2^79) structTgt covTail d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ qrpmBad π (2^79) structTgt covTail d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  predicted_access m₀ i E e ρ _ d n (fun d' ↦ qrpmRate (2^79 + (2^79 - 1)) d')
    (fun _ W m ↦ upClosed_slice_qrpmBad W m) (fun d' ↦ qrpmRate_ne_top _ d')
    (fun _ W m ↦ (freshBound_slice_qrpmBad hπ (2^79 - 1) W m).mono hN) hg

open Spec Paths GraphRuntime.Staged.Pruning in
/-- The same from the actual grade `Pruning.grade` at most `N`. -/
theorem predicted_access_grade (p : Profile) (mat : @Mat p.params)
    (y : @Paths.Round p.params → KeccakRate) (f : JointKey) (hπ : PermGood π 18)
    (m₀ : Finset S × M) (i : SpongePort) {A : QReg} (E : QReg)
    (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Reg KeccakRate KeccakCapacity S M)) (d : Multiset Security.ForsPrice.View)
    (n : ℕ) {N : ℕ} (hN : N + 1 ≤ 2^79 - 1)
    (hg : letI := p.params;
      QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic N) ρ.matrix) :
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ qrpmBad π (2^79) structTgt covTail d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ qrpmBad π (2^79) structTgt covTail d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  predicted_access_room structTgt covTail hπ m₀ i E e ρ d n hN
    (supported_live_grade p mat π y f hg)

end access

/-! ## The predicted rate -/

section rate

open Spec

/-- The fixed-target density of the room: `2^-160 + 2 · 2^-265 ≤ 2^-160 + 2^-168`. -/
theorem roomK_le :
    (2 ^ 160 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 265 : ℝ≥0∞)⁻¹ ≤ (2 ^ 160)⁻¹ + (2 ^ 168)⁻¹ := by
  gcongr
  calc 2 * ((2 : ℝ≥0∞) ^ 265)⁻¹ ≤ 2 * (2 ^ 169)⁻¹ := by
        gcongr 2 * ?_
        exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ _ := by ennreal_num

/-- **The predicted charge**: at empty disclosure over `n ≤ p.limit` signatures and at most
`2^80` entries, the forecast of `6 · qrpmRate T` is at most `6 (2^-160 + 2^-168 + priceBound p)`. -/
theorem forecast_room_le (p : Profile) {T n : ℕ} (hT : T ≤ 2^80) (hn : n ≤ p.limit) :
    letI := p.params;
    forecast (fun d ↦ 6 * qrpmRate T d) 0 n ≤
      6 * (((2 ^ 160 : ℝ≥0∞)⁻¹ + (2 ^ 168)⁻¹) + Curves.priceBound p) := by
  let _ := p.params
  refine le_trans (b := forecast (fun d ↦ 6 * (((2 ^ 160 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 265)⁻¹) +
    Security.ForsPrice.price d)) 0 n) (avg_mono fun _ ↦ ?_) ?_
  · refine mul_le_mul_right ((qrpmRate_le_wide hT _).trans_eq ?_) _
    rw [add_right_comm]
  · rw [forecast_rate]
    exact mul_le_mul_right (add_le_add roomK_le (Curves.stream_le p hn)) _

/-- The root of the predicted charge: at most `4 / 2^80`. -/
theorem forecast_room_root (p : Profile) {T n : ℕ} (hT : T ≤ 2^80) (hn : n ≤ p.limit) :
    letI := p.params;
    forecast (fun d ↦ 6 * qrpmRate T d) 0 n ^ (2⁻¹ : ℝ) ≤ 4 / 2^80 := by
  refine Curves.root_le_of_le_sq ((forecast_room_le p hT hn).trans ?_)
  cases p <;> (simp only [Curves.priceBound]; ennreal_num)

/-- **The fresh amplitude**: `6 q √(forecast of 6 · qrpmRate T) ≤ (budget p q).fresh`. -/
theorem fresh_room_le (p : Profile) (q : ℕ) {T n : ℕ} (hT : T ≤ 2^80) (hn : n ≤ p.limit) :
    letI := p.params;
    6 * (q : ℝ≥0∞) * forecast (fun d ↦ 6 * qrpmRate T d) 0 n ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).fresh := by
  let _ := p.params
  refine le_trans (mul_le_mul_right ?_ _)
    (Curves.Qrpm.fresh_le' p q (le_refl ((2 ^ 160 : ℝ≥0∞)⁻¹ + (2 ^ 168)⁻¹)) le_rfl)
  refine (ENNReal.rpow_le_rpow (forecast_room_le p hT hn) (by norm_num)).trans ?_
  rw [mul_add]
  refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans ?_
  exact add_le_add le_rfl (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)).le

end rate

end leanSphincs.QuantumGame.Qrpm.Room
