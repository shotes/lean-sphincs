module

public import Proof.Quantum.Stopped.Basic
public import Proof.Quantum.Hybrid.View

@[expose] public section

/-!
# Prior records against a fresh window: the diagonal mass

Before a fresh private base `b : Base` is drawn, a fixed recorded point `d` lies in at most `L` of
the `2^160` windows `window addr b L` when `addr` is injective (`card_window_mem_le_of_injective`),
and in at most `m * L` of them when every point has at most `m` addresses (`card_window_mem_le`).

Lifted to a matrix `σ` on basis states `a : α`, each carrying its own address map `addr a` (chosen
adaptively, e.g. from the message the state names) and its finite record set `recs a`, the average
over `b` of the diagonal mass of the states whose records meet the window is at most
`t * m * L / 2^160` times the trace when every record set on the diagonal support of `σ` has at
most `t` points. The state is never assumed independent of the records it carries: the count is
made basis state by basis state.

At `t = 2^64` and `L = limit .standard = 2^20` the rate is exactly `2^-76`
(`avg_diagMass_window_standard`); at `L = limit .automated = 1` it is `2^-96`.
-/

open Finset
open _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Stopped

open Spec

variable {D : Type}

/-! ## Windows -/

namespace Diagonal

theorem mem_window {addr : Base → D} {b : Base} {L : ℕ} {d : D} :
    d ∈ window addr b L ↔ ∃ i < L, addr (b + BitVec.ofNat 160 i) = d := by
  simp [window]

variable [DecidableEq D]

/-- A point lies in at most `L` windows per address it has. -/
theorem card_window_mem_le (addr : Base → D) (d : D) (L : ℕ) :
    (univ.filter fun b ↦ d ∈ window addr b L).card ≤
      (univ.filter fun c ↦ addr c = d).card * L := by
  calc (univ.filter fun b ↦ d ∈ window addr b L).card
      ≤ ((univ.filter fun c ↦ addr c = d).biUnion
          fun c ↦ (range L).image fun i ↦ c - BitVec.ofNat 160 i).card := by
        refine card_le_card ?_
        intro b hb
        rw [mem_biUnion]
        obtain ⟨i, hi, he⟩ := mem_window.1 (mem_filter.1 hb).2
        refine ⟨b + BitVec.ofNat 160 i, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨mem_univ _, he⟩
        · rw [mem_image]
          exact ⟨i, mem_range.2 hi, BitVec.add_sub_cancel _ _⟩
    _ ≤ ∑ c ∈ univ.filter (fun c ↦ addr c = d),
          ((range L).image fun i ↦ c - BitVec.ofNat 160 i).card := card_biUnion_le
    _ ≤ ∑ _c ∈ univ.filter (fun c ↦ addr c = d), L :=
        sum_le_sum fun _ _ ↦ card_image_le.trans (card_range L).le
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem card_fiber_le_one {addr : Base → D} (h : Function.Injective addr) (d : D) :
    (univ.filter fun c ↦ addr c = d).card ≤ 1 :=
  card_le_one.2 fun _ hx _ hy ↦ h ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)

/-- **The counting fact.** Under an injective address map a fixed point lies in at most `L` of the
`2^160` windows. -/
theorem card_window_mem_le_of_injective {addr : Base → D} (h : Function.Injective addr) (d : D)
    (L : ℕ) : (univ.filter fun b ↦ d ∈ window addr b L).card ≤ L :=
  (card_window_mem_le addr d L).trans
    ((Nat.mul_le_mul_right L (card_fiber_le_one h d)).trans_eq (one_mul L))

/-- A record set of `R.card` points meets at most `R.card * m * L` windows when every point has at
most `m` addresses. -/
theorem card_window_hits_le (addr : Base → D) (R : Finset D) {m : ℕ}
    (hm : ∀ d, (univ.filter fun c ↦ addr c = d).card ≤ m) (L : ℕ) :
    (univ.filter fun b ↦ ∃ d ∈ R, d ∈ window addr b L).card ≤ R.card * m * L := by
  calc (univ.filter fun b ↦ ∃ d ∈ R, d ∈ window addr b L).card
      ≤ (R.biUnion fun d ↦ univ.filter fun b ↦ d ∈ window addr b L).card :=
        card_le_card fun b hb ↦ by
          obtain ⟨d, hd, hw⟩ := (mem_filter.1 hb).2
          exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨mem_univ _, hw⟩⟩
    _ ≤ ∑ d ∈ R, (univ.filter fun b ↦ d ∈ window addr b L).card := card_biUnion_le
    _ ≤ ∑ _d ∈ R, m * L :=
        sum_le_sum fun d _ ↦ (card_window_mem_le addr d L).trans (Nat.mul_le_mul_right _ (hm d))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_assoc]

end Diagonal

open Diagonal

/-! ## Diagonal masses -/

section mass

variable [DecidableEq D] {α : Type} [Fintype α]

/-- **Size form.** Summed over all bases, the diagonal mass of the states whose records meet the
window is at most `m * L` times the diagonal expectation of the record size. -/
theorem sum_diagMass_window_le (addr : α → Base → D) (recs : α → Finset D) {m : ℕ}
    (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m) (L : ℕ) (σ : Matrix α α ℂ) :
    ∑ b, diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ ≤
      ∑ a, ((recs a).card * m * L : ℝ≥0∞) * ENNReal.ofReal (σ a a).re := by
  simp only [diagMass]
  rw [Finset.sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  calc ∑ b, Set.indicator {a | ∃ d ∈ recs a, d ∈ window (addr a) b L}
        (fun a ↦ ENNReal.ofReal (σ a a).re) a
      = ((univ.filter fun b ↦ ∃ d ∈ recs a, d ∈ window (addr a) b L).card : ℝ≥0∞) *
          ENNReal.ofReal (σ a a).re := by
        rw [natCast_card_filter, sum_mul]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases h : ∃ d ∈ recs a, d ∈ window (addr a) b L
        · rw [Set.indicator_of_mem (show a ∈ {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} from h),
            ite_eq_left_of_eq_true _ _ (eq_true h), one_mul]
        · rw [Set.indicator_of_notMem
            (show a ∉ {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} from h),
            ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
    _ ≤ _ := by
        gcongr
        exact_mod_cast card_window_hits_le (addr a) (recs a) (hm a) L

/-- **Trace form.** If every record set on the diagonal support of `σ` has at most `t` points, the
masses summed over all bases are at most `t * m * L` times the trace. -/
theorem sum_diagMass_window_le_trace (addr : α → Base → D) (recs : α → Finset D) {m : ℕ}
    (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m) (L : ℕ) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) {t : ℕ} (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ t) :
    ∑ b, diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ ≤
      (t * m * L : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  refine (sum_diagMass_window_le addr recs hm L σ).trans ?_
  rw [ofReal_trace_re_eq_sum σ hσ, mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rcases lt_or_ge 0 (σ a a).re with h | h
  · gcongr
    exact_mod_cast ht a h
  · rw [ENNReal.ofReal_of_nonpos h, mul_zero, mul_zero]

/-- **Averaged size form.** -/
theorem avg_diagMass_window_le_size (addr : α → Base → D) (recs : α → Finset D) {m : ℕ}
    (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m) (L : ℕ) (σ : Matrix α α ℂ) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ) ≤
      (m * L / 2 ^ 160 : ℝ≥0∞) * ∑ a, ((recs a).card : ℝ≥0∞) * ENNReal.ofReal (σ a a).re := by
  rw [avg, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  calc ((2 : ℝ≥0∞) ^ 160)⁻¹ * ∑ b, diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ
      ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ *
          ∑ a, ((recs a).card * m * L : ℝ≥0∞) * ENNReal.ofReal (σ a a).re := by
        gcongr
        exact sum_diagMass_window_le addr recs hm L σ
    _ = _ := by
        rw [div_eq_mul_inv, mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring

/-- **Adaptive address maps with multiplicity.** Every state `a` carries its own address map
`addr a`, under which each point has at most `m` addresses. -/
theorem avg_diagMass_window_le_mult (addr : α → Base → D) (recs : α → Finset D) {m : ℕ}
    (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m) (L : ℕ) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) {t : ℕ} (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ t) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ) ≤
      (t * m * L / 2 ^ 160 : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  rw [avg, Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  calc ((2 : ℝ≥0∞) ^ 160)⁻¹ * ∑ b, diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ
      ≤ ((2 : ℝ≥0∞) ^ 160)⁻¹ * ((t * m * L : ℝ≥0∞) * ENNReal.ofReal σ.trace.re) := by
        gcongr
        exact sum_diagMass_window_le_trace addr recs hm L hσ ht
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Adaptive injective address maps.** -/
theorem avg_diagMass_window_le_adaptive (addr : α → Base → D)
    (haddr : ∀ a, Function.Injective (addr a)) (recs : α → Finset D) (L : ℕ)
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) {t : ℕ}
    (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ t) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b L} σ) ≤
      (t * L / 2 ^ 160 : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  simpa using avg_diagMass_window_le_mult addr recs (fun a ↦ card_fiber_le_one (haddr a)) L hσ ht

/-- **The diagonal bound.** For an injective address map and record sets of at most `t` points on
the diagonal support, the average over the fresh base of the mass of the states whose records meet
the window is at most `t * L / 2^160` times the trace. -/
theorem avg_diagMass_window_le {addr : Base → D} (haddr : Function.Injective addr)
    (recs : α → Finset D) (L : ℕ) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) {t : ℕ}
    (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ t) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window addr b L} σ) ≤
      (t * L / 2 ^ 160 : ℝ≥0∞) * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_window_le_adaptive (fun _ ↦ addr) (fun _ ↦ haddr) recs L hσ ht

/-- **Several record sources.** Records split into a finite family of sources (earlier honest reads,
programmed points, permutation-port records, …) of sizes at most `t i`. -/
theorem avg_diagMass_window_iUnion_le {ι : Type} [Fintype ι] (addr : α → Base → D)
    (recs : ι → α → Finset D) {m : ℕ} (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m)
    (L : ℕ) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) (t : ι → ℕ)
    (ht : ∀ i a, 0 < (σ a a).re → (recs i a).card ≤ t i) :
    avg (fun b ↦ diagMass {a | ∃ i, ∃ d ∈ recs i a, d ∈ window (addr a) b L} σ) ≤
      ((∑ i, t i : ℕ) * m * L / 2 ^ 160 : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  have hset : ∀ b, {a | ∃ i, ∃ d ∈ recs i a, d ∈ window (addr a) b L} =
      {a | ∃ d ∈ univ.biUnion (fun i ↦ recs i a), d ∈ window (addr a) b L} := fun b ↦ by
    ext a
    simp only [Set.mem_ofPred_eq, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨i, d, hd, hw⟩; exact ⟨d, ⟨i, hd⟩, hw⟩
    · rintro ⟨d, ⟨i, hd⟩, hw⟩; exact ⟨i, d, hd, hw⟩
  simp only [hset]
  exact avg_diagMass_window_le_mult addr _ hm L hσ fun a ha ↦
    card_biUnion_le.trans (sum_le_sum fun i _ ↦ ht i a ha)

/-- **Two record sources.** -/
theorem avg_diagMass_window_or_le (addr : α → Base → D) (recs₁ recs₂ : α → Finset D) {m : ℕ}
    (hm : ∀ a d, (univ.filter fun c ↦ addr a c = d).card ≤ m) (L : ℕ) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) {t₁ t₂ : ℕ} (ht₁ : ∀ a, 0 < (σ a a).re → (recs₁ a).card ≤ t₁)
    (ht₂ : ∀ a, 0 < (σ a a).re → (recs₂ a).card ≤ t₂) :
    avg (fun b ↦ diagMass {a | (∃ d ∈ recs₁ a, d ∈ window (addr a) b L) ∨
        ∃ d ∈ recs₂ a, d ∈ window (addr a) b L} σ) ≤
      ((t₁ + t₂ : ℕ) * m * L / 2 ^ 160 : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  have hset : ∀ b, {a | (∃ d ∈ recs₁ a, d ∈ window (addr a) b L) ∨
      ∃ d ∈ recs₂ a, d ∈ window (addr a) b L} =
      {a | ∃ d ∈ recs₁ a ∪ recs₂ a, d ∈ window (addr a) b L} := fun b ↦ by
    ext a
    simp only [Set.mem_ofPred_eq, mem_union]
    constructor
    · rintro (⟨d, hd, hw⟩ | ⟨d, hd, hw⟩)
      · exact ⟨d, Or.inl hd, hw⟩
      · exact ⟨d, Or.inr hd, hw⟩
    · rintro ⟨d, hd | hd, hw⟩
      · exact Or.inl ⟨d, hd, hw⟩
      · exact Or.inr ⟨d, hd, hw⟩
  simp only [hset]
  exact avg_diagMass_window_le_mult addr _ hm L hσ fun a ha ↦
    card_union_le _ _ |>.trans (Nat.add_le_add (ht₁ a ha) (ht₂ a ha))

end mass

/-! ## The rates at the profile cutoffs -/

section rate

theorem two_pow_mul_two_pow_div (x y z : ℕ) :
    ((2 : ℝ≥0∞) ^ x * 2 ^ y / 2 ^ (x + y + z)) = (2 ^ z)⁻¹ := by
  have h0 : (2 : ℝ≥0∞) ^ x * 2 ^ y ≠ 0 := by positivity
  have ht : (2 : ℝ≥0∞) ^ x * 2 ^ y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  calc (2 : ℝ≥0∞) ^ x * 2 ^ y / 2 ^ (x + y + z)
      = 2 ^ x * 2 ^ y * 1 / (2 ^ x * 2 ^ y * 2 ^ z) := by rw [mul_one, pow_add, pow_add]
    _ = 1 / 2 ^ z := ENNReal.mul_div_mul_left _ _ h0 ht
    _ = _ := one_div _

/-- `2^64 · 2^20 / 2^160 = 2^-76`. -/
theorem rate_standard : ((2 ^ 64 : ℕ) * (limit .standard : ℕ) / 2 ^ 160 : ℝ≥0∞) = (2 ^ 76)⁻¹ := by
  rw [show limit .standard = 2 ^ 20 from rfl, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_mul_two_pow_div 64 20 76

/-- `2^64 · 1 / 2^160 = 2^-96`. -/
theorem rate_automated : ((2 ^ 64 : ℕ) * (limit .automated : ℕ) / 2 ^ 160 : ℝ≥0∞) = (2 ^ 96)⁻¹ := by
  rw [show limit .automated = 2 ^ 0 from rfl, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact two_pow_mul_two_pow_div 64 0 96

variable [DecidableEq D] {α : Type} [Fintype α]

/-- At most `2^64` records per state and the standard cutoff: rate `2^-76`, adaptive addresses. -/
theorem avg_diagMass_window_standard_adaptive (addr : α → Base → D)
    (haddr : ∀ a, Function.Injective (addr a)) (recs : α → Finset D) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ 2 ^ 64) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b (limit .standard)} σ) ≤
      (2 ^ 76)⁻¹ * ENNReal.ofReal σ.trace.re :=
  (avg_diagMass_window_le_adaptive addr haddr recs _ hσ ht).trans_eq (by rw [rate_standard])

/-- At most `2^64` records per state and the standard cutoff: rate `2^-76`. -/
theorem avg_diagMass_window_standard {addr : Base → D} (haddr : Function.Injective addr)
    (recs : α → Finset D) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ 2 ^ 64) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window addr b (limit .standard)} σ) ≤
      (2 ^ 76)⁻¹ * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_window_standard_adaptive (fun _ ↦ addr) (fun _ ↦ haddr) recs hσ ht

/-- At most `2^64` records per state and the automated cutoff: rate `2^-96`, adaptive
addresses. -/
theorem avg_diagMass_window_automated_adaptive (addr : α → Base → D)
    (haddr : ∀ a, Function.Injective (addr a)) (recs : α → Finset D) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ 2 ^ 64) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window (addr a) b (limit .automated)} σ) ≤
      (2 ^ 96)⁻¹ * ENNReal.ofReal σ.trace.re :=
  (avg_diagMass_window_le_adaptive addr haddr recs _ hσ ht).trans_eq (by rw [rate_automated])

/-- At most `2^64` records per state and the automated cutoff: rate `2^-96`. -/
theorem avg_diagMass_window_automated {addr : Base → D} (haddr : Function.Injective addr)
    (recs : α → Finset D) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (ht : ∀ a, 0 < (σ a a).re → (recs a).card ≤ 2 ^ 64) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ recs a, d ∈ window addr b (limit .automated)} σ) ≤
      (2 ^ 96)⁻¹ * ENNReal.ofReal σ.trace.re :=
  avg_diagMass_window_automated_adaptive (fun _ ↦ addr) (fun _ ↦ haddr) recs hσ ht

end rate

end leanSphincs.QuantumGame.Stopped
