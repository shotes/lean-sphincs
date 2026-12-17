module

public import Proof.Qrpm.Assembly.EligibleStruct
public import Proof.Qrpm.Assembly.LoadRoot
public import Proof.Qrpm.Assembly.MaskCost

@[expose] public section

/-!
# The eligible load of the structural hardwire

`HwLoad2 M P π k k' y`: under **every** 20-byte root and for **every** request `m`, no three
distinct bases of `m` have an `H_msg` label incident to the structural rows of `Paths.table` (their `h`
cells, entering rates or middle rates, `Hit`). This is the static count that lets the prior
window carry the whole structural hardwire (all `R ≤ 2^64` rounds, `round_count_tight`) at the
price of two labels per request instead of eighteen per hardwired row (`EligibleWindow`).

* At most one base per request is not eligible (`card_not_elig_le`), so three distinct incident
  bases contain two distinct eligible incident ones (`exists_elig_pair`).
* `avg_not_hwLoad2_le`: over uniform `(y, π, k', k)`, with the root an arbitrary 20-byte value (a
  union over the `2^160` roots, so the root may depend on all coordinates), `HwLoad2` fails for at
  most `R² / |X| + 2^800 (2 R / |X| + R² meetCost)`: colliding entering rates once, and
  `avg_pair_le` for every root, request and ordered pair of bases (`2^160 · 2^320 · 2^320`).
* `avg_not_hwLoad2_profile_le`: at Keccak's sizes, `R ≤ 2^64` and `meetCost ≤ 2^-1023`, at most
  `2^-94`, for both profiles. `avg_not_hwLoad2_masked_le`: the same in the order of `Load.masked`
  (`π, k, k', y`), with no mask and no conditioning on `π`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak Paths

theorem length_rootOfBase (r : Stopped.Base) : (rootOfBase r).length = N := by
  rw [rootOfBase, Vector.length_toList]
  rfl

theorem exists_rootOfBase {root : Bytes} (hr : root.length = N) :
    ∃ r : Stopped.Base, rootOfBase r = root :=
  have hl : root.length = 20 := hr
  ⟨Stopped.base (vec root hl), by rw [rootOfBase, Equiv.symm_apply_apply, vec_toList]⟩

theorem flag_or_le (A B : Prop) : flag (A ∨ B) ≤ flag A + flag B := by
  by_cases ha : A
  · rw [flag_true (Or.inl ha), flag_true ha]
    exact le_self_add
  · by_cases hb : B
    · rw [flag_true (Or.inr hb), flag_true hb]
      exact le_add_self
    · rw [flag_false fun h ↦ h.elim ha hb]
      exact zero_le

theorem flag_exists4_le {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (Q : A → B → C → D → Prop) :
    flag (∃ a b c d, Q a b c d) ≤ ∑ a, ∑ b, ∑ c, ∑ d, flag (Q a b c d) :=
  (flag_exists_le_sum _).trans (sum_le_sum fun _ _ ↦ (flag_exists_le_sum _).trans
    (sum_le_sum fun _ _ ↦ (flag_exists_le_sum _).trans
      (sum_le_sum fun _ _ ↦ flag_exists_le_sum _)))

/-! ## Numbers -/

theorem pow_mul_inv_le {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ c)⁻¹ := by
  calc (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ (2 : ℝ≥0∞) ^ (b - c) * ((2 : ℝ≥0∞) ^ b)⁻¹ := by
        gcongr
        · norm_num
        · omega
    _ = _ := by
        have e := two_pow_mul_inv (b - c) c
        rwa [Nat.sub_add_cancel (by omega)] at e

theorem two_mul_inv_pow (c : ℕ) : 2 * ((2 : ℝ≥0∞) ^ (c + 1))⁻¹ = ((2 : ℝ≥0∞) ^ c)⁻¹ := by
  have e := two_pow_mul_inv 1 c
  rwa [pow_one, add_comm] at e

theorem card_rate_inv : (Fintype.card X : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞) ^ 1088)⁻¹ := by
  rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]

/-- `meetCost ≤ 2^-1023` at Keccak's sizes. -/
theorem meetCost_le : meetCost X Z ≤ ((2 : ℝ≥0∞) ^ 1023)⁻¹ := by
  have hZ : (Fintype.card Z : ℝ≥0∞) = 2 ^ 512 := by
    rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have hXZ : (2 : ℝ≥0∞) ^ 1599 ≤ ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) := by
    rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
    have h : (2 : ℕ) ^ 1599 ≤ 2 ^ (1088 + 512) - 1 := by
      rw [show 1088 + 512 = 1599 + 1 from rfl, pow_succ]
      have := Nat.one_le_two_pow (n := 1599)
      omega
    exact_mod_cast h
  unfold meetCost
  rw [hZ, ← pow_mul]
  calc ((2 : ℝ≥0∞) ^ (512 * 2))⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 512 *
        ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
      ≤ ((2 : ℝ≥0∞) ^ 1024)⁻¹ + (2 : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ 512 * ((2 : ℝ≥0∞) ^ 1599)⁻¹) :=
        add_le_add le_rfl (mul_le_mul' (by norm_num)
          (mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hXZ)))
    _ ≤ ((2 : ℝ≥0∞) ^ 1024)⁻¹ + ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by
        rw [← mul_assoc, ← pow_add]
        exact add_le_add le_rfl (pow_mul_inv_le (by norm_num))
    _ = _ := by rw [← two_mul, two_mul_inv_pow]

/-- **The union at `R ≤ 2^64` rounds**: `R²/|X| + 2^800 (2 R/|X| + R² meetCost) ≤ 2^-94`
(`800 = 160 + 320 + 320`): the first two terms are at most `2^-96` each, the last `2^-95`. -/
theorem hwLoad2_bound_le {R : ℕ} (hR : R ≤ 2 ^ 64) :
    (R : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (2 : ℝ≥0∞) ^ 800 * (2 * ((R : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
          (R : ℝ≥0∞) ^ 2 * meetCost X Z) ≤ ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
  have h1 : (R : ℝ≥0∞) ≤ 2 ^ 64 := by exact_mod_cast hR
  have h2 : (R : ℝ≥0∞) ^ 2 ≤ 2 ^ 128 :=
    (pow_le_pow_left' h1 2).trans_eq (by rw [← pow_mul])
  rw [card_rate_inv]
  have a : (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ :=
    (mul_le_mul' h2 le_rfl).trans (pow_mul_inv_le (by norm_num))
  have b : (2 : ℝ≥0∞) ^ 800 * (2 * ((R : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1088)⁻¹)) ≤
      ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
    calc _ ≤ (2 : ℝ≥0∞) ^ 800 * ((2 : ℝ≥0∞) ^ 1 * ((2 : ℝ≥0∞) ^ 64 * ((2 : ℝ≥0∞) ^ 1088)⁻¹)) := by
          rw [pow_one]; gcongr
      _ ≤ _ := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          exact pow_mul_inv_le (by norm_num)
  have c : (2 : ℝ≥0∞) ^ 800 * ((R : ℝ≥0∞) ^ 2 * meetCost X Z) ≤ ((2 : ℝ≥0∞) ^ 95)⁻¹ := by
    calc _ ≤ (2 : ℝ≥0∞) ^ 800 * ((2 : ℝ≥0∞) ^ 128 * ((2 : ℝ≥0∞) ^ 1023)⁻¹) := by
          gcongr
          exact meetCost_le
      _ ≤ _ := by
          rw [← mul_assoc, ← pow_add]
          exact pow_mul_inv_le (by norm_num)
  rw [mul_add, ← add_assoc]
  calc _ ≤ ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((2 : ℝ≥0∞) ^ 95)⁻¹ :=
        add_le_add (add_le_add a b) c
    _ = _ := by rw [← two_mul, two_mul_inv_pow, ← two_mul, two_mul_inv_pow]

section params

variable [Params] (M : Mat)

/-! ## The static event -/

/-- **The eligible load of the structural hardwire**: under every root, no request has three
distinct bases whose labels are incident to the structural rows. -/
def HwLoad2 (P : Bytes) (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) : Prop :=
  ∀ root : Bytes, root.length = N → ∀ (m : Req) (b₁ b₂ b₃ : Stopped.Base), b₁ ≠ b₂ → b₁ ≠ b₃ →
    b₂ ≠ b₃ → Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b₁) →
    Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b₂) →
    Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b₃) → False

/-- Two distinct eligible bases of request `m` under the root `r`, both incident. -/
def PairBad (P : Bytes) (r : Stopped.Base) (m : Req) (b₁ b₂ : Stopped.Base)
    (π : Equiv.Perm (X × Z)) (k k' : X → Z) (y : Round → X) : Prop :=
  b₁ ≠ b₂ ∧ Elig M b₁ ∧ Elig M b₂ ∧ Function.Injective (xp M y) ∧
    IncX M π k k' y (hmIn P (rootOfBase r) (m, b₁)).1 ∧
    IncX M π k k' y (hmIn P (rootOfBase r) (m, b₂)).1

/-- Of two distinct bases one is eligible (`card_not_elig_le`). -/
theorem elig_or_elig {b b' : Stopped.Base} (hne : b ≠ b') : Elig M b ∨ Elig M b' := by
  by_contra h
  rw [not_or] at h
  have hc := (card_not_elig_le M).trans_lt' (one_lt_card.mpr
    ⟨b, mem_filter.mpr ⟨mem_univ b, h.1⟩, b', mem_filter.mpr ⟨mem_univ b', h.2⟩, hne⟩)
  exact lt_irrefl _ hc

/-- **Three distinct incident bases contain two distinct eligible ones.** -/
theorem exists_elig_pair {b₁ b₂ b₃ : Stopped.Base} (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃)
    (h₂₃ : b₂ ≠ b₃) :
    ∃ c₁ c₂, (c₁ = b₁ ∨ c₁ = b₂ ∨ c₁ = b₃) ∧ (c₂ = b₁ ∨ c₂ = b₂ ∨ c₂ = b₃) ∧ c₁ ≠ c₂ ∧
      Elig M c₁ ∧ Elig M c₂ := by
  by_cases e₁ : Elig M b₁
  · by_cases e₂ : Elig M b₂
    · exact ⟨b₁, b₂, Or.inl rfl, Or.inr (Or.inl rfl), h₁₂, e₁, e₂⟩
    · exact ⟨b₁, b₃, Or.inl rfl, Or.inr (Or.inr rfl), h₁₃, e₁,
        (elig_or_elig M h₂₃).resolve_left e₂⟩
  · exact ⟨b₂, b₃, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), h₂₃,
      (elig_or_elig M h₁₂).resolve_left e₁, (elig_or_elig M h₁₃).resolve_left e₁⟩

theorem not_hwLoad2_imp {P : Bytes} (hp : P.length = N) {π : Equiv.Perm (X × Z)} {k k' : X → Z}
    {y : Round → X} (hA : Function.Injective (xp M y)) (h : ¬HwLoad2 M P π k k' y) :
    ∃ r m b₁ b₂, PairBad M P r m b₁ b₂ π k k' y := by
  unfold HwLoad2 at h
  push Not at h
  obtain ⟨root, hr, m, b₁, b₂, b₃, h₁₂, h₁₃, h₂₃, i₁, i₂, i₃⟩ := h
  obtain ⟨r, rfl⟩ := exists_rootOfBase hr
  obtain ⟨c₁, c₂, hc₁, hc₂, hne, e₁, e₂⟩ := exists_elig_pair M h₁₂ h₁₃ h₂₃
  have inc (c : Stopped.Base) (hc : c = b₁ ∨ c = b₂ ∨ c = b₃) :
      IncX M π k k' y (hmIn P (rootOfBase r) (m, c)).1 := by
    rcases hc with rfl | rfl | rfl
    exacts [incX_of_hit M hp hr i₁, incX_of_hit M hp hr i₂, incX_of_hit M hp hr i₃.1]
  exact ⟨r, m, c₁, c₂, hne, e₁, e₂, hA, inc c₁ hc₁, inc c₂ hc₂⟩

/-- One term of the union: `avg_pair_le` at two distinct eligible bases. -/
theorem avg_pairBad_le {P : Bytes} (hp : P.length = N) (r : Stopped.Base) (m : Req)
    (b₁ b₂ : Stopped.Base) :
    avg (fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦ flag (PairBad M P r m b₁ b₂ π k k' y)) ≤
      2 * ((Fintype.card Round : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z := by
  by_cases hb : b₁ ≠ b₂ ∧ Elig M b₁ ∧ Elig M b₂
  · obtain ⟨hne, e₁, e₂⟩ := hb
    have hr := length_rootOfBase r
    have hx : (hmIn P (rootOfBase r) (m, b₁)).1 ≠ (hmIn P (rootOfBase r) (m, b₂)).1 :=
      fun e ↦ hne (congrArg Prod.snd (hmIn_fst_injective hp hr e))
    refine le_trans (avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦
      flag_mono fun h ↦ h.2.2.2) (avg_pair_le M hx ?_ ?_)
    · exact fun y r' h0 ↦ xp_ne_hmIn M hp hr e₁ y r' h0
    · exact fun y r' h0 ↦ xp_ne_hmIn M hp hr e₂ y r' h0
  · exact (avg_le fun y ↦ avg_le fun π ↦ avg_le fun k' ↦ avg_le fun k ↦ by
      rw [flag_false fun h ↦ hb ⟨h.1, h.2.1, h.2.2.1⟩]).trans zero_le

/-- **The eligible load fails** for at most `R² / |X| + 2^800 (2 R / |X| + R² meetCost)` of the
uniform coordinates `(y, π, k', k)`, whatever the root. -/
theorem avg_not_hwLoad2_le {P : Bytes} (hp : P.length = N) :
    avg (fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦ flag (¬HwLoad2 M P π k k' y)) ≤
      (Fintype.card Round : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (2 : ℝ≥0∞) ^ 800 * (2 * ((Fintype.card Round : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
          (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z) := by
  set β := 2 * ((Fintype.card Round : ℝ≥0∞) * (Fintype.card X : ℝ≥0∞)⁻¹) +
    (Fintype.card Round : ℝ≥0∞) ^ 2 * meetCost X Z
  have hpt (y : Round → X) (π : Equiv.Perm (X × Z)) (k' k : X → Z) :
      flag (¬HwLoad2 M P π k k' y) ≤ flag (¬Function.Injective (xp M y)) +
        ∑ r : Stopped.Base, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
          flag (PairBad M P r m b₁ b₂ π k k' y) := by
    refine (flag_mono fun h ↦ ?_).trans ((flag_or_le _ _).trans (add_le_add le_rfl
      (flag_exists4_le _)))
    by_cases hA : Function.Injective (xp M y)
    · exact Or.inr (not_hwLoad2_imp M hp hA h)
    · exact Or.inl hA
  calc _ ≤ avg (fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦ flag (¬Function.Injective (xp M y)) +
          ∑ r : Stopped.Base, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
            flag (PairBad M P r m b₁ b₂ π k k' y)) :=
        avg_mono fun y ↦ avg_mono fun π ↦ avg_mono fun k' ↦ avg_mono fun k ↦ hpt y π k' k
    _ = avg (fun y : Round → X ↦ flag (¬Function.Injective (xp M y))) +
        ∑ r : Stopped.Base, ∑ m : Req, ∑ b₁ : Stopped.Base, ∑ b₂ : Stopped.Base,
          avg (fun y : Round → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
            avg fun k : X → Z ↦ flag (PairBad M P r m b₁ b₂ π k k' y)) := by
        simp only [avg_add, avg_const, avg_finset_sum]
    _ ≤ (Fintype.card Round : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ∑ _r : Stopped.Base, ∑ _m : Req, ∑ _b₁ : Stopped.Base, ∑ _b₂ : Stopped.Base, β :=
        add_le_add (avg_xp_not_injective M) (sum_le_sum fun r _ ↦ sum_le_sum fun m _ ↦
          sum_le_sum fun b₁ _ ↦ sum_le_sum fun b₂ _ ↦ avg_pairBad_le M hp r m b₁ b₂)
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        rw [card_base, card_req, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
          ← pow_add]

end params

/-- **Both profiles**: the eligible load fails for at most `2^-94` of the coordinates. -/
theorem avg_not_hwLoad2_profile_le (p : Profile) (M : @Mat p.params) {P : Bytes}
    (hp : P.length = N) :
    avg (fun y : @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        avg fun k : X → Z ↦ flag (¬@HwLoad2 p.params M P π k k' y)) ≤
      ((2 : ℝ≥0∞) ^ 94)⁻¹ :=
  (@avg_not_hwLoad2_le p.params M P hp).trans (hwLoad2_bound_le (round_count_tight p))

/-- **In the order of `Load.masked`** (`π, k, k', y`): no mask flag and no conditioning on `π`. -/
theorem avg_not_hwLoad2_masked_le (p : Profile) (M : @Mat p.params) {P : Bytes}
    (hp : P.length = N) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
        avg fun y : @Round p.params → X ↦ flag (¬@HwLoad2 p.params M P π k k' y)) ≤
      ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
  refine le_of_eq_of_le ?_ (avg_not_hwLoad2_profile_le p M hp)
  calc _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦
          avg fun y : @Round p.params → X ↦ avg fun k' : X → Z ↦
            flag (¬@HwLoad2 p.params M P π k k' y)) :=
        avg_congr fun π ↦ avg_congr fun k ↦ avg_comm _
    _ = avg (fun π : Equiv.Perm (X × Z) ↦ avg fun y : @Round p.params → X ↦
          avg fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬@HwLoad2 p.params M P π k k' y)) :=
        avg_congr fun π ↦ avg_comm _
    _ = avg (fun y : @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun k : X → Z ↦ avg fun k' : X → Z ↦ flag (¬@HwLoad2 p.params M P π k k' y)) :=
        avg_comm _
    _ = _ := avg_congr fun y ↦ avg_congr fun π ↦ avg_comm _

end leanSphincs.QuantumGame.Qrpm.Load

end
