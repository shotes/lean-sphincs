module

public import Proof.Qrpm.Assembly.EventHw
public import Proof.Quantum.Sponge.Addressed
public import Proof.Quantum.Fibers.Price
public import Proof.Quantum.Hybrid.Grade.RecordPorts

@[expose] public section

/-!
# The QRPM event at Keccak sizes: fixed 160-bit targets and full-digest coverage

The sponge simulation of a Keccak permutation runs on the rate `X = KeccakRate` (`2^1088`) and the
capacity `Z = KeccakCapacity` (`2^512`). The QRPM event of the hardwired register is the union of
two target events (`qrpmBad`):

* **Structural targets** (`HwTargetBad π truncate160 structTgt N`): a tail `t` of the union of the
  hardwired and database cells reaching its fixed 160-bit target `structTgt W m t` (a tree, chain,
  FORS or surrogate value at the tail's address, `none` for an honest or untargeted tail). Each
  target has `2^928` rates (`card_truncate160_fiber`), the fraction `u = 2^-160`.
* **Coverage** (`HwTargetBad π (covOut d) (covTgt covTail) N`): a digest tail (`covTail W m t`)
  whose output rate lands and whose kept view is covered by the disclosed kept views `d`
  (`covOut d x`: `Landed (rateView x).1 ∧ CoverAll (rateKept x) d`). Using the full digest view,
  the covered rates account for exactly the fraction `price d` of all rates
  (`covCount_div_eq_price`, from Fibers' `freshRateFraction_eq_price`, which already includes
  landing): no `2^16` factor and no second `1/256`.

Results, for every slice `(W, m)` and `PermGood π 18`:

* `upClosed_slice_qrpmBad`, `not_mem_qrpmBad_empty`: upward closure and the empty start.
* `freshBound_slice_qrpmBad`: below `T` database entries and at most `N` hardwired cells per
  function, the fresh rate `qrpmRate (N + T) d`.
* `qrpmRate_le_cube`: `qrpmRate T d ≤ 2^-160 + price d + 2 · 54 (T + 1)³ / 2^512`, Gate 0's
  `u + p + 2ε` with `ε = 54 · size³ / 2^512`; `qrpmRate_le` at sizes `T ≤ 2^68`:
  `≤ 2^-160 + price d + 2 · 2^-302`.
* `mem_qrpmBad_of_struct`, `mem_qrpmBad_of_cov`: the database facts that put a state in the event.
* `labelFree_qrpmBad`: with targets that do not read Stopped's record label, the event does not
  (`LabelFree`), so record ports cost `0`.

`ε` here is the per-call fresh density of `Quantum.Sponge.eventWeight_spongeHardwiredRuntime_le`
and of Stopped's `Costs.eventWeight_runtimeR_le_ledger` (`√(6 ε)` per sponge call), and of
Read's `rpow_inv_two_eventWeight_keepReads_le` for the classical verifier's reads (`√ε` per read).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Event

open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)

variable [Params]

/-! ## The coverage indicator -/

/-- A rate lands and its kept view is covered by the disclosed kept views `d`. -/
noncomputable def covOut (d : Multiset Security.ForsPrice.View) (x : KeccakRate) : Bool :=
  open scoped Classical in
  decide (Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
    Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d)

/-- The number of covered rates. -/
noncomputable def covCount (d : Multiset Security.ForsPrice.View) : ℕ :=
  #(univ.filter fun x : KeccakRate ↦ covOut d x = true)

open scoped Classical in
theorem covOut_eq_true_iff (d : Multiset Security.ForsPrice.View) (x : KeccakRate) :
    covOut d x = true ↔ Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d := by
  unfold covOut
  exact decide_eq_true_iff

/-- **The covered rates are the fraction `price d`** of all rates, landing included. -/
theorem covCount_div_eq_price (d : Multiset Security.ForsPrice.View) :
    (covCount d : ℝ≥0∞) / Fintype.card KeccakRate = Security.ForsPrice.price d := by
  have hc : covCount d = #(univ.filter fun x : leanSphincs.Quantum.Fibers.Rate ↦
      Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
        Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d) :=
    congrArg Finset.card (Finset.ext fun x ↦ by
      simp only [mem_filter, mem_univ, true_and]
      exact covOut_eq_true_iff d x)
  rw [hc]
  exact leanSphincs.Quantum.Fibers.freshRateFraction_eq_price d

/-! ## The event -/

variable {M : Type}

/-- The coverage target of a digest tail: `true`. -/
def covTgt (covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool)
    (W : Hw KeccakRate KeccakCapacity) (m : M) (t : List KeccakRate) : Option Bool :=
  if covTail W m t then some true else none

/-- **The QRPM event of the hardwired register**: at most `N` hardwired cells per function, and a
tail of the union reaching its fixed 160-bit target, or a digest tail reaching a covered rate. -/
noncomputable def qrpmBad (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ)
    (structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160))
    (covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool)
    (d : Multiset Security.ForsPrice.View) : Set (HwReg KeccakRate KeccakCapacity M) :=
  HwTargetBad π truncate160 structTgt N ∪ HwTargetBad π (covOut d) (covTgt covTail) N

/-- The fresh rate of the QRPM event below `T` entries: the structural and the coverage rates. -/
noncomputable def qrpmRate (T : ℕ) (d : Multiset Security.ForsPrice.View) : ℝ≥0∞ :=
  preimageRateBound (X := KeccakRate) (Z := KeccakCapacity) T 18 (2 ^ 928) +
    preimageRateBound (X := KeccakRate) (Z := KeccakCapacity) T 18 (covCount d)

variable {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {N : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **Every slice is upward closed.** -/
theorem upClosed_slice_qrpmBad (W : Hw KeccakRate KeccakCapacity) (m : M) :
    UpClosed (slice (qrpmBad π N structTgt covTail d) W m) :=
  upClosed_of_union (S := slice (HwTargetBad π truncate160 structTgt N) W m)
    (T := slice (HwTargetBad π (covOut d) (covTgt covTail) N) W m) (fun _ ↦ Iff.rfl)
    (upClosed_slice_hwTargetBad W m) (upClosed_slice_hwTargetBad W m)

/-- **The start is outside the event**: no database entry and no hardwired cell. -/
theorem not_mem_qrpmBad_empty (m : M) :
    ((Database.empty, Database.empty, Database.empty), hwEmpty KeccakRate KeccakCapacity, m) ∉
      qrpmBad π N structTgt covTail d := by
  rintro (h | h)
  · exact empty_not_mem_hwTargetBad m h
  · exact empty_not_mem_hwTargetBad m h

open scoped Classical in
/-- **The fresh bound of every slice** below `T` database entries: `qrpmRate (N + T) d`. -/
theorem freshBound_slice_qrpmBad [DecidablePred (· ∈ qrpmBad π N structTgt covTail d)]
    (hπ : PermGood π 18) (T : ℕ) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    FreshBound (slice (qrpmBad π N structTgt covTail d) W m) T (qrpmRate (N + T) d) :=
  freshBound_of_union (S := slice (HwTargetBad π truncate160 structTgt N) W m)
    (T := slice (HwTargetBad π (covOut d) (covTgt covTail) N) W m) (fun _ ↦ Iff.rfl)
    (freshBound_slice_hwTargetBad_of_tgt hπ
      (fun _ _ _ y _ ↦ (card_truncate160_fiber y).le) T W m)
    (freshBound_slice_hwTargetBad_of_tgt hπ (fun W m t y h ↦ by
      unfold covTgt at h
      split_ifs at h
      cases h
      exact le_rfl) T W m)

/-! ## The rate at Keccak sizes -/

/-- The capacity rates of one target event are at most `54 (T + 1)³ / 2^512`. -/
theorem preimageRateBound_le_add_cube (T F : ℕ) :
    preimageRateBound (X := KeccakRate) (Z := KeccakCapacity) T 18 F ≤
      (F : ℝ≥0∞) / 2 ^ 1088 + ((3 * 18 * (T + 1) ^ 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  refine (preimageRateBound_le_cube (by norm_num : 2 ≤ 18) T F).trans ?_
  rw [card_keccakRate, card_keccakCapacity, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact max_le le_self_add le_add_self

/-- **The fresh rate, symbolically**: `2^-160 + price d + 2 · 54 (T + 1)³ / 2^512`. -/
theorem qrpmRate_le_cube (T : ℕ) (d : Multiset Security.ForsPrice.View) :
    qrpmRate T d ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + Security.ForsPrice.price d +
      2 * (((3 * 18 * (T + 1) ^ 3 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  have h1 := preimageRateBound_le_add_cube T (2 ^ 928)
  have h2 := preimageRateBound_le_add_cube T (covCount d)
  have hu : ((2 ^ 928 : ℕ) : ℝ≥0∞) / 2 ^ 1088 = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 928 * 2 ^ 160 by rw [← pow_add], Nat.cast_pow,
      Nat.cast_ofNat, ← one_div, ← ENNReal.mul_div_mul_left 1 (2 ^ 160 : ℝ≥0∞)
        (c := (2 : ℝ≥0∞) ^ 928) (by positivity) (by simp), mul_one]
  have hp : (covCount d : ℝ≥0∞) / 2 ^ 1088 = Security.ForsPrice.price d := by
    rw [← covCount_div_eq_price d, card_keccakRate, Nat.cast_pow, Nat.cast_ofNat]
  rw [hu] at h1
  rw [hp] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  rw [two_mul]
  abel

/-- At most `2^68` entries the capacity rate `54 (T + 1)³ / 2^512` is below `2^-302`. -/
theorem cube_div_le_keccak {T : ℕ} (hT : T ≤ 2 ^ 68) :
    ((3 * 18 * (T + 1) ^ 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ (2 ^ 302 : ℝ≥0∞)⁻¹ := by
  have cap : 3 * 18 * (T + 1) ^ 3 * 2 ^ 302 ≤ 2 ^ 512 * 1 := by
    calc 3 * 18 * (T + 1) ^ 3 * 2 ^ 302
        ≤ 3 * 18 * (2 ^ 68 + 1) ^ 3 * 2 ^ 302 := by gcongr
      _ ≤ 2 ^ 512 * 1 := by decide +kernel
  have h := natCast_div_le_natCast_div (n := 3 * 18 * (T + 1) ^ 3) (m := 2 ^ 512) (p := 1)
    (q := 2 ^ 302) (by positivity) cap
  have e1 : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 512 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 302 : ℕ) : ℝ≥0∞) = 2 ^ 302 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rwa [e1, e2, Nat.cast_one, one_div] at h

/-- **The fresh rate at Keccak sizes**: for at most `2^68` entries,
`qrpmRate T d ≤ 2^-160 + price d + 2 · 2^-302`. -/
theorem qrpmRate_le {T : ℕ} (hT : T ≤ 2 ^ 68) (d : Multiset Security.ForsPrice.View) :
    qrpmRate T d ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + Security.ForsPrice.price d + 2 * (2 ^ 302 : ℝ≥0∞)⁻¹ :=
  (qrpmRate_le_cube T d).trans (by gcongr; exact cube_div_le_keccak hT)

theorem qrpmRate_ne_top (T : ℕ) (d : Multiset Security.ForsPrice.View) : qrpmRate T d ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (qrpmRate_le_cube T d)
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp,
    Security.ForsPrice.price_ne_top d⟩, ENNReal.mul_ne_top (by simp) ?_⟩
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)

/-! ## Entering the event -/

/-- **A structural hit is in the event**: a tail of the union reaching its 160-bit target. -/
theorem mem_qrpmBad_of_struct {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M} (hN : dbGrade W ≤ N) {t : List KeccakRate}
    {y : Bits 160} (ht : structTgt W m t = some y)
    (hr : Reaches π (union W D) truncate160 t y) : (D, W, m) ∈ qrpmBad π N structTgt covTail d :=
  .inl ⟨hN, .inr ⟨t, y, ht, hr⟩⟩

/-- **A covered digest tail is in the event**: a digest tail of the union reaching a rate that
lands and whose kept view is covered. -/
theorem mem_qrpmBad_of_cov {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M} (hN : dbGrade W ≤ N) {t : List KeccakRate}
    (ht : covTail W m t = true) {x : KeccakRate} (hr : Reaches π (union W D) id t x)
    (hx : Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d) :
    (D, W, m) ∈ qrpmBad π N structTgt covTail d := by
  refine .inr ⟨hN, .inr ⟨t, true, by simp [covTgt, ht], ?_⟩⟩
  obtain ⟨z, xi, w, hht, hw, rfl⟩ := hr
  exact ⟨z, xi, w, hht, hw, ((covOut_eq_true_iff d _).2 hx).symm⟩

/-! ## The record label -/

open _root_.Quantum.Xmss.Assembly in
/-- **The event does not read Stopped's record label** when its targets do not. -/
theorem labelFree_qrpmBad {S M' : Type} [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
    {structTgt : Hw KeccakRate KeccakCapacity → Finset S × M' → List KeccakRate → Option (Bits 160)}
    {covTail : Hw KeccakRate KeccakCapacity → Finset S × M' → List KeccakRate → Bool}
    (hs : ∀ W T T' m, structTgt W (T, m) = structTgt W (T', m))
    (hc : ∀ W T T' m, covTail W (T, m) = covTail W (T', m)) :
    LabelFree KeccakRate KeccakCapacity S M' (qrpmBad π N structTgt covTail d) := by
  intro D W T T' m
  have hc' : covTgt covTail W (T, m) = covTgt covTail W (T', m) := by
    funext t
    simp only [covTgt, hc W T T' m]
  simp only [qrpmBad, Set.mem_union, mem_hwTargetBad_iff, hs W T T' m, hc']

end leanSphincs.QuantumGame.Qrpm.Event

end
