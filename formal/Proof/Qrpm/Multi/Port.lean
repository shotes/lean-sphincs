module

public import Proof.Qrpm.Multi.ShortEvent
public import Proof.Qrpm.Parallel.CapacityOp
public import Proof.Qrom.Multi.Forecast

@[expose] public section

/-!
# The parallel fresh step at the joint short event (§5.3)

The mixed sublayer of `Parallel/{Mixed,Duplicates,FreshH,Pivotal,Rotation,Fresh}` consumes, for one
event of the hardwired register, `h` cell locality, a positive witness of at most `28` keys per
capacity port, and per-port graded scalar fresh estimates. Here they are supplied for the joint
event `shadow7ₙ π F str cov d` of `n` users; only the event parameters change, never the matrix
proof.

* **Port `h`** (`card_hitₙ_div_le`, `shortHₙ`): with `k`, `k'` fixed, a fresh `h` cell has one
  short tail; with unique owners (`OwnerUnique`) its hits are **one** structural fiber (`2^928`
  rates, `u = 2^-160`) or **one** covered fiber (`covCount (d i)` rates, `price (d i)`), never a
  sum over users: the fraction `u + topPrice d`, `topPrice d = sup_i price (d i)`.
* **Ports `k`, `k'`**: the crossing count `2^16 (T + 1)^2` of the whole forest
  (`card_hitBad7_updateK_le`), the fraction `capFrac T`, independent of the targets.
* `portBound_keyBad7ₙ`, `portBound_slice_shadow7ₙ`, `freshBound_slice_shadow7ₙ_ceil`: the port
  bounds of every slice through the frozen register.
* `mem_shadow7ₙ_iff_badH7ₙ`, `cellLocal_badH7ₙ`, `portWitness_shadow7ₙ_k`, `…_k'`,
  `card_witK7ₙ_le`, `card_witK'7ₙ_le`, `scalarFreshAt_shadow7ₙ_h`, `…_k`, `…_k'`: the operator
  hypotheses.
* `bareRule_shadow7ₙ_of`, `bareRule_shadow7ₙ`: **the parallel fresh step**: a width-`P` sublayer
  with any ports from an input of live grade `≤ n'` gives
  `√mass_B(σ) ≤ √mass_B(ρ) + √(P · price6ₙ d · tr ρ)`,
  `price6ₙ d = 6 (2^-160 + topPrice d + 2^-168) = Multi.freshRate (2^-160 + 2^-168) d`.
* `bareRule_bad7ₙ`: at actual words, the selection, signed and disclosure vectors, for a frozen
  register of at most `2^119` rows per table (the whole forest), live grades up to `2^157`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel _root_.Quantum.Sponge.Short
open _root_.Quantum.Qrom (Bits)
open leanSphincs.QuantumGame.Parallel.Qrpm

/-! ## The rates -/

section Rates

variable [leanSphincs.Params] {n : ℕ}

/-- **The `h` port fraction of the joint event**: `u + topPrice d`. -/
noncomputable def shortHₙ (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) : ℝ≥0∞ :=
  (2 ^ 160 : ℝ≥0∞)⁻¹ + topPrice d

/-- **The per-port squared rate of the joint event**: `6 (u + topPrice d + 2^-168)`. -/
noncomputable def price6ₙ (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) : ℝ≥0∞ :=
  freshRate ((2 ^ 160 : ℝ≥0∞)⁻¹ + (2 ^ 168 : ℝ≥0∞)⁻¹) d

theorem price6ₙ_eq (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    price6ₙ d = 6 * (shortHₙ d + (2 ^ 168 : ℝ≥0∞)⁻¹) := by
  unfold price6ₙ freshRate shortHₙ
  congr 1
  exact add_right_comm _ _ _

theorem price6ₙ_mono : Monotone (price6ₙ (n := n)) :=
  freshRate_mono _

theorem topPrice_ne_top (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    topPrice d ≠ ⊤ :=
  ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    leanSphincs.Security.ForsPrice.landing_le_one) (topPrice_le_landing d)

theorem shortHₙ_ne_top (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    shortHₙ d ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨by simp, topPrice_ne_top d⟩

theorem price6ₙ_ne_top (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    price6ₙ d ≠ ⊤ := by
  rw [price6ₙ_eq]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨shortHₙ_ne_top d, by simp⟩)

/-- One user's scalar rate is below the joint rate. -/
theorem price6_le_price6ₙ (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) (i : Fin n) :
    leanSphincs.QuantumGame.Qrpm.Book.price6 (d i) ≤ price6ₙ d := by
  rw [price6ₙ_eq, leanSphincs.QuantumGame.Qrpm.Book.price6, shortHₙ]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl
    (le_iSup (fun u ↦ leanSphincs.Security.ForsPrice.price (d u)) i)) le_rfl)

/-- The structural fiber is the fraction `u = 2^-160`. -/
theorem fiber928_div_eq :
    ((2 ^ 928 : ℕ) : ℝ≥0∞) / Fintype.card KeccakRate = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [card_keccakRate, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 928 * 2 ^ 160 by rw [← pow_add], ← one_div,
    ← ENNReal.mul_div_mul_left 1 (2 ^ 160 : ℝ≥0∞) (c := (2 : ℝ≥0∞) ^ 928) (by positivity)
      (by simp), mul_one]

/-- The truncation fiber of one structural target is the fraction `u = 2^-160`. -/
theorem fiber_truncate160_div_eq (v : Bits 160) :
    (#(univ.filter fun x : KeccakRate ↦ truncate160 x = v) : ℝ≥0∞) /
      Fintype.card KeccakRate = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [card_truncate160_fiber]
  exact fiber928_div_eq

end Rates

/-! ## The `h` fraction under unique owners -/

section Fiber

variable [leanSphincs.Params] {n : ℕ} {str : Fin n → List KeccakRate → Option (Bits 160)}
  {cov : Fin n → List KeccakRate → Bool}

open Classical in
/-- At a tail with a structural owner the hits are one truncation fiber. -/
theorem card_hitₙ_div_le_of_str (hO : OwnerUnique str cov)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) {t : List KeccakRate} {i : Fin n}
    {v : Bits 160} (hv : str i t = some v) :
    (#(univ.filter fun x ↦ hitₙ str cov d t x) : ℝ≥0∞) / Fintype.card KeccakRate ≤
      (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have hc : #(univ.filter fun x ↦ hitₙ str cov d t x) ≤
      #(univ.filter fun x : KeccakRate ↦ truncate160 x = v) :=
    card_le_card (monotone_filter_right _ fun _ _ h ↦ hO.hit_of_str hv h)
  exact (ENNReal.div_le_div_right (Nat.cast_le.2 hc) _).trans (fiber_truncate160_div_eq v).le

open Classical in
/-- At a coverage tail the hits are the rates covered by the owner's disclosure. -/
theorem card_hitₙ_div_le_of_cov (hO : OwnerUnique str cov)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) {t : List KeccakRate} {i : Fin n}
    (hi : cov i t = true) :
    (#(univ.filter fun x ↦ hitₙ str cov d t x) : ℝ≥0∞) / Fintype.card KeccakRate ≤
      leanSphincs.Security.ForsPrice.price (d i) := by
  have hle : #(univ.filter fun x ↦ hitₙ str cov d t x) ≤
      leanSphincs.QuantumGame.Qrpm.Event.covCount (d i) :=
    card_le_card (monotone_filter_right _ fun _ _ h ↦ hO.hit_of_cov hi h)
  exact (ENNReal.div_le_div_right (Nat.cast_le.2 hle) _).trans
    (leanSphincs.QuantumGame.Qrpm.Event.covCount_div_eq_price _).le

open Classical in
/-- **One fiber per tail**: under unique owners, the full rates a short tail hits are the
truncation fiber of its unique structural owner, or the covered rates of its unique coverage owner
(`u + topPrice d` in either case; no sum over users). -/
theorem card_hitₙ_div_le (hO : OwnerUnique str cov)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) (t : List KeccakRate) :
    (#(univ.filter fun x ↦ hitₙ str cov d t x) : ℝ≥0∞) / Fintype.card KeccakRate ≤ shortHₙ d := by
  by_cases hs : ∃ i v, str i t = some v
  · obtain ⟨i, v, hv⟩ := hs
    exact (card_hitₙ_div_le_of_str hO d hv).trans le_self_add
  by_cases hc : ∃ i, cov i t = true
  · obtain ⟨i, hi⟩ := hc
    exact (card_hitₙ_div_le_of_cov hO d hi).trans
      ((le_iSup (fun u ↦ leanSphincs.Security.ForsPrice.price (d u)) i).trans le_add_self)
  · have he : univ.filter (fun x ↦ hitₙ str cov d t x) = ∅ :=
      filter_eq_empty_iff.2 fun x _ ⟨i, h⟩ ↦ h.elim (fun h ↦ hs ⟨i, _, h⟩) fun h ↦ hc ⟨i, h.1⟩
    rw [he, card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact bot_le

end Fiber

/-! ## Port bounds -/

section PortBounds

variable [leanSphincs.Params] {n : ℕ} {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str : Fin n → List KeccakRate → Option (Bits 160)}
  {cov : Fin n → List KeccakRate → Bool}
  {d : Fin n → Multiset leanSphincs.Security.ForsPrice.View}

/-- `KeyBad7ₙ` as a set of triples. -/
abbrev keyBad7ₙSet (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : Fin n → List KeccakRate → Option (Bits 160)) (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    Set (Dbs KeccakRate KeccakCapacity) :=
  HitBad7 π (hitₙ str cov d)

open scoped Classical in
/-- **The port bound of the joint event** below `t` entries per table: `u + topPrice d` for `h`,
`c(t)` for `k` and `k'`. -/
theorem portBound_keyBad7ₙ (hπ : PermGood π 18) (hS : SparseLines π) (hO : OwnerUnique str cov)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) (t : ℕ) :
    PortBound (keyBad7ₙSet π str cov d) t (shortHₙ d) (capFrac t) (capFrac t) := by
  have h := portBound_hitBad7 (π := π) (hit := hitₙ str cov d) hπ hS
    (fun s _ ↦ card_hitₙ_div_le hO d s) t
  rw [← capFrac_eq_div_card] at h
  exact h

variable [DecidablePred (· ∈ shadow7ₙ (M := M) π F str cov d)]

/-- **The port bound of every slice**, at every actual hardwire `W` and memory `m`: below `t` live
entries per table and with `dbGrade F ≤ NF`, the rates `u + topPrice d` and `c(NF + t)`. -/
theorem portBound_slice_shadow7ₙ (hπ : PermGood π 18) (hS : SparseLines π)
    (hO : OwnerUnique str cov) {NF : ℕ} (hF : dbGrade F ≤ NF) (t : ℕ)
    (W : Hw KeccakRate KeccakCapacity) (m : M) :
    PortBound (slice (shadow7ₙ (M := M) π F str cov d) W m) t (shortHₙ d) (capFrac (NF + t))
      (capFrac (NF + t)) := by
  classical
  have h := PortBound.lift (S := keyBad7ₙSet π str cov d) (F := F) (t := t) hF
    (portBound_keyBad7ₙ hπ hS hO d (NF + t))
  exact h.congr (Set.ext fun _ ↦ Iff.rfl)

/-- **At enlarged grades** `NF + t + 1 ≤ 2^156`: the common rate `u + topPrice d + 2^-168`. -/
theorem freshBound_slice_shadow7ₙ_ceil (hπ : PermGood π 18) (hS : SparseLines π)
    (hO : OwnerUnique str cov) {NF t : ℕ} (hF : dbGrade F ≤ NF) (ht : NF + t + 1 ≤ 2 ^ 156)
    (W : Hw KeccakRate KeccakCapacity) (m : M) :
    FreshBound (slice (shadow7ₙ (M := M) π F str cov d) W m) t
      (shortHₙ d + (2 ^ 168 : ℝ≥0∞)⁻¹) :=
  (portBound_slice_shadow7ₙ hπ hS hO hF t W m).freshBound le_self_add
    ((capFrac_le_inv168 ht).trans le_add_self) ((capFrac_le_inv168 ht).trans le_add_self)

end PortBounds

/-! ## The operator hypotheses -/

section Operators

variable [leanSphincs.Params] {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {F : Hw KeccakRate KeccakCapacity}
  {str : Fin n → List KeccakRate → Option (Bits 160)} {cov : Fin n → List KeccakRate → Bool}
  {d : Fin n → Multiset leanSphincs.Security.ForsPrice.View}

/-- Cell `z` of the joint shadow event. -/
def badH7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (F : Hw KeccakRate KeccakCapacity)
    (str : Fin n → List KeccakRate → Option (Bits 160)) (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) (z : KeccakCapacity)
    (s : HwReg KeccakRate KeccakCapacity M) : Prop :=
  liveCell F (cellHit7 π (hitₙ str cov d)) z s

/-- **The joint shadow event is the union of its `h` cells.** -/
theorem mem_shadow7ₙ_iff_badH7ₙ (s : HwReg KeccakRate KeccakCapacity M) :
    s ∈ shadow7ₙ (M := M) π F str cov d ↔ ∃ z, badH7ₙ π F str cov d z s :=
  liveEv_iff_exists_liveCell hCells_hitBad7 F s

/-- **Cell locality of the `h` port.** -/
theorem cellLocal_badH7ₙ :
    CellLocal (compressReg KeccakRate KeccakCapacity M) hRead (badH7ₙ (M := M) π F str cov d) :=
  cellLocal_liveCell hCells_hitBad7 F

/-- The `k` witness of a state: at most `28` keys of its union's witness. -/
noncomputable def witK7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : Fin n → List KeccakRate → Option (Bits 160))
    (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View)
    (s : HwReg KeccakRate KeccakCapacity M) : Finset KeccakRate :=
  kWitHit7 π (hitₙ str cov d) (union F s.1)

/-- The `k'` witness of a state. -/
noncomputable def witK'7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : Fin n → List KeccakRate → Option (Bits 160))
    (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View)
    (s : HwReg KeccakRate KeccakCapacity M) : Finset KeccakRate :=
  k'WitHit7 π (hitₙ str cov d) (union F s.1)

theorem card_witK7ₙ_le (s : HwReg KeccakRate KeccakCapacity M) :
    (witK7ₙ π F str cov d s).card ≤ 28 :=
  card_kWitHit7_le _

theorem card_witK'7ₙ_le (s : HwReg KeccakRate KeccakCapacity M) :
    (witK'7ₙ π F str cov d s).card ≤ 28 :=
  card_k'WitHit7_le _

/-- **The `k` port against the 28-key witness**, the support of the pivotal rows. -/
theorem portWitness_shadow7ₙ_k :
    PortWitness (compressReg KeccakRate KeccakCapacity M) kRead
      (· ∈ shadow7ₙ (M := M) π F str cov d) (witK7ₙ π F str cov d) :=
  fun q q' s s' h hs' ↦ portWitness_live_k kWit_hitBad7 F q q' s s' h hs'

/-- **The `k'` port against the 28-key witness.** -/
theorem portWitness_shadow7ₙ_k' :
    PortWitness (compressReg KeccakRate KeccakCapacity M) k'Read
      (· ∈ shadow7ₙ (M := M) π F str cov d) (witK'7ₙ π F str cov d) :=
  fun q q' s s' h hs' ↦ portWitness_live_k' k'Wit_hitBad7 F q q' s s' h hs'

section fresh

open scoped Classical

variable {N : ℕ} {εh εk εk' : ℝ≥0∞}
  (hε : ∀ W m, PortBound (slice (shadow7ₙ (M := M) π F str cov d) W m) (N + 1) εh εk εk')

include hε

/-- **The `h` port of the joint event**, rate `6 εh`. -/
theorem scalarFreshAt_shadow7ₙ_h (hεtop : εh ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) hRead
      (· ∈ shadow7ₙ (M := M) π F str cov d) (fun s ↦ dbGrade s.1) N (6 * εh.toReal) :=
  scalarFreshAt_hRead _ (fun W m ↦ upClosed_slice_shadow7ₙ W m) hε hεtop

/-- **The `k` port of the joint event**, rate `6 εk`. -/
theorem scalarFreshAt_shadow7ₙ_k (hεtop : εk ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) kRead
      (· ∈ shadow7ₙ (M := M) π F str cov d) (fun s ↦ dbGrade s.1) N (6 * εk.toReal) :=
  scalarFreshAt_kRead _ (fun W m ↦ upClosed_slice_shadow7ₙ W m) hε hεtop

/-- **The `k'` port of the joint event**, rate `6 εk'`. -/
theorem scalarFreshAt_shadow7ₙ_k' (hεtop : εk' ≠ ⊤) :
    ScalarFreshAt (compressReg KeccakRate KeccakCapacity M) k'Read
      (· ∈ shadow7ₙ (M := M) π F str cov d) (fun s ↦ dbGrade s.1) N (6 * εk'.toReal) :=
  scalarFreshAt_k'Read _ (fun W m ↦ upClosed_slice_shadow7ₙ W m) hε hεtop

end fresh

/-- **The combined rate of the three ports** fits `price6ₙ d`: the `h` rate `6 (u + topPrice d)`
plus `112` times each capacity rate `6 c(T)`, given `224 c(T) ≤ 2^-168`. -/
theorem portRates_le_price6ₙ {T : ℕ} (h224 : 224 * capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹) :
    6 * (shortHₙ d).toReal + 112 * (6 * (capFrac T).toReal) + 112 * (6 * (capFrac T).toReal) ≤
      (price6ₙ d).toReal := by
  have hH := shortHₙ_ne_top d
  have hC := capFrac_ne_top T
  have hle : 6 * (shortHₙ d + 224 * capFrac T) ≤ price6ₙ d := by
    rw [price6ₙ_eq]
    exact mul_le_mul' le_rfl (add_le_add le_rfl h224)
  have e : (6 * (shortHₙ d + 224 * capFrac T)).toReal =
      6 * (shortHₙ d).toReal + 112 * (6 * (capFrac T).toReal) + 112 * (6 * (capFrac T).toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hH (ENNReal.mul_ne_top (by simp) hC),
      ENNReal.toReal_mul]
    norm_num
    ring
  rw [← e]
  exact ENNReal.toReal_mono (price6ₙ_ne_top d) hle

section bare

open scoped Classical

variable {P : ℕ}

/-- **The parallel fresh step at the joint short event (§5.3).** For a frozen register `F` of at
most `NF` rows per table, unique owners, a width-`P` sublayer with any ports `b`, from any input
supported on live grades `≤ n'` with `NF + C + 2 ≤ 2^158`: the output is supported on grades
`≤ n' + P`, and for a positive semidefinite input

`√mass_B(σ) ≤ √mass_B(ρ) + √(P · price6ₙ d · tr ρ)`, `B = shadow7ₙ π F str cov d`.

The `h` group is charged `6 (u + topPrice d)` through its cell locality and the one-fiber count;
the `k`, `k'` groups `6 c(NF + n' + P + 1)` each through the 28-key witness and the rotation,
absorbed in `2^-168`. -/
theorem bareRule_shadow7ₙ_of (hπ : PermGood π 18) (hS : SparseLines π) (hO : OwnerUnique str cov)
    {NF C : ℕ} (hF : dbGrade F ≤ NF) (hC : NF + C + 2 ≤ 2 ^ 158) :
    BareRule (M := M) P C (shadow7ₙ (M := M) π F str cov d) (price6ₙ d) := by
  intro b n' hn ρ hρg
  have hg : ∀ p, GrowsBy (fun x : (Round.Addr KeccakRate KeccakCapacity p ×
      Round.Resp KeccakRate KeccakCapacity p) × HwReg KeccakRate KeccakCapacity M ↦
        dbGrade x.2.1) 1 (hwPort (Round.read2 p)) := by
    intro p
    cases p
    · exact growsBy_hRead (X := KeccakRate) (Z := KeccakCapacity) (M := M)
    · exact growsBy_kRead (X := KeccakRate) (Z := KeccakCapacity) (M := M)
    · exact growsBy_k'Read (X := KeccakRate) (Z := KeccakCapacity) (M := M)
  refine ⟨querySupportedOn_hwPort_layerRead b Round.read2 (fun s ↦ dbGrade s.1) hg hρg,
    fun hρ ↦ ?_⟩
  have hT : NF + (n' + P + 1) + 1 ≤ 2 ^ 158 := by omega
  have hε := fun W m ↦ portBound_slice_shadow7ₙ (M := M) (π := π) (F := F) (str := str)
    (cov := cov) (d := d) hπ hS hO hF (n' + P + 1) W m
  have h := rpow_potential_hwPort_layerRead_le b Round.read2 (shadow7ₙ (M := M) π F str cov d)
    (fun s ↦ dbGrade s.1) n' hg keccakCapacity_add_self (badH7ₙ π F str cov d)
    mem_shadow7ₙ_iff_badH7ₙ cellLocal_badH7ₙ (by positivity) (by positivity) (by positivity)
    (portRates_le_price6ₙ (mul_capFrac_le_wide hT))
    (scalarFreshAt_shadow7ₙ_h hε (shortHₙ_ne_top d))
    (scalarFreshAt_shadow7ₙ_k hε (capFrac_ne_top _))
    (scalarFreshAt_shadow7ₙ_k' hε (capFrac_ne_top _))
    portWitness_shadow7ₙ_k card_witK7ₙ_le portWitness_shadow7ₙ_k' card_witK'7ₙ_le hρ hρg
  rwa [ENNReal.ofReal_toReal (price6ₙ_ne_top d)] at h

/-- **The parallel fresh step at the account ceiling**: a frozen register of at most `2^119` rows
per table (the whole forest of `n ≤ 2^40` users), live grades up to `2^157`. -/
theorem bareRule_shadow7ₙ (hπ : PermGood π 18) (hS : SparseLines π) (hO : OwnerUnique str cov)
    (hF : dbGrade F ≤ 2 ^ 119) :
    BareRule (M := M) P (2 ^ 157) (shadow7ₙ (M := M) π F str cov d) (price6ₙ d) :=
  bareRule_shadow7ₙ_of hπ hS hO hF (by norm_num)

end bare

end Operators

/-! ## The instance at actual words -/

section World

open Spec Private StaticWave leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round)

variable {M : Type} [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
  {P : ℕ}

open scoped Classical in
/-- **The parallel fresh step at `B7`** of `n` users with distinct words, for every selection,
signed and disclosure vector: one rate `price6ₙ d` for the whole layer, never `n` scalar rates. -/
theorem bareRule_bad7ₙ (hA : Function.Injective A) (hπ : PermGood π 18) (hS : SparseLines π)
    {F : Hw QuantumBridge.X QuantumBridge.Z} (hF : dbGrade F ≤ 2 ^ 119)
    (sel : Fin n → @Qrom.Assembly.SelMem p.params)
    (signed : Fin n → Message → @Randomness p.params → Prop)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    letI := p.params
    BareRule (X := QuantumBridge.X) (Z := QuantumBridge.Z) (M := M) P (2 ^ 157)
      (bad7ₙ (M := M) π p A T y F sel signed d) (price6ₙ d) :=
  letI := p.params
  bareRule_shadow7ₙ hπ hS (ownerUnique_strAt_covAt p A T y hA sel signed) hF

end World

end leanSphincs.QuantumGame.Multi.Qrpm

end
