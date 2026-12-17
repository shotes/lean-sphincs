module

public import Proof.Quantum.Windows.Cutoff
public import Proof.Quantum.Windows.Numerics
public import Proof.Spec.LiftSpec
public import Proof.Quantum.Layout.Block

@[expose] public section

/-!
# The randomizer cutoff in the random-permutation model

A 120-byte `H_msg` input is one padded block: Keccak-256 over `σ` absorbs it into the zero state
(capacity zero) and reads the digest off `σ` of that state (`hashesOf_keccak256_one_block`). The
absorbed states of distinct inputs are distinct (`encInj_firstInput`). Exactly `1023/1024` of all
states miss (`card_missStates`), so sampling `L` outputs of a uniform permutation **without
replacement** misses throughout with probability at most `(1023/1024)^L`.

For a fixed public pair: `Pr[¬ WindowHit] ≤ 2^480 (1023/1024)^(2^20) < 2^-960`
(`qrpm_window_cutoff`); over all roots, `< 2^-800` (`qrpm_window_cutoff_rootUnion`), which also
bounds any root computed from the permutation (`qrpm_window_cutoff_rootOf`).
-/

open scoped ENNReal

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec leanSphincs.Keccak leanSphincs.Model

/-- The digest bytes that Keccak-256 reads off the output state. -/
def digestOfState (s : KeccakState) : Bytes := digestBytes #v[lane s 0, lane s 1, lane s 2, lane s 3]

/-- One padded block: one call of `σ`. -/
theorem hashesOf_keccak256_one_block (σ : Equiv.Perm KeccakState) (x : Bytes)
    (hx : x.length < 136) :
    (hashesOf σ).keccak256 x = digestOfState (σ (Layout.firstInput padFirst x)) := by
  have h0 : x.length / rate = 0 := Nat.div_eq_of_lt hx
  simp only [hashesOf, keccak256With, h0]
  rw [Layout.firstInput, Layout.firstBlock_of_lt hx]
  rfl

/-- Distinct one-block inputs give distinct absorbed states. -/
theorem encInj_firstInput : EncInj (Layout.firstInput padFirst) := fun _ _ hx hy h ↦
  (Layout.firstBlock_inj_of_lt (by decide : padFirst ≠ 0) (by decide : padFirst ≠ 0) (by omega)
    (by omega) (Layout.firstInput_inj.mp h)).1

theorem reads_hashesOf :
    Reads hashesOf (fun σ s ↦ σ s) (Layout.firstInput padFirst) digestOfState :=
  fun σ x hx ↦ hashesOf_keccak256_one_block σ x (by omega)

/-! ### Exactly `1023/1024` of the states miss -/

theorem length_digestOfState (s : KeccakState) : (digestOfState s).length = 32 := by
  simp [digestOfState, digestBytes, Lanes.wordBytes_len]

theorem getD_digestOfState (s : KeccakState) (j : ℕ) (hj : j < 32) :
    (digestOfState s).getD j 0 = (Lanes.KState.toRpm s).1.1[j] := by
  rw [Lanes.toRpm_fst_fst s j (by omega)]
  show (Lanes.lanesBytes [lane s 0, lane s 1, lane s 2, lane s 3]).getD j 0 = _
  rw [Lanes.getD_lanesBytes _ j (by simp; omega)]
  rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3) with h | h | h | h <;>
    simp [h, Lanes.lane_eq_getElem]

/-- A state misses exactly when the first 136 bytes of its byte form miss. -/
theorem lands_digestOfState_iff (s : KeccakState) :
    Lands 10 (digestOfState s) ↔ Lands 10 (Lanes.stateEquiv s).1.1.toList := by
  rw [Lanes.stateEquiv_apply, lands_ten_iff _ (by rw [length_digestOfState]; norm_num),
    lands_ten_iff _ (by simp),
    getD_digestOfState s 22 (by norm_num), getD_digestOfState s 23 (by norm_num),
    getD_digestOfState s 24 (by norm_num)]
  simp [List.getD_eq_getElem?_getD]

/-- Counting through an equivalence with a product, the condition on the first factor. Stated
symbolically: every concrete count is an argument. -/
theorem card_filter_prod {S A B C : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype C]
    (e : S ≃ (A × B) × C) (q : S → Prop) (p : A → Prop) [DecidablePred q] [DecidablePred p]
    (hq : ∀ s, q s ↔ p (e s).1.1) {a b c : ℕ} (ha : Fintype.card {x // p x} = a)
    (hb : Fintype.card B = b) (hc : Fintype.card C = c) :
    (Finset.univ.filter q).card = a * b * c := by
  let f : {x : (A × B) × C // p x.1.1} ≃ ({x // p x} × B) × C :=
    { toFun := fun x ↦ ((⟨x.1.1.1, x.2⟩, x.1.1.2), x.1.2)
      invFun := fun y ↦ ⟨((y.1.1.1, y.1.2), y.2), y.1.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr ((Equiv.subtypeEquiv e hq).trans f),
    Fintype.card_prod, Fintype.card_prod, ha, hb, hc]

/-- The states whose digest misses. -/
def missStates : Finset KeccakState := Finset.univ.filter fun s ↦ ¬ Lands 10 (digestOfState s)

theorem card_missStates_raw : missStates.card = 1023 * 2 ^ 1078 * 256 ^ 0 * 256 ^ 64 :=
  card_filter_prod Lanes.stateEquiv (fun s ↦ ¬ Lands 10 (digestOfState s))
    (fun a ↦ ¬ Lands 10 a.toList) (fun s ↦ not_congr (lands_digestOfState_iff s)) card_miss_rate
    (card_vector_uInt8 0) (card_vector_uInt8 64)

theorem card_missStates : missStates.card = 1023 * 2 ^ 1590 := by
  rw [card_missStates_raw, pow_zero, mul_one, mul_assoc, show (256 : ℕ) = 2 ^ 8 from rfl,
    ← pow_mul, ← pow_add]

theorem card_keccakState : Fintype.card KeccakState = 2 ^ 1600 :=
  (Fintype.card_congr Lanes.stateEquiv).trans Transfer.card_kState

theorem missStates_ratio :
    ((missStates.card : ℝ≥0∞) / Fintype.card KeccakState) = 1023 / 1024 := by
  rw [card_missStates, card_keccakState, show 1600 = 10 + 1590 from rfl, pow_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right (c := (2 : ℝ≥0∞) ^ 1590) _ _ (by simp) (by simp)]
  norm_num

theorem covers_missStates : Covers digestOfState missStates := fun y hy ↦ by
  simpa [missStates] using hy

/-! ### The cutoff -/

/-- Any `L ≤ 2^160`: `Pr[¬ WindowHit] ≤ 2^480 (1023/1024)^L` for a fixed public pair. -/
theorem qrpm_window_le (L : ℕ) (hL : L ≤ 2 ^ (8 * N)) {P root : Bytes} (hP : P.length = N)
    (hroot : root.length = N) :
    Pr{let σ ← uniformPermutation}[¬ WindowHit (hashesOf σ) P root 10 L] ≤
      2 ^ 480 * ((1023 : ℝ≥0∞) / 1024) ^ L := by
  let := SampleableType.ofFintype (Equiv.Perm KeccakState)
  rw [← missStates_ratio]
  exact prob_not_windowHit_le ($ᵗ Equiv.Perm KeccakState) reads_hashesOf encInj_firstInput
    covers_missStates (perm_rho missStates L) hL hP hroot

/-- Any `L ≤ 2^160`, all roots: `Pr[∃ root, ¬ WindowHit] ≤ 2^640 (1023/1024)^L`. -/
theorem qrpm_window_rootUnion_le (L : ℕ) (hL : L ≤ 2 ^ (8 * N)) {P : Bytes} (hP : P.length = N) :
    Pr{let σ ← uniformPermutation}[∃ root : Bytes, root.length = N ∧
      ¬ WindowHit (hashesOf σ) P root 10 L] ≤ 2 ^ 640 * ((1023 : ℝ≥0∞) / 1024) ^ L := by
  let := SampleableType.ofFintype (Equiv.Perm KeccakState)
  rw [← missStates_ratio]
  exact prob_exists_root_not_windowHit_le ($ᵗ Equiv.Perm KeccakState) reads_hashesOf
    encInj_firstInput covers_missStates (perm_rho missStates L) hL hP

/-- **Fixed-pair cutoff (QRPM).** For a fixed public pair, some message and some start miss
throughout `2^20` consecutive randomizers with probability below `2^-960`. -/
theorem qrpm_window_cutoff {P root : Bytes} (hP : P.length = N) (hroot : root.length = N) :
    Pr{let σ ← uniformPermutation}[¬ WindowHit (hashesOf σ) P root 10 (2 ^ 20)] < (2 ^ 960)⁻¹ :=
  (qrpm_window_le _ window_le hP hroot).trans_lt fixedPair_numeric

/-- **Root-union cutoff (QRPM).** Some root has a missed window with probability below
`2^-800`. -/
theorem qrpm_window_cutoff_rootUnion {P : Bytes} (hP : P.length = N) :
    Pr{let σ ← uniformPermutation}[∃ root : Bytes, root.length = N ∧
      ¬ WindowHit (hashesOf σ) P root 10 (2 ^ 20)] < (2 ^ 800)⁻¹ :=
  (qrpm_window_rootUnion_le _ window_le hP).trans_lt rootUnion_numeric

/-- A root computed from the permutation itself: below `2^-800`, with no independence assumption. -/
theorem qrpm_window_cutoff_rootOf {P : Bytes} (hP : P.length = N)
    (rootOf : Equiv.Perm KeccakState → Bytes) (hroot : ∀ σ, (rootOf σ).length = N) :
    Pr{let σ ← uniformPermutation}[¬ WindowHit (hashesOf σ) P (rootOf σ) 10 (2 ^ 20)] <
      (2 ^ 800)⁻¹ :=
  (lt_of_le_of_lt (prEvent_mono _ _ _ fun σ hσ ↦ ⟨rootOf σ, hroot σ, hσ⟩)
    (qrpm_window_cutoff_rootUnion hP))

end leanSphincs.Quantum.Windows
