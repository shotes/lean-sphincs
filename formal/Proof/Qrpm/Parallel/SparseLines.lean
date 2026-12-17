module

public import Proof.Qrpm.Parallel.SparseTail
public import Proof.Quantum.Sponge.Keccak
public import Proof.Quantum.Games.Compare

@[expose] public section

/-!
# A uniform permutation has sparse lines, unconditionally

`SparseLines π` (in `SparseDef`) asks that for every ordered pair of lines `x, x'` at most `8192`
capacity pairs `(a, b)` have distinct points `(x, a) ≠ (x', b)` with images of equal rate. This file
bounds the probability that a uniform permutation is `PermGood π 18` but not `SparseLines π`.

1. **Graph step** (`SparseGreedy.exists_lineSep`): under `PermGood π G` each domain point lies on
   at most `2 G` hits of a line pair, so a hit shares a point with at most `4 G` hits. More than
   `4 G k` hits contain `k` hits with `2 k` distinct domain points.
2. **Exposure** (`SparseTail.card_forall_line_le`): for fixed lines and a fixed separated family of
   `k` capacity pairs, a uniform permutation matches all rates with probability at most
   `(|Z| / (N - 2 k)) ^ k`, from the swap argument of `Sponge.PermTail`. This step does not
   condition on `PermGood`.
3. **Union** (`card_permGood_lineHits_le`): over the `|X|²` ordered line pairs and the at most
   `|Z|^(2 k)` families of `k` capacity pairs.

At Keccak sizes (`|X| = 2^1088`, `|Z| = 2^512`, `G = 18`, `k = 64`, `4 · 18 · 64 ≤ 8192`) each
pair matches with probability at most `2^512 / (2^1600 - 128) ≤ 2^-1087`, and the union is
`2^2176 · 2^(512·128) · 2^(-1087·64) = 2^-1856` (`prob_permGood_not_sparseLines_keccak`,
`avg_permGood_not_sparseLines`).
-/

namespace Quantum.Sponge.Short

open Finset

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- **Union bound**: for `4 G k ≤ n` and `2 k < N`, the permutations that are `PermGood π G` and
have more than `n` hits on some ordered line pair number at most
`N! |X|² |Z|^(2 k) (|Z| / (N - 2 k)) ^ k`. -/
theorem card_permGood_lineHits_le {G n k : ℕ} (hn : 4 * G * k ≤ n)
    (hk : 2 * k < Fintype.card X * Fintype.card Z) :
    (#(univ.filter fun π : Equiv.Perm (X × Z) ↦
        PermGood π G ∧ ∃ x x' : X, n < #(lineHits π x x')) : ℝ) ≤
      Fintype.card (Equiv.Perm (X × Z)) * ((Fintype.card X : ℝ) ^ 2 *
        (Fintype.card Z : ℝ) ^ (2 * k) *
          ((Fintype.card Z : ℝ) / (Fintype.card X * Fintype.card Z - 2 * k)) ^ k) := by
  classical
  set P : X × X → Finset (Finset (Z × Z)) := fun p ↦
    ((univ : Finset (Z × Z)).powersetCard k).filter (LineSep p.1 p.2) with hP
  set Ev : X × X → Finset (Z × Z) → Finset (Equiv.Perm (X × Z)) := fun p M ↦
    univ.filter fun π ↦ ∀ e ∈ M, (π (p.1, e.1)).1 = (π (p.2, e.2)).1 with hEv
  set r : ℝ := ((Fintype.card Z : ℝ) / (Fintype.card X * Fintype.card Z - 2 * k)) ^ k
  set C : ℝ := ((Fintype.card (Equiv.Perm (X × Z)) : ℕ) : ℝ)
  have hr0 : 0 ≤ C * r := by
    have hpos : (0 : ℝ) < Fintype.card X * Fintype.card Z - 2 * k := by
      have : ((2 * k : ℕ) : ℝ) < ((Fintype.card X * Fintype.card Z : ℕ) : ℝ) := by
        exact_mod_cast hk
      push_cast at this
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le) _)
  have hsub : (univ.filter fun π : Equiv.Perm (X × Z) ↦
      PermGood π G ∧ ∃ x x' : X, n < #(lineHits π x x')) ⊆
        (univ : Finset (X × X)).biUnion fun p ↦ (P p).biUnion (Ev p) := by
    intro π hπ
    obtain ⟨hg, x, x', hlt⟩ := (mem_filter.1 hπ).2
    obtain ⟨M, hME, hMc, hsep⟩ := exists_lineSep π hg x x' (k := k) (by omega)
    simp only [hP, hEv, mem_biUnion, mem_univ, mem_filter, mem_powersetCard, subset_univ,
      true_and, Prod.exists]
    exact ⟨x, x', M, ⟨hMc, hsep⟩, fun e he ↦ (mem_lineHits.1 (hME he)).2⟩
  have hcount : #(univ.filter fun π : Equiv.Perm (X × Z) ↦
      PermGood π G ∧ ∃ x x' : X, n < #(lineHits π x x')) ≤
        ∑ p : X × X, ∑ M ∈ P p, #(Ev p M) :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
  have hPc : ∀ p, (#(P p) : ℝ) ≤ (Fintype.card Z : ℝ) ^ (2 * k) := by
    intro p
    have h : #(P p) ≤ Fintype.card Z ^ (2 * k) := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powersetCard, card_univ, Fintype.card_prod, pow_mul, sq]
      exact Nat.choose_le_pow _ _
    exact_mod_cast h
  calc (#(univ.filter fun π : Equiv.Perm (X × Z) ↦
        PermGood π G ∧ ∃ x x' : X, n < #(lineHits π x x')) : ℝ)
      ≤ ∑ p : X × X, ∑ M ∈ P p, (#(Ev p M) : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ p : X × X, ∑ _M ∈ P p, C * r := by
        refine sum_le_sum fun p _ ↦ sum_le_sum fun M hM ↦ ?_
        simp only [hP, mem_filter, mem_powersetCard] at hM
        obtain ⟨⟨-, hMc⟩, hsep⟩ := hM
        have h := card_forall_line_le p.1 p.2 M hsep (by rw [hMc]; exact hk)
        rw [hMc] at h
        exact h
    _ = ∑ p : X × X, (#(P p) : ℝ) * (C * r) := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ _p : X × X, (Fintype.card Z : ℝ) ^ (2 * k) * (C * r) :=
        sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hPc p) hr0
    _ = C * ((Fintype.card X : ℝ) ^ 2 * (Fintype.card Z : ℝ) ^ (2 * k) * r) := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

/-- **Sparse lines at Keccak sizes**: a uniform permutation of `X × Z` with `|X| = 2^1088`,
`|Z| = 2^512` is `PermGood π 18` but not `SparseLines π` with probability at most `2^-1856`. -/
theorem prob_permGood_not_sparseLines_keccak (hX : Fintype.card X = 2 ^ 1088)
    (hZ : Fintype.card Z = 2 ^ 512) :
    (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ PermGood π 18 ∧ ¬SparseLines π) : ℝ) /
        Fintype.card (Equiv.Perm (X × Z)) ≤ 1 / 2 ^ 1856 := by
  have hk : 2 * 64 < Fintype.card X * Fintype.card Z := by
    have key : ∀ m n : ℕ, 8 ≤ m → 2 * 64 < 2 ^ m * 2 ^ n := by
      intro m n hm
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h3 := Nat.mul_le_mul h2 h1
      have : 2 * 64 < 2 ^ 8 * 1 := by norm_num
      omega
    rw [hX, hZ]
    exact key 1088 512 (by norm_num)
  have h := card_permGood_lineHits_le (X := X) (Z := Z) (G := 18) (n := 8192) (k := 64)
    (by norm_num) hk
  have hsub : (univ.filter fun π : Equiv.Perm (X × Z) ↦ PermGood π 18 ∧ ¬SparseLines π) ⊆
      univ.filter fun π : Equiv.Perm (X × Z) ↦
        PermGood π 18 ∧ ∃ x x' : X, 8192 < #(lineHits π x x') := by
    intro π hπ
    obtain ⟨hg, hs⟩ := (mem_filter.1 hπ).2
    simp only [SparseLines, not_forall, not_le] at hs
    exact mem_filter.2 ⟨mem_univ _, hg, hs⟩
  have hC : (0 : ℝ) < Fintype.card (Equiv.Perm (X × Z)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hC]
  refine (Nat.cast_le.2 (card_le_card hsub)).trans (h.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hC.le
  rw [hX, hZ, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h128 : (2 : ℝ) * (64 : ℕ) ≤ 2 ^ 1599 := by
    calc (2 : ℝ) * (64 : ℕ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ 1599 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hN : (2 : ℝ) ^ 1088 * 2 ^ 512 = 2 ^ 1599 + 2 ^ 1599 := by
    rw [← pow_add, ← two_mul, ← pow_succ']
  have hr : (2 : ℝ) ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * (64 : ℕ)) ≤ 2 ^ 512 / 2 ^ 1599 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [hN]; exact le_sub_iff_add_le.2 (add_le_add_right h128 _))
  have hq : (2 : ℝ) ^ 512 / 2 ^ 1599 = (2 ^ 1087)⁻¹ := by
    rw [show 1599 = 512 + 1087 from rfl, pow_add, div_mul_cancel_left₀ (by positivity)]
  calc ((2 : ℝ) ^ 1088) ^ 2 * ((2 : ℝ) ^ 512) ^ (2 * 64) *
        ((2 : ℝ) ^ 512 / (2 ^ 1088 * 2 ^ 512 - 2 * (64 : ℕ))) ^ 64
      ≤ ((2 : ℝ) ^ 1088) ^ 2 * ((2 : ℝ) ^ 512) ^ (2 * 64) * ((2 ^ 1087)⁻¹) ^ 64 := by
        rw [← hq]
        gcongr
        refine div_nonneg (by positivity) ?_
        rw [hN]
        exact sub_nonneg.2 (h128.trans (le_add_of_nonneg_left (by positivity)))
    _ = 1 / 2 ^ 1856 := by
        have key : ∀ A B C : ℕ, (2 : ℝ) ^ A * 2 ^ B * (2 ^ (A + B + C))⁻¹ = 1 / 2 ^ C := by
          intro A B C
          rw [pow_add, pow_add, mul_inv, mul_inv]
          field_simp
        rw [inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show 1087 * 64 = (1088 * 2 + 512 * (2 * 64)) + 1856 from rfl]
        exact key _ _ _

open leanSphincs.QuantumGame in
/-- The average of a flag is the fraction of points where it holds. -/
theorem avg_flag_eq_card_div {T : Type} [Fintype T] (P : T → Prop) [DecidablePred P] :
    avg (fun t ↦ flag (P t)) = (#(univ.filter P) : ENNReal) / Fintype.card T := by
  rw [avg, ENNReal.div_eq_inv_mul, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : P t
  · simp [h]
  · simp [h]

open leanSphincs.QuantumGame in
/-- **Sparse lines, as an average** at Keccak sizes: `PermGood π 18 ∧ ¬SparseLines π` holds for
at most `2^-1856` of the permutations of `X × Z`. -/
theorem avg_permGood_not_sparseLines_of_card (hX : Fintype.card X = 2 ^ 1088)
    (hZ : Fintype.card Z = 2 ^ 512) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (PermGood π 18 ∧ ¬SparseLines π)) ≤
      ((2 : ENNReal) ^ 1856)⁻¹ := by
  rw [avg_flag_eq_card_div, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card _),
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  refine (ENNReal.ofReal_le_ofReal (prob_permGood_not_sparseLines_keccak hX hZ)).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

open leanSphincs.QuantumGame in
/-- **Sparse lines over the Keccak permutation**: `PermGood π 18 ∧ ¬SparseLines π` holds for at
most `2^-1856` of the permutations of `KeccakRate × KeccakCapacity`. -/
theorem avg_permGood_not_sparseLines :
    avg (fun π : Equiv.Perm (KeccakRate × KeccakCapacity) ↦
      flag (PermGood π 18 ∧ ¬SparseLines π)) ≤ ((2 : ENNReal) ^ 1856)⁻¹ :=
  avg_permGood_not_sparseLines_of_card card_keccakRate card_keccakCapacity

end Quantum.Sponge.Short

end
