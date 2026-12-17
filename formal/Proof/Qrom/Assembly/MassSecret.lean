module

public import Proof.Qrom.Assembly.Mass
public import Proof.Qrom.Bytes

@[expose] public section

/-!
# Sealed sources: 20 secret bytes of a private stream

A sealed structural cell (a chain start, a FORS leaf) carries 20 bytes of a private expansion stream
(`Private.Stream`, 20,480 bytes per slot) in full. As a hidden coordinate of the graded hybrid, the
stream is then fixed by the cell on those 20 bytes only: at most `2^(8 (n - 20))` of the `2^(8 n)`
streams (`card_slice_le`), a fraction `2^-160 = hiddenRate` (`frac_slice_le`,
`frac_streamSlice_le`), the same rate as a structural dependency (`frac_carry20_le`). With
`oneSources` a sealed position reads its stream coordinate, an unsealed one its dependencies, and
every hidden cell costs one source.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrom.Mass

/-- The `j`-th byte position outside the slice `[o, o + k)` of `n` bytes. -/
def skipIdx (o k : ℕ) {n : ℕ} (h : o + k ≤ n) (j : Fin (n - k)) : Fin n :=
  if j.val < o then ⟨j.val, by omega⟩ else ⟨j.val + k, by omega⟩

/-- **Streams with a fixed slice**: at most `2^(8 (n - k))` byte vectors of length `n` have the
bytes `w` at positions `[o, o + k)`. -/
theorem card_slice_le {n : ℕ} (o k : ℕ) (h : o + k ≤ n) (w : List UInt8) :
    (Finset.univ.filter fun x : Vector UInt8 n ↦ (x.toList.drop o).take k = w).card ≤
      2 ^ (8 * (n - k)) := by
  rw [← Fintype.card_subtype]
  refine (Fintype.card_le_of_injective
    (fun x (j : Fin (n - k)) ↦ x.1[(skipIdx o k h j).val]'(skipIdx o k h j).isLt) ?_).trans
    (by rw [Fintype.card_fun, Fintype.card_fin, card_byte, ← pow_mul])
  rintro ⟨x, hx⟩ ⟨y, hy⟩ he
  apply Subtype.ext
  have hs : (x.toList.drop o).take k = (y.toList.drop o).take k := hx.trans hy.symm
  refine Vector.ext fun i hi ↦ ?_
  by_cases h1 : i < o
  · have := congrFun he ⟨i, by omega⟩
    simpa [skipIdx, h1] using this
  · by_cases h2 : i < o + k
    · have := congrArg (fun l ↦ l[i - o]?) hs
      have h3 : i - o < k := by omega
      have h4 : o + (i - o) = i := by omega
      simp only [List.getElem?_take, List.getElem?_drop, h3, h4] at this
      simpa [hi] using this
    · have := congrFun he ⟨i - k, by omega⟩
      simp only [skipIdx, show ¬ (i - k < o) by omega, ↓reduceIte] at this
      simpa [show i - k + k = i by omega] using this

/-- The streams with the 20 bytes `w` at offset `o`. -/
def sliceSet (n o : ℕ) (w : List UInt8) : Finset (Vector UInt8 n) :=
  Finset.univ.filter fun x ↦ (x.toList.drop o).take 20 = w

theorem mem_sliceSet {n o : ℕ} {w : List UInt8} {x : Vector UInt8 n} :
    x ∈ sliceSet n o w ↔ (x.toList.drop o).take 20 = w := by
  simp [sliceSet]

/-- **A sealed source costs `2^-160`**: 20 bytes carried in full. -/
theorem frac_slice_le {n o : ℕ} (h : o + 20 ≤ n) (w : List UInt8) :
    ((sliceSet n o w).card : ℝ≥0∞) * (Fintype.card (Vector UInt8 n) : ℝ≥0∞)⁻¹ ≤ hiddenRate := by
  have hc : ((sliceSet n o w).card : ℝ≥0∞) ≤ 2 ^ (8 * (n - 20)) := by
    exact_mod_cast card_slice_le o 20 h w
  have hn : (Fintype.card (Vector UInt8 n) : ℝ≥0∞) = 2 ^ (8 * (n - 20)) * 2 ^ 160 := by
    rw [card_bytes, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1
    omega
  rw [hn, hiddenRate, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  calc ((sliceSet n o w).card : ℝ≥0∞) * (2 ^ (8 * (n - 20)) : ℝ≥0∞)⁻¹ * (2 ^ 160 : ℝ≥0∞)⁻¹
      ≤ 2 ^ (8 * (n - 20)) * (2 ^ (8 * (n - 20)) : ℝ≥0∞)⁻¹ * (2 ^ 160 : ℝ≥0∞)⁻¹ := by gcongr
    _ = (2 ^ 160 : ℝ≥0∞)⁻¹ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **A secret of a private expansion stream** (20,480 bytes) costs `2^-160` per call. -/
theorem frac_streamSlice_le {o : ℕ} (h : o + 20 ≤ 20480) (w : List UInt8) :
    ((sliceSet 20480 o w).card : ℝ≥0∞) * (Fintype.card Private.Stream : ℝ≥0∞)⁻¹ ≤ hiddenRate :=
  frac_slice_le h w

end leanSphincs.QuantumGame.Qrom.Mass

end
