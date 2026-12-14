module

public import Proof.MultiUser.Cover.MomentBound
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Certificates for the largest covered fraction

`momentBound` has free parameters, and the moments of a few-time signature are costly to
evaluate and enter many bounds. So the moments are read from a table of rounded values, and a
bound on `coverMax` at given sizes is two facts, both of which the kernel checks by evaluation:

* `TableAbove`: the table lies above the moments. Once per few-time signature.
* `Certificate`: `momentBound` at a chosen tuning is at most the claimed value. Once per height
  of the key, kept height, number of users and number of signatures.

`coverMax_le_of_certificate` puts the two together. Nothing here depends on the sizes: a new
parameter set is a new table or a new certificate, and no new proof. `Cover/Search.lean` finds
the tuning and the value of a certificate.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Cover

/-! ## Tables of moments -/

/-- The entry for level `ℓ` and moment `j` of a table: row `ℓ` holds for `j = 1, 2, …` a pair
`(m, e)` that stands for `m / 2^e`. Outside the table the value is `1`. -/
def tableMoment (table : List (List (ℕ × ℕ))) (ℓ j : ℕ) : ℚ :=
  match (table.getD ℓ []).getD (j - 1) (1, 0) with
  | (m, e) => m / 2 ^ e

/-- A pair `(m, e)` with `q ≤ m / 2^e` and `m` of about 48 bits, for `0 ≤ q`. -/
def roundUp (q : ℚ) : ℕ × ℕ :=
  let e := 48 + q.den.log2 - q.num.natAbs.log2
  ((q.num.natAbs * 2 ^ e + q.den - 1) / q.den, e)

/-- The table of the moments `m ℓ j` for `ℓ ≤ L` and `1 ≤ j ≤ P`, rounded up. No proof uses this
function: the compiler evaluates it to write a table (`Parameters/Fors17x10.lean`), and the
kernel compares what it wrote with the moments. -/
def roundedTable (m : ℕ → ℕ → ℚ) (L P : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range (L + 1)).map fun ℓ => (List.range P).map fun j => roundUp (m ℓ (j + 1))

/-- The table lies above the moments `m` at every entry that it holds. -/
def TableAbove (m : ℕ → ℕ → ℚ) (table : List (List (ℕ × ℕ))) : Prop :=
  ∀ ℓ < table.length, ∀ j < (table.getD ℓ []).length,
    m ℓ (j + 1) ≤ tableMoment table ℓ (j + 1)

instance (m : ℕ → ℕ → ℚ) (table : List (List (ℕ × ℕ))) : Decidable (TableAbove m table) :=
  inferInstanceAs (Decidable (∀ ℓ < table.length, ∀ j < (table.getD ℓ []).length,
    m ℓ (j + 1) ≤ tableMoment table ℓ (j + 1)))

/-- Where the table holds no entry, its value is `1`. -/
theorem tableMoment_eq_one (table : List (List (ℕ × ℕ))) {ℓ j : ℕ}
    (hout : ¬ (ℓ < table.length ∧ j < (table.getD ℓ []).length)) :
    tableMoment table ℓ (j + 1) = 1 := by
  have hentry : (table.getD ℓ []).getD j (1, 0) = (1, 0) := by
    by_cases hℓ : ℓ < table.length
    · exact List.getD_eq_default _ _ (by
        have := fun hj => hout ⟨hℓ, hj⟩
        omega)
    · have hrow : table.getD ℓ [] = [] := List.getD_eq_default _ _ (by omega)
      rw [hrow]
      rfl
  unfold tableMoment
  rw [Nat.add_sub_cancel, hentry]
  norm_num

/-! ## Certificates -/

/-- The free parameters of `momentBound`: the threshold `θ`, the slope `σ`, the last level `L`
that is evaluated, and the orders `pb` and `pt` of the moments that bound the bulk and the
excess. Every choice gives a bound; `Cover/Search.lean` looks for a good one. -/
structure Tuning where
  θ : ℚ
  σ : ℕ
  L : ℕ
  pb : ℕ := 4
  pt : ℕ := 8

/-- With the moments of `table`, the largest covered fraction among `2^ν` users is at most `q`:
on a key of height `h` that keeps `2^b` instances and signs `r` times, `momentBound` at the
tuning `t` is at most `q`. -/
def Certificate (table : List (List (ℕ × ℕ))) (h b ν r : ℕ) (t : Tuning) (q : ℚ) : Prop :=
  0 < t.θ ∧ 0 < t.σ ∧ r < (t.L + 2) * 2 ^ b ∧
    momentBound (tableMoment table) h b ν r t.θ t.σ t.pb t.pt t.L ≤ q

instance (table : List (List (ℕ × ℕ))) (h b ν r : ℕ) (t : Tuning) (q : ℚ) :
    Decidable (Certificate table h b ν r t q) :=
  inferInstanceAs (Decidable (0 < t.θ ∧ 0 < t.σ ∧ r < (t.L + 2) * 2 ^ b ∧
    momentBound (tableMoment table) h b ν r t.θ t.σ t.pb t.pt t.L ≤ q))

variable {S : Type} [Fintype S]

/-- **From a table and a certificate to the largest covered fraction.** The moments of a
covered fraction are at most `1`, which is the value of the table where it holds no entry. -/
theorem coverMax_le_of_certificate [Nonempty S] (covers : List S → S → Prop)
    (hmono : ∀ L L' s, L ⊆ L' → covers L s → covers L' s) (m : ℕ → ℕ → ℚ)
    (hm : ∀ ℓ j, selectionMean ℓ (fun O => instanceFraction covers O ^ j) ≤ (m ℓ j : ℝ))
    {table : List (List (ℕ × ℕ))} (htable : TableAbove m table) {h b ν r : ℕ} {t : Tuning}
    {q : ℚ} (hc : Certificate table h b ν r t q) :
    coverMax covers h b (2 ^ ν) r ≤ ENNReal.ofReal (q : ℝ) := by
  obtain ⟨hθ, hσ, hx, hq⟩ := hc
  refine (coverMax_le_momentBound covers hmono (tableMoment table) h b ν r t.θ t.σ t.pb t.pt t.L
    hθ hσ hx fun ℓ _ j hj1 _ => ?_).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hq))
  obtain ⟨j, rfl⟩ : ∃ j' : ℕ, j = j' + 1 := ⟨j - 1, by omega⟩
  by_cases hin : ℓ < table.length ∧ j < (table.getD ℓ []).length
  · have hle : ((m ℓ (j + 1) : ℚ) : ℝ) ≤ ((tableMoment table ℓ (j + 1) : ℚ) : ℝ) := by
      exact_mod_cast htable ℓ hin.1 j hin.2
    exact (hm ℓ (j + 1)).trans hle
  · rw [tableMoment_eq_one table hin, Rat.cast_one]
    exact mean_le_of_le fun _ =>
      pow_le_one₀ (instanceFraction_nonneg _ _) (instanceFraction_le_one _ _)

end leanSphincs.MultiUser.Cover

end
