module

public import Proof.Qrpm.Assembly.BookGuard

@[expose] public section

/-!
# The guards of the book's scans at the enlarged room

The parallel book keeps the actual grade below the union ceiling `2^156`. The guards of
`Book.G₁`, `Book.G₂` exclude the occupied rows together with the fixed sites: at most `2^76`
frozen rows, `2^50` static trial cells and `2^38` history cells, `2^76 + 2^50 + 2^38 ≤ 2^77`
(`Book.card_guardX`, `Book.card_guardZ`), so with the `2^76` occupied frozen rows at most `2^157`
excluded cells per set (`rates_union_le`, `caps_union_le`). `Thin π` gives at most four preimages
per excluded rate and translation one per excluded capacity, hence both miss fractions are at most
`4 · 2^157 / 2^512 ≤ 2^-352`:

* `guardFee`: the per-read miss allowance `2^-352`, replacing the scalar `2^-400`.
* `misses`: the guards miss at most `guardFee` per read on every window, at grade `≤ 2^156`
  (`Book.misses_at`).
* `root_guardFee`, `guards_small`: `√guardFee = 2^-176`, so the two guards of a call cost
  `2 · 2^-176` in amplitude.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Book Paths Core Spec
  Private Stopped StaticWave GraphSigner QuantumBridge Security Live Trial _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal

/-- **The guard miss allowance** at the enlarged room. -/
noncomputable def guardFee : ℝ≥0∞ := ((2 : ℝ≥0∞)^352)⁻¹

/-- The fixed and live exclusions fit `2^157` at the union ceiling. -/
theorem sites_le {G : ℕ} (hG : G ≤ 2^156) : G + 2^76 + 2^77 ≤ 2^157 := by
  omega

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- **The excluded rates**: at grade `≤ 2^156` the occupied rates and the `k'` sites of any
history number at most `2^157`. -/
theorem rates_union_le (h : Hist) (s : Live.State X Z S M)
    (hs : letI := p.params; GraphRuntime.Staged.Pruning.grade π (material p P T) y f s ≤ 2^156) :
    (Live.rates s ∪ guardX π p P T y f t h).card ≤ 2^157 :=
  (Finset.card_union_le _ _).trans ((Nat.add_le_add
    (Room.occupancy_le p (material p P T) π y f s le_rfl hs).1
    (card_guardX π p P T y f t h)).trans (sites_le le_rfl))

/-- **The excluded capacities**: at grade `≤ 2^156` the occupied capacities and the `h` sites of
any history number at most `2^157`. -/
theorem caps_union_le (h : Hist) (s : Live.State X Z S M)
    (hs : letI := p.params; GraphRuntime.Staged.Pruning.grade π (material p P T) y f s ≤ 2^156) :
    (Live.caps s ∪ guardZ π p P T y f t h).card ≤ 2^157 :=
  (Finset.card_union_le _ _).trans ((Nat.add_le_add
    (Room.occupancy_le p (material p P T) π y f s le_rfl hs).2
    (card_guardZ π p P T y f t h)).trans (sites_le le_rfl))

/-- **The guards miss at most `2^-352` per read** on every window of digest inputs, from
`Thin π` and grade at most `2^156`. -/
theorem misses (m₀ : Finset S × M) {A : QReg} (inp : Base → GraphSigner.Input) (ht : Thin π)
    {Tg : ℕ} (hTg : Tg ≤ 2^156) (bs : List Base) :
    Trial.Misses (A := A) m₀ π (G₁ π p P T y f t) (G₂ π p P T y f t) inp p (material p P T) y f
      Tg bs guardFee guardFee :=
  misses_at π p P T y f t (2^156) 352
    (Room.fits (j := 159) (by norm_num) (by norm_num)) m₀ inp ht hTg bs

theorem root_guardFee : guardFee ^ (2⁻¹ : ℝ) = ((2 : ℝ≥0∞)^176)⁻¹ :=
  Curves.root_inv_pow' 176 352 rfl

/-- The two guards of a call cost `2 · 2^-176` in amplitude. -/
theorem guards_small : guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ) = 2 * ((2 : ℝ≥0∞)^176)⁻¹ := by
  rw [root_guardFee, two_mul]

end leanSphincs.QuantumGame.Parallel.Qrpm
