module

public import Proof.Qrpm.Assembly.Single
public import Proof.Qrpm.Assembly.GraphSurrogate
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

/-!
# The fibre of one digest over the joint coordinates

`fiber a s` is the set of values of the joint coordinate `s` that carry the digest `a`: a
structural round whose first 20 output bytes are `a` (`fiber_round`), a 20-byte private word
whose bytes are those of `a` (`fiber_chunk`), and nothing for a key coordinate. Each weighs at most
`2^-160` of its coordinate (`fiber_rate`). The coordinates are finite through
`Qrom.Assembly.Coordinates.fintypeField` over `fintypeVal`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Private StaticWave QuantumBridge Qrpm.GraphTarget Qrpm.GraphSurrogate _root_.Quantum
  _root_.Quantum.Sponge
open scoped ENNReal Classical

variable [Params]

/-- The values of a joint coordinate carrying the digest `a`. -/
noncomputable def fiber (a : Digest) : (s : Paths.Joint.Coord) → Finset (GraphSigner.Field Val s)
  | .inl (.inl _) => (Finset.univ.filter fun x : X ↦ truncateHash (out256 x) = a : Finset X)
  | .inl (.inr _) => (∅ : Finset Z)
  | .inr _ =>
    (Finset.univ.filter fun w : Private.Word ↦ w.toList = bytesLE hashBytes a : Finset Private.Word)

theorem fiber_round (a : Digest) (r : Paths.Round) (x : X) (h : truncateHash (out256 x) = a) :
    x ∈ fiber a (.inl (.inl r)) := by
  change x ∈ Finset.univ.filter fun x : X ↦ truncateHash (out256 x) = a
  simpa using h

theorem fiber_chunk (a : Digest) (c : Qrom.Assembly.Chunks.Loc) (x : Private.Word)
    (h : x.toList = bytesLE hashBytes a) : x ∈ fiber a (.inr c) := by
  change x ∈ Finset.univ.filter fun w : Private.Word ↦ w.toList = bytesLE hashBytes a
  simpa using h

/-- A filter by a stronger predicate is no larger. -/
theorem card_filter_le_of_imp {α : Type} (s : Finset α) {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x, p x → q x) : (s.filter p).card ≤ (s.filter q).card :=
  Finset.card_le_card (Finset.monotone_filter_right s fun x _ ↦ h x)

/-- The rates carrying one digest number at most `2^928`. The comparison goes through
`card_filter_le_of_imp`, so no membership in `Finset.univ : Finset X` is ever unfolded. -/
theorem card_round_fiber_le (a : Digest) :
    (Finset.univ.filter fun x : X ↦ truncateHash (out256 x) = a).card ≤ 2 ^ 928 := by
  by_cases hne : ∃ x₀ : X, truncateHash (out256 x₀) = a
  · obtain ⟨x₀, hx₀⟩ := hne
    calc _ ≤ (Finset.univ.filter fun x : X ↦ truncate160 x = tgt160 (out256 x₀)).card :=
          card_filter_le_of_imp _ fun x hx ↦ truncate160_eq_tgt160 (hx.trans hx₀.symm)
      _ = 2 ^ 928 := card_truncate160_fiber _
  · calc _ ≤ (Finset.univ.filter fun _ : X ↦ False).card :=
          card_filter_le_of_imp _ fun x hx ↦ hne ⟨x, hx⟩
      _ = 0 := by rw [Finset.filter_false, Finset.card_empty]
      _ ≤ _ := Nat.zero_le _

/-- **Each fibre weighs at most `2^-160`** of its coordinate. -/
theorem fiber_rate (a : Digest) (s : Paths.Joint.Coord) :
    ((fiber a s).card : ℝ≥0∞) * (Fintype.card (GraphSigner.Field Val s) : ℝ≥0∞)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  rcases s with (r | x) | c
  · rw [Fintype.card_congr' (show GraphSigner.Field Val (.inl (.inl r)) = X from rfl),
      card_keccakRate]
    calc _ ≤ ((2 ^ 928 : ℕ) : ℝ≥0∞) * ((2 ^ 1088 : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast card_round_fiber_le a
      _ = _ := by rw [mul_comm]; exact inv_card_mul_fiber
  · change (((∅ : Finset Z).card : ℕ) : ℝ≥0∞) * _ ≤ _
    rw [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le
  · rw [Fintype.card_congr' (show GraphSigner.Field Val (.inr c) = Private.Word from rfl)]
    exact Qrom.Assembly.Chunks.frac_bytes_le (bytesLE hashBytes a)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
