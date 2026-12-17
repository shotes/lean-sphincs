module

public import Proof.Quantum.Windows.Cutoff
public import Proof.Quantum.Windows.Numerics

@[expose] public section

/-!
# The randomizer cutoff in the random-oracle model

`H_msg` on 120-byte inputs reads a uniform function `f : α → β` at an injective encoding of the
input. Distinct encodings give independent uniform outputs, so a window of `L` distinct inputs
misses with probability exactly `(|B|/|β|)^L`. With `1023/1024` of the outputs missing:
`Pr[¬ WindowHit] ≤ 2^480 (1023/1024)^(2^20) < 2^-960` for a fixed public pair, and `< 2^-800` over
all roots, which also bounds a root computed from `f`. The output type and its decoding are
parameters (`qrom_window_le`); `qrom_digest_*` instantiate them at 32-byte digests.
-/

open scoped ENNReal

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec

section Generic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [SampleableType (α → β)] {mk : (α → β) → Hashes Id} {enc : Bytes → α} {dec : β → Bytes}
  {B : Finset β}

/-- Any `L ≤ 2^160`: `Pr[¬ WindowHit] ≤ 2^480 (1023/1024)^L` for a fixed public pair. -/
theorem qrom_window_le (hread : Reads mk (fun f x ↦ f x) enc dec) (henc : EncInj enc)
    (hB : Covers dec B) (hratio : (B.card : ℝ≥0∞) / Fintype.card β = 1023 / 1024) (L : ℕ)
    (hL : L ≤ 2 ^ (8 * N)) {P root : Bytes} (hP : P.length = N) (hroot : root.length = N) :
    Pr{let f ← $ᵗ (α → β)}[¬ WindowHit (mk f) P root 10 L] ≤
      2 ^ 480 * ((1023 : ℝ≥0∞) / 1024) ^ L := by
  rw [← hratio]
  exact prob_not_windowHit_le _ hread henc hB (fun_rho B L) hL hP hroot

/-- Any `L ≤ 2^160`, all roots: `Pr[∃ root, ¬ WindowHit] ≤ 2^640 (1023/1024)^L`. -/
theorem qrom_window_rootUnion_le (hread : Reads mk (fun f x ↦ f x) enc dec) (henc : EncInj enc)
    (hB : Covers dec B) (hratio : (B.card : ℝ≥0∞) / Fintype.card β = 1023 / 1024) (L : ℕ)
    (hL : L ≤ 2 ^ (8 * N)) {P : Bytes} (hP : P.length = N) :
    Pr{let f ← $ᵗ (α → β)}[∃ root : Bytes, root.length = N ∧ ¬ WindowHit (mk f) P root 10 L] ≤
      2 ^ 640 * ((1023 : ℝ≥0∞) / 1024) ^ L := by
  rw [← hratio]
  exact prob_exists_root_not_windowHit_le _ hread henc hB (fun_rho B L) hL hP

/-- **Fixed-pair cutoff (QROM).** -/
theorem qrom_window_cutoff (hread : Reads mk (fun f x ↦ f x) enc dec) (henc : EncInj enc)
    (hB : Covers dec B) (hratio : (B.card : ℝ≥0∞) / Fintype.card β = 1023 / 1024) {P root : Bytes}
    (hP : P.length = N) (hroot : root.length = N) :
    Pr{let f ← $ᵗ (α → β)}[¬ WindowHit (mk f) P root 10 (2 ^ 20)] < (2 ^ 960)⁻¹ :=
  (qrom_window_le hread henc hB hratio _ window_le hP hroot).trans_lt fixedPair_numeric

/-- **Root-union cutoff (QROM).** -/
theorem qrom_window_cutoff_rootUnion (hread : Reads mk (fun f x ↦ f x) enc dec)
    (henc : EncInj enc) (hB : Covers dec B)
    (hratio : (B.card : ℝ≥0∞) / Fintype.card β = 1023 / 1024) {P : Bytes} (hP : P.length = N) :
    Pr{let f ← $ᵗ (α → β)}[∃ root : Bytes, root.length = N ∧
      ¬ WindowHit (mk f) P root 10 (2 ^ 20)] < (2 ^ 800)⁻¹ :=
  (qrom_window_rootUnion_le hread henc hB hratio _ window_le hP).trans_lt rootUnion_numeric

/-- A root computed from the function itself: below `2^-800`. -/
theorem qrom_window_cutoff_rootOf (hread : Reads mk (fun f x ↦ f x) enc dec) (henc : EncInj enc)
    (hB : Covers dec B) (hratio : (B.card : ℝ≥0∞) / Fintype.card β = 1023 / 1024) {P : Bytes}
    (hP : P.length = N) (rootOf : (α → β) → Bytes) (hroot : ∀ f, (rootOf f).length = N) :
    Pr{let f ← $ᵗ (α → β)}[¬ WindowHit (mk f) P (rootOf f) 10 (2 ^ 20)] < (2 ^ 800)⁻¹ :=
  lt_of_le_of_lt (prEvent_mono _ _ _ fun f hf ↦ ⟨rootOf f, hroot f, hf⟩)
    (qrom_window_cutoff_rootUnion hread henc hB hratio hP)

end Generic

/-! ### 32-byte digests -/

/-- The digests that miss. -/
def missDigests : Finset (Vector UInt8 32) := Finset.univ.filter fun v ↦ ¬ Lands 10 v.toList

theorem card_missDigests : missDigests.card = 1023 * 2 ^ 246 :=
  card_filter_eq _ card_miss_digest

theorem missDigests_ratio :
    ((missDigests.card : ℝ≥0∞) / Fintype.card (Vector UInt8 32)) = 1023 / 1024 := by
  rw [card_missDigests, card_vector_uInt8, ENNReal.div_eq_div_iff (by positivity) (by simp)
    (by norm_num) (by norm_num)]
  norm_num

theorem covers_missDigests : Covers Vector.toList missDigests := fun y hy ↦ by
  simpa [missDigests] using hy

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType (α → Vector UInt8 32)]
  {mk : (α → Vector UInt8 32) → Hashes Id} {enc : Bytes → α}

/-- **Fixed-pair cutoff (QROM, 32-byte digests).** -/
theorem qrom_digest_window_cutoff (hread : Reads mk (fun f x ↦ f x) enc Vector.toList)
    (henc : EncInj enc) {P root : Bytes} (hP : P.length = N) (hroot : root.length = N) :
    Pr{let f ← $ᵗ (α → Vector UInt8 32)}[¬ WindowHit (mk f) P root 10 (2 ^ 20)] < (2 ^ 960)⁻¹ :=
  qrom_window_cutoff hread henc covers_missDigests missDigests_ratio hP hroot

/-- **Root-union cutoff (QROM, 32-byte digests).** -/
theorem qrom_digest_window_cutoff_rootUnion (hread : Reads mk (fun f x ↦ f x) enc Vector.toList)
    (henc : EncInj enc) {P : Bytes} (hP : P.length = N) :
    Pr{let f ← $ᵗ (α → Vector UInt8 32)}[∃ root : Bytes, root.length = N ∧
      ¬ WindowHit (mk f) P root 10 (2 ^ 20)] < (2 ^ 800)⁻¹ :=
  qrom_window_cutoff_rootUnion hread henc covers_missDigests missDigests_ratio hP

end leanSphincs.Quantum.Windows
