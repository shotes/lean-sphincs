module

public import Proof.Qrom.Assembly.MassSecret
public import Proof.Qrom.Assembly.MassSources

@[expose] public section

/-!
# The private table as independent 20-byte words

A stream of the private table (`Private.Stream`, 20,480 bytes) is `1024` words of `20` bytes: word
`i` is bytes `20 i .. 20 i + 19` (`chunk`, `unchunk`, `streamEquiv`). The whole table is thus one
word per location `Loc = Private.Slot × Fin 1024` (`split`), an equivalence, so a uniform table is a
uniform family of independent words. A secret of the private game is one word
(`split_toList`: the word at `(sl, i)` is the slice `drop (20 i)` / `take 20` of slot `sl`, the slice
of `HiddenHit.keyedRead`), and a fixed word is met with probability `2^-160` (`frac_word_le`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Chunks

open scoped ENNReal

/-- A location of the private table: a slot and a 20-byte word of its stream. -/
abbrev Loc := Private.Slot × Fin 1024

theorem word_bound (i : Fin 1024) (k : Fin 20) : 20 * i.val + k.val < 20480 := by
  have := i.isLt
  have := k.isLt
  omega

theorem div_bound (j : Fin 20480) : j.val / 20 < 1024 := by
  have := j.isLt
  omega

/-- Word `i` of a stream: bytes `20 i .. 20 i + 19`. -/
def chunk (s : Private.Stream) (i : Fin 1024) : Private.Word :=
  Vector.ofFn fun k : Fin 20 ↦ s[20 * i.val + k.val]'(word_bound i k)

/-- The stream of `1024` words. -/
def unchunk (c : Fin 1024 → Private.Word) : Private.Stream :=
  Vector.ofFn fun j : Fin 20480 ↦ (c ⟨j.val / 20, div_bound j⟩)[j.val % 20]'(Nat.mod_lt _ (by omega))

theorem getElem_chunk (s : Private.Stream) (i : Fin 1024) (k : ℕ) (hk : k < 20) :
    (chunk s i)[k] = s[20 * i.val + k]'(word_bound i ⟨k, hk⟩) := by
  simp [chunk]

theorem getElem_unchunk (c : Fin 1024 → Private.Word) (j : ℕ) (hj : j < 20480) :
    (unchunk c)[j] = (c ⟨j / 20, div_bound ⟨j, hj⟩⟩)[j % 20]'(Nat.mod_lt _ (by omega)) := by
  simp [unchunk]

theorem chunk_unchunk (c : Fin 1024 → Private.Word) (i : Fin 1024) : chunk (unchunk c) i = c i := by
  refine Vector.ext fun k hk ↦ ?_
  rw [getElem_chunk, getElem_unchunk]
  have hd : (20 * i.val + k) / 20 = i.val := by omega
  have hm : (20 * i.val + k) % 20 = k := by omega
  have hi : (⟨(20 * i.val + k) / 20, div_bound ⟨_, word_bound i ⟨k, hk⟩⟩⟩ : Fin 1024) = i :=
    Fin.ext hd
  simp only [hi, hm]

theorem unchunk_chunk (s : Private.Stream) : unchunk (chunk s) = s := by
  refine Vector.ext fun j hj ↦ ?_
  rw [getElem_unchunk, getElem_chunk]
  have he : 20 * (j / 20) + j % 20 = j := Nat.div_add_mod j 20
  simp only [he]

/-- **A stream is `1024` words.** -/
def streamEquiv : Private.Stream ≃ (Fin 1024 → Private.Word) where
  toFun := chunk
  invFun := unchunk
  left_inv := unchunk_chunk
  right_inv c := funext (chunk_unchunk c)

/-- **The private table is one word per location.** -/
def split : Private.Table ≃ (Loc → Private.Word) where
  toFun T c := chunk (T c.1) c.2
  invFun W sl := unchunk fun i ↦ W (sl, i)
  left_inv T := funext fun sl ↦ unchunk_chunk (T sl)
  right_inv W := funext fun c ↦ chunk_unchunk (fun i ↦ W (c.1, i)) c.2

theorem split_apply (T : Private.Table) (c : Loc) : split T c = chunk (T c.1) c.2 := rfl

theorem split_symm_apply (W : Loc → Private.Word) (sl : Private.Slot) :
    split.symm W sl = unchunk fun i ↦ W (sl, i) := rfl

/-- The bytes of word `i` of a stream: its slice at offset `20 i`. -/
theorem chunk_toList (s : Private.Stream) (i : Fin 1024) :
    (chunk s i).toList = (s.toList.drop (20 * i.val)).take 20 := by
  have hi := i.isLt
  refine List.ext_getElem (by simp; omega) fun k h₁ h₂ ↦ ?_
  have hk : k < 20 := by simpa using h₁
  rw [Vector.getElem_toList, getElem_chunk _ _ _ hk, List.getElem_take, List.getElem_drop,
    Vector.getElem_toList]

/-- **The word at `(sl, i)` is the slice `drop (20 i)` / `take 20` of slot `sl`.** -/
theorem split_toList (T : Private.Table) (sl : Private.Slot) (i : Fin 1024) :
    (split T (sl, i)).toList = ((T sl).toList.drop (20 * i.val)).take 20 :=
  chunk_toList (T sl) i

/-- The slice set of `Mass` at a word offset is the set of streams with that word. -/
theorem mem_sliceSet_iff (s : Private.Stream) (i : Fin 1024) (w : List UInt8) :
    s ∈ Mass.sliceSet 20480 (20 * i.val) w ↔ (chunk s i).toList = w := by
  rw [Mass.mem_sliceSet, chunk_toList]

theorem card_word : Fintype.card Private.Word = 2 ^ 160 := card_bytes 20

/-- The fiber of an injective map: at most one point. -/
theorem card_fiber_le_of_injective {α β : Type} [Fintype α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (d : β) : (Finset.univ.filter fun a ↦ g a = d).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ h _ h' ↦
    hg ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm)

/-- **An injective image of the word costs `2^-160`**: the words of a location with a fixed image. -/
theorem frac_injective_le {β : Type} [DecidableEq β] {g : Private.Word → β}
    (hg : Function.Injective g) (d : β) :
    ((Finset.univ.filter fun w : Private.Word ↦ g w = d).card : ℝ≥0∞) *
      (Fintype.card Private.Word : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate := by
  rw [card_word, Mass.hiddenRate, Nat.cast_pow, Nat.cast_ofNat]
  calc ((Finset.univ.filter fun w : Private.Word ↦ g w = d).card : ℝ≥0∞) * (2 ^ 160)⁻¹
      ≤ 1 * (2 ^ 160 : ℝ≥0∞)⁻¹ := by gcongr; exact_mod_cast card_fiber_le_of_injective hg d
    _ = (2 ^ 160 : ℝ≥0∞)⁻¹ := one_mul _

/-- **A fixed word costs `2^-160`.** -/
theorem frac_word_le (w : Private.Word) :
    (({w} : Finset Private.Word).card : ℝ≥0∞) * (Fintype.card Private.Word : ℝ≥0∞)⁻¹ ≤
      Mass.hiddenRate :=
  Mass.frac_word_le card_word w

/-- **Fixed bytes cost `2^-160`**: the words of a location carrying 20 given bytes. -/
theorem frac_bytes_le (b : List UInt8) :
    ((Finset.univ.filter fun w : Private.Word ↦ w.toList = b).card : ℝ≥0∞) *
      (Fintype.card Private.Word : ℝ≥0∞)⁻¹ ≤ Mass.hiddenRate :=
  frac_injective_le (fun _ _ h ↦ Vector.toList_inj.mp h) b

end leanSphincs.QuantumGame.Qrom.Assembly.Chunks

end
