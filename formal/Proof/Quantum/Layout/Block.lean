module

public import Proof.Transfer.Lanes
public import Proof.Spec.Counted

@[expose] public section

/-!
# First blocks, first permutation inputs and call counts of the two sponges

Keccak-256 and SHAKE256 (`Scheme/Keccak.lean`, `Scheme/Shake.lean`) absorb from the zero state, so
the first permutation input of a hash call is the zero state with its rate XORed by the first block of
the padded input (`firstInput`, `absorbWith_zero`, `keccak256With_eq`, `shake256With_eq`). The first
block of `data` is `data ‖ first ‖ 0^* ‖ 0x80` when `data` has fewer than 136 bytes and the first
136 bytes of `data` otherwise (`firstBlock_of_lt`, `firstBlock_of_le`).

* `firstInput_inj`: first permutation inputs are equal exactly when first blocks are.
* `firstBlock_inj_of_lt`: one-block inputs with equal first blocks are equal byte strings of the same
  function (padding byte `0x01` or `0x1F`). Longer inputs need not be: distinct fully padded strings
  can share their first block.
* `capacity_firstInput`, `capacity_absorbInput`: a first input has zero capacity lanes; every later
  absorbing input has the capacity lanes of the state before it (a permutation output), and every
  squeezing input is a permutation output. A later input equals a first input only if a permutation
  output has zero capacity (`capacity_eq_zero_of_absorbInput_eq_firstInput`).
* `keccak256With_calls`, `shake256With_calls`: the sponges call the permutation exactly
  `⌊n / 136⌋ + 1` and `⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋` times, the counts of `Spec.counted`.
-/

namespace leanSphincs.Quantum.Layout

open leanSphincs.Keccak leanSphincs.Model

/-! ## First blocks -/

/-- The first block of `data` padded with first padding byte `first`: the first 136 bytes of
`data ‖ first ‖ 0^* ‖ 0x80`. -/
def firstBlock (first : UInt8) (data : List UInt8) : List UInt8 :=
  (Transfer.padBytes first data).take 136

theorem length_firstBlock (first : UInt8) (data : List UInt8) :
    (firstBlock first data).length = 136 := by
  rw [firstBlock, List.length_take, Transfer.padBytes_length]
  omega

theorem firstBlock_eq_padBytes {first : UInt8} {data : List UInt8} (h : data.length < 136) :
    firstBlock first data = Transfer.padBytes first data :=
  List.take_of_length_le (by rw [Transfer.padBytes_length]; omega)

theorem firstBlock_of_lt {first : UInt8} {data : List UInt8} (h : data.length < 136) :
    firstBlock first data = padBlock first data := by
  rw [firstBlock_eq_padBytes h, Lanes.padBytes_eq_padBlock first data h]

theorem firstBlock_of_le {first : UInt8} {data : List UInt8} (h : 136 ≤ data.length) :
    firstBlock first data = data.take 136 := by
  rw [firstBlock, Lanes.padBytes_of_le first data h,
    List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]

theorem padBytes_eq_append (first : UInt8) (data : List UInt8) :
    ∃ tail, Transfer.padBytes first data = data ++ tail := by
  unfold Transfer.padBytes
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨[first] ++ List.replicate (134 - data.length % 136) 0 ++ [0x80],
      by simp only [List.append_assoc]⟩

/-- The first `k ≤ 136` bytes of the first block are those of the input, if it has `k` bytes. -/
theorem take_firstBlock {first : UInt8} {data : List UInt8} {k : ℕ} (hk : k ≤ 136)
    (hd : k ≤ data.length) : (firstBlock first data).take k = data.take k := by
  obtain ⟨tail, ht⟩ := padBytes_eq_append first data
  rw [firstBlock, List.take_take, Nat.min_eq_left hk, ht, List.take_append_of_le_length hd]

/-- Equal first blocks: the inputs agree on their first `k ≤ 136` bytes. -/
theorem take_eq_of_firstBlock_eq {f g : UInt8} {a b : List UInt8} {k : ℕ} (hk : k ≤ 136)
    (ha : k ≤ a.length) (hb : k ≤ b.length) (h : firstBlock f a = firstBlock g b) :
    a.take k = b.take k := by
  rw [← take_firstBlock hk ha, h, take_firstBlock hk hb]

/-- One-block inputs with equal first blocks are equal, with the same padding byte. -/
theorem firstBlock_inj_of_lt {f g : UInt8} (hf : f ≠ 0) (hg : g ≠ 0) {a b : List UInt8}
    (ha : a.length < 136) (hb : b.length < 136) (h : firstBlock f a = firstBlock g b) :
    a = b ∧ f = g := by
  rw [firstBlock_eq_padBytes ha, firstBlock_eq_padBytes hb] at h
  exact ⟨by rw [← Transfer.stripPad_padBytes hf a, h, Transfer.stripPad_padBytes hg],
    by rw [← Transfer.padFirstOf_padBytes hf a, h, Transfer.padFirstOf_padBytes hg]⟩

/-- An input of 136 bytes or more: its first block is its first 136 bytes. -/
theorem firstBlock_eq_iff_of_le {f g : UInt8} {a b : List UInt8} (ha : 136 ≤ a.length)
    (hb : 136 ≤ b.length) : firstBlock f a = firstBlock g b ↔ a.take 136 = b.take 136 := by
  rw [firstBlock_of_le ha, firstBlock_of_le hb]

/-- A 74-byte input (every SHAKE input of the scheme): one block, `data ‖ first ‖ 0^60 ‖ 0x80`. -/
theorem firstBlock_of_length_74 {first : UInt8} {data : List UInt8} (h : data.length = 74) :
    firstBlock first data = data ++ [first] ++ List.replicate 60 0 ++ [0x80] := by
  rw [firstBlock_eq_padBytes (by omega), Transfer.padBytes, h]
  rfl

/-- A 120-byte input (`H_msg`): one block, `data ‖ first ‖ 0^14 ‖ 0x80`. -/
theorem firstBlock_of_length_120 {first : UInt8} {data : List UInt8} (h : data.length = 120) :
    firstBlock first data = data ++ [first] ++ List.replicate 14 0 ++ [0x80] := by
  rw [firstBlock_eq_padBytes (by omega), Transfer.padBytes, h]
  rfl

/-- A 112-byte input (`PRF_msg`): one block, `data ‖ first ‖ 0^22 ‖ 0x80`. -/
theorem firstBlock_of_length_112 {first : UInt8} {data : List UInt8} (h : data.length = 112) :
    firstBlock first data = data ++ [first] ++ List.replicate 22 0 ++ [0x80] := by
  rw [firstBlock_eq_padBytes (by omega), Transfer.padBytes, h]
  rfl

/-! ## First permutation inputs -/

/-- The zero state of the sponges. -/
abbrev zeroState : KeccakState := Vector.replicate 25 0

/-- The permutation input of absorbing `block` into `state`. -/
def absorbInput (state : KeccakState) (block : List UInt8) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then lane state i ^^^ littleEndianLane block i else lane state i

/-- The first permutation input of hashing `data` with first padding byte `first`. -/
def firstInput (first : UInt8) (data : List UInt8) : KeccakState :=
  absorbInput zeroState (firstBlock first data)

theorem absorbBlockWith_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (state : KeccakState) (block : List UInt8) :
    absorbBlockWith π state block = π (absorbInput state block) := rfl

theorem toRpm_firstInput (first : UInt8) (data : List UInt8) :
    Lanes.KState.toRpm (firstInput first data) =
      Transfer.absorb Transfer.KState.zero (Transfer.KBlock.ofBytes (firstBlock first data)) := by
  rw [firstInput, absorbInput, Lanes.toRpm_absorbInput, Lanes.toRpm_zero]

/-- First permutation inputs are equal exactly when first blocks are. -/
theorem firstInput_inj {f g : UInt8} {a b : List UInt8} :
    firstInput f a = firstInput g b ↔ firstBlock f a = firstBlock g b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [firstInput, firstInput, h]⟩
  have h1 := congrArg Lanes.KState.toRpm h
  rw [toRpm_firstInput, toRpm_firstInput] at h1
  have h2 := congrArg Transfer.KBlock.toBytes (Transfer.absorb_injective _ h1)
  rwa [Transfer.KBlock.toBytes_ofBytes (length_firstBlock _ _),
    Transfer.KBlock.toBytes_ofBytes (length_firstBlock _ _)] at h2

/-- The sponge's absorbing phase from the zero state: its first permutation call is at
`firstInput first data`. -/
theorem absorbWith_zero {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (first : UInt8) (data : List UInt8) :
    absorbWith π first (data.length / rate) zeroState data =
      π (firstInput first data) >>= fun state ↦
        if data.length < 136 then pure state
        else absorbWith π first (data.length / 136 - 1) state (data.drop 136) := by
  change absorbWith π first (data.length / 136) zeroState data = _
  by_cases h : data.length < 136
  · rw [Nat.div_eq_of_lt h, absorbWith, absorbBlockWith_eq, firstInput, firstBlock_of_lt h]
    simp only [h, ↓reduceIte, bind_pure]
  · obtain ⟨n, hn⟩ : ∃ n, data.length / 136 = n + 1 := ⟨data.length / 136 - 1, by omega⟩
    rw [hn, absorbWith, absorbBlockWith_eq, firstInput, firstBlock_of_le (by omega)]
    simp only [h, ↓reduceIte, Nat.add_sub_cancel, rate]

theorem keccak256With_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) :
    keccak256With π data = (π (firstInput padFirst data) >>= fun s ↦ do
      let state ← (if data.length < 136 then pure s
        else absorbWith π padFirst (data.length / 136 - 1) s (data.drop 136))
      pure #v[lane state 0, lane state 1, lane state 2, lane state 3]) := by
  rw [keccak256With, absorbWith_zero, bind_assoc]

theorem shake256With_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) (outputBytes : ℕ) :
    shake256With π data outputBytes = (π (firstInput shakePadFirst data) >>= fun s ↦ do
      let state ← (if data.length < 136 then pure s
        else absorbWith π shakePadFirst (data.length / 136 - 1) s (data.drop 136))
      let blocks ← squeezeWith π ((outputBytes - 1) / rate) state
      pure (Vector.ofFn fun j : Fin outputBytes ↦ (blocks.flatMap Vector.toList).getD j.val 0)) := by
  rw [shake256With, absorbWith_zero, bind_assoc]

/-! ## Capacities: first inputs against later inputs -/

theorem capacity_absorbInput (state : KeccakState) (block : List UInt8) {i : ℕ} (hi : 17 ≤ i) :
    lane (absorbInput state block) i = lane state i := by
  by_cases h : i < 25
  · rw [Lanes.lane_eq_getElem (absorbInput state block) i h, absorbInput, Vector.getElem_ofFn]
    simp [show ¬ i < 17 by omega, Lanes.lane_eq_getElem state i h]
  · unfold lane
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by simp; omega)]

/-- A first permutation input has zero capacity lanes. -/
theorem capacity_firstInput (first : UInt8) (data : List UInt8) {i : ℕ} (hi : 17 ≤ i) :
    lane (firstInput first data) i = 0 := by
  rw [firstInput, capacity_absorbInput _ _ hi]
  unfold lane
  by_cases h : i < 25 <;> simp [Array.getD_eq_getD_getElem?, h]

/-- A later absorbing input of a sponge equals a first input only if the state before it (a
permutation output) has zero capacity lanes. -/
theorem capacity_eq_zero_of_absorbInput_eq_firstInput {state : KeccakState} {block : List UInt8}
    {first : UInt8} {data : List UInt8} (h : absorbInput state block = firstInput first data)
    {i : ℕ} (hi : 17 ≤ i) : lane state i = 0 := by
  rw [← capacity_absorbInput state block hi, h, capacity_firstInput _ _ hi]

/-- A squeezing input (a permutation output) equals a first input only if it has zero capacity. -/
theorem capacity_eq_zero_of_eq_firstInput {state : KeccakState} {first : UInt8}
    {data : List UInt8} (h : state = firstInput first data) {i : ℕ} (hi : 17 ≤ i) :
    lane state i = 0 := by
  rw [h, capacity_firstInput _ _ hi]

/-! ## Permutation calls -/

open leanSphincs.Spec (Counted)

/-- The permutation `f`, counting one call per use. -/
def tick (f : KeccakState → KeccakState) : KeccakState → Counted KeccakState := fun s ↦ (f s, 1)

theorem absorbWith_calls (f : KeccakState → KeccakState) (first : UInt8) :
    ∀ (n : ℕ) (s : KeccakState) (data : List UInt8), (absorbWith (tick f) first n s data).2 = n + 1
  | 0, _, _ => rfl
  | n + 1, s, data => by
    change 1 + (absorbWith (tick f) first n _ _).2 = n + 1 + 1
    rw [absorbWith_calls f first n]
    omega

theorem squeezeWith_calls (f : KeccakState → KeccakState) :
    ∀ (more : ℕ) (s : KeccakState), (squeezeWith (tick f) more s).2 = more
  | 0, _ => rfl
  | more + 1, s => by
    change 1 + ((squeezeWith (tick f) more _).2 + 0) = more + 1
    rw [squeezeWith_calls f more]
    omega

/-- Keccak-256 of `n` bytes calls the permutation `⌊n / 136⌋ + 1` times. -/
theorem keccak256With_calls (f : KeccakState → KeccakState) (data : List UInt8) :
    (keccak256With (tick f) data).2 = data.length / 136 + 1 := by
  change (absorbWith (tick f) _ _ _ _).2 + 0 = _
  rw [absorbWith_calls]
  rfl

/-- SHAKE256 of `n` bytes read to `L` bytes calls the permutation `⌊n / 136⌋ + 1 + ⌊(L - 1) / 136⌋`
times. -/
theorem shake256With_calls (f : KeccakState → KeccakState) (data : List UInt8) (L : ℕ) :
    (shake256With (tick f) data L).2 = data.length / 136 + 1 + (L - 1) / 136 := by
  change (absorbWith (tick f) _ _ _ _).2 + ((squeezeWith (tick f) _ _).2 + 0) = _
  rw [absorbWith_calls, squeezeWith_calls]
  rfl

/-- The counts of `Spec.counted` are the permutation calls of the sponges. -/
theorem counted_keccak256_calls (H : Spec.Hashes Id) (f : KeccakState → KeccakState)
    (data : List UInt8) : (keccak256With (tick f) data).2 = ((Spec.counted H).keccak256 data).2 :=
  keccak256With_calls f data

theorem counted_shake256_calls (H : Spec.Hashes Id) (f : KeccakState → KeccakState)
    (data : List UInt8) (L : ℕ) :
    (shake256With (tick f) data L).2 = ((Spec.counted H).shake256 data L).2 :=
  shake256With_calls f data L

end leanSphincs.Quantum.Layout
