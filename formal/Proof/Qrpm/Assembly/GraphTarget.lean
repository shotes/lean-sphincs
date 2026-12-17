module

public import Proof.Qrpm.Assembly.GraphLabels
public import Proof.Qrpm.Assembly.EventVerify

@[expose] public section

/-!
# The structural targets of the QRPM event at the graph's labels

`Event.qrpmBad π N structTgt covTail d` takes a target per tail. Here the targets are those of
leanSPHINCS' structural positions at the coordinates `y` of `Paths.table` (`graphTgt M y`):

* **Slots** (`slotOf`): a tail's slot is read off its first entry, which is the first block of the
  hashed input. A first block opens at most one position (`slotHead_unique`, from `tweak_head_inj`:
  `P ‖ ADRS` fill the first 42 bytes), for every parameter and payload of the position's length.
* **Targets**: a tail at slot `s` of `s`'s round count `nBlk s`, other than `s`'s honest tail
  `honTail M y s` (the rates entering its rounds, functions of `y` alone), has the target
  `tgt160 (lab M y s)`: the first 20 bytes of `s`'s label, a coordinate's output for an internal
  position and the announced value for a surrogate (`M.ovr`). Each tail has one slot, hence at most
  one target. The intermediate tails of multi-round positions have none (length). At each slot the
  exempted full-length tails are exactly the singleton of the honest tail (`exempt_eq_singleton`).
* **Encodings apart** (`graphTgt_hmsg`, `graphTgt_pairTail`, `graphTgt_encoding`): an `H_msg` tail
  has no structural target. One-round positions are separated by their padded first block (a
  120-byte input is never `42 + 20 c` bytes), multi-round ones by length. So the coverage tails of
  `EventVerify` never carry structural targets. A WOTS+C encoding tail (`WOTS_ENC` address) has none.
* **Honest tails** (`absorbTail_bl`): when the rounds of `Paths.table` output `y` at the functions
  `(h, k, k')`, the actual sponge tail of the honest input of `s` is `honTail M y s`.
* **Verifier hits enter the event** (`reaches_graphTgt`, `mem_qrpmBad_of_graphHit`): an input at the
  address of `s` with a payload of `s`'s length, whose blocks differ from the honest input's, whose
  20-byte output under the actual permutation is the label's, and all of whose reads (the byte
  trace) the union of hardwired and database cells holds, gives a tail of the union reaching its own
  target. Distinct bytes suffice (`blocks_inj`: equal-length inputs with equal blocks are equal).
* **In runtime 1 of `Core.graphWin`** (`mem_qrpmBad_of_frozenHit`,
  `mem_qrpmBad_of_frozenHit_canonical`): for the hardwired cells `frozen M π y f` on the mask
  `Injective (capAt M π y f)` and **every** sampled `t`, the functions
  `overwrite (frozen M π y f) t` realize `y` (`GraphLabels.tab_overwrite`), so a hit against
  `toKeccak (spongePerm (overwrite (frozen M π y f) t) π)` in the C1 shape
  (`input ≠ canonicalInput`, equal truncated outputs) is in `qrpmBad`. Every hit at an address
  (`frozenHit_cases`) is in `qrpmBad` or is the canonical input with the last coordinate meeting
  the label; at a boundary address that is the surrogate coordinate event (`GraphSurrogate`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphTarget

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths Event

/-! ## Byte blocks -/

/-- A 136-byte block is determined by its rate. -/
theorem blockOf_inj {a b : List UInt8} (ha : a.length = 136) (hb : b.length = 136)
    (h : blockOf a = blockOf b) : a = b := by
  have fa : Quantum.Layout.firstBlock Keccak.padFirst a = a := by
    rw [Quantum.Layout.firstBlock_of_le (by omega), List.take_of_length_le (by omega)]
  have fb : Quantum.Layout.firstBlock Keccak.padFirst b = b := by
    rw [Quantum.Layout.firstBlock_of_le (by omega), List.take_of_length_le (by omega)]
  have e : firstState Keccak.padFirst a = firstState Keccak.padFirst b := by
    rw [firstState_eq, firstState_eq, fa, fb, h]
  have hf := Quantum.Layout.firstInput_inj.mp (keccakStateEquiv.injective e)
  rwa [fa, fb] at hf

theorem blockOf_padBlock_inj {a b : List UInt8} (ha : a.length < 136) (hb : b.length < 136)
    (h : blockOf (Keccak.padBlock Keccak.padFirst a) = blockOf (Keccak.padBlock Keccak.padFirst b)) :
    a = b := by
  rw [← Quantum.Layout.firstBlock_of_lt ha, ← Quantum.Layout.firstBlock_of_lt hb] at h
  exact (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) ha hb
    (blockOf_inj (Quantum.Layout.length_firstBlock _ _) (Quantum.Layout.length_firstBlock _ _)
      h)).1

theorem map_blockBytes_inj : ∀ (n : ℕ) {a b : List UInt8}, a.length = b.length →
    a.length / 136 = n → (blockBytes n a).map blockOf = (blockBytes n b).map blockOf → a = b
  | 0, a, b, hl, hn, h => by
    simp only [blockBytes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact blockOf_padBlock_inj (by omega) (by omega) h
  | n + 1, a, b, hl, hn, h => by
    have hr : Keccak.rate = 136 := rfl
    simp only [blockBytes, List.map_cons, List.cons.injEq, hr] at h
    have h1 : a.take 136 = b.take 136 :=
      blockOf_inj (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) h.1
    have h2 : a.drop 136 = b.drop 136 :=
      map_blockBytes_inj n (by simp [hl]) (by rw [List.length_drop]; omega) h.2
    rw [← List.take_append_drop 136 a, ← List.take_append_drop 136 b, h1, h2]

/-- **Equal-length inputs with equal blocks are equal**: the padding is injective. -/
theorem blocks_inj {a b : List UInt8} (hl : a.length = b.length) (h : blocks a = blocks b) :
    a = b := by
  unfold blocks at h
  rw [hl] at h
  exact map_blockBytes_inj _ hl (by rw [hl]; rfl) h

/-! ## Sponge tails -/

theorem getElem?_absorbTail (φ : Equiv.Perm (X × Z)) (m : List X) (j : ℕ) :
    (absorbTail φ m)[j]? = m[j]?.map ((absorb φ (m.take j)).1 + ·) := by
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m b ih =>
    rw [absorbTail_append_singleton]
    rcases lt_trichotomy j m.length with h | rfl | h
    · rw [List.getElem?_append_left (by rw [length_absorbTail]; exact h), ih,
        List.getElem?_append_left h, List.take_append_of_le_length h.le]
    · rw [List.getElem?_append_right (by rw [length_absorbTail]), length_absorbTail,
        List.getElem?_append_right le_rfl, List.take_append_of_le_length le_rfl, List.take_length]
      simp
    · rw [List.getElem?_append_right (by rw [length_absorbTail]; omega),
        List.getElem?_append_right h.le, length_absorbTail]
      have : j - m.length ≠ 0 := by omega
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp [hi]

/-- The first entry of a tail is the first block. -/
theorem head?_absorbTail (φ : Equiv.Perm (X × Z)) (m : List X) :
    (absorbTail φ m).head? = m.head? := by
  rw [List.head?_eq_getElem?, List.head?_eq_getElem?, getElem?_absorbTail]
  cases m[0]? with
  | none => rfl
  | some b => simp [absorb]

variable [Params]

/-! ## Slots -/

/-- The first block `b` opens a call at the address of `s` with a payload of `s`'s length. -/
def SlotHead (s : Position) (b : X) : Prop :=
  ∃ (P : PublicParameter) (pl : HashInput), pl.length = 20 * slotCount s ∧
    (blocks (tweakableHashInput P s.domain pl)).head? = some b

/-- **A first block opens at most one position.** -/
theorem slotHead_unique {s s' : Position} {b : X} (h : SlotHead s b) (h' : SlotHead s' b) :
    s = s' := by
  obtain ⟨P, pl, -, hp⟩ := h
  obtain ⟨P', pl', -, hp'⟩ := h'
  exact Position.fields_injective (tweak_head_inj (hp.trans hp'.symm)).1

theorem slotHead_canonical (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (s : Position) (v : CanonicalGraphLabels) {b : X}
    (h : (blocks (canonicalGraphInput P ots fts s v)).head? = some b) : SlotHead s b :=
  ⟨P, (canonicalGraphSlots ots fts v s).flatMap (bytesLE hashBytes),
    by rw [flatMap_digests_length, length_slots, hashBytes_eq], h⟩

open scoped Classical in
/-- The slot of a tail: the position its first entry opens. -/
noncomputable def slotOf (t : List X) : Option Position :=
  if h : ∃ s b, t.head? = some b ∧ SlotHead s b then some h.choose else none

theorem slotOf_eq_some {t : List X} {s : Position} {b : X} (ht : t.head? = some b)
    (hs : SlotHead s b) : slotOf t = some s := by
  have h : ∃ s b, t.head? = some b ∧ SlotHead s b := ⟨s, b, ht, hs⟩
  unfold slotOf
  rw [dite_eq_left h]
  obtain ⟨b', hb', hs'⟩ := h.choose_spec
  obtain rfl := Option.some_inj.1 (ht.symm.trans hb')
  exact congrArg some (slotHead_unique hs' hs)

theorem slotOf_eq_some_iff {t : List X} {s : Position} :
    slotOf t = some s ↔ ∃ b, t.head? = some b ∧ SlotHead s b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, hs⟩ ↦ slotOf_eq_some hb hs⟩
  unfold slotOf at h
  split_ifs at h with hex
  obtain ⟨b, hb, hs⟩ := hex.choose_spec
  exact ⟨b, hb, Option.some_inj.1 h ▸ hs⟩

/-! ## Honest tails -/

variable (M : Mat)

/-- **The honest tail of `s`**: the rates entering its rounds, functions of the coordinates. -/
def honTail (y : Round → X) (s : Position) : List X :=
  (List.range (nBlk s)).map (xpAt M y s)

theorem length_honTail (y : Round → X) (s : Position) : (honTail M y s).length = nBlk s := by
  simp [honTail]

theorem head?_bl (y : Round → X) (s : Position) :
    (bl M y s).head? = some ((bl M y s).getD 0 0) := by
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil (bl_ne_nil M y s)
  rw [hcl]
  rfl

theorem slotOf_honTail (y : Round → X) (s : Position) : slotOf (honTail M y s) = some s := by
  refine slotOf_eq_some ?_ (slotHead_canonical M.P M.ots M.fts s (lab M y) (head?_bl M y s))
  simp [honTail, nBlk, List.range_succ_eq_map, xpAt]

/-- **The actual tail of the honest input is the honest tail** when the rounds of `Paths.table`
output `y` at the functions `(h, k, k')`. -/
theorem absorbTail_bl {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z} {y : Round → X}
    (hT : (table M π k k').tab h = y) (s : Position) :
    absorbTail (spongePerm (h, k, k') π) (bl M y s) = honTail M y s := by
  subst hT
  apply List.ext_getElem?
  intro j
  rw [getElem?_absorbTail]
  by_cases hj : j < nBlk s
  · have hl : j < (bl M ((table M π k k').tab h) s).length := by rw [length_bl]; exact hj
    rw [List.getElem?_eq_getElem hl, Option.map_some]
    simp only [honTail, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.some_inj]
    rw [← enter_fst_of_lt _ hl, enter_bl M π k k' h s j hj, entr_fst]
  · rw [List.getElem?_eq_none (by rw [length_bl]; omega), Option.map_none,
      List.getElem?_eq_none (by rw [length_honTail]; omega)]

/-! ## Targets -/

/-- The first 20 bytes of a label, as the 160 bits of `truncate160`. -/
def tgt160 (v : HashOutput) : Bits 160 := bitsEquiv 160 (v.extractLsb' 0 160)

/-- Labels with equal truncated hashes have equal 160-bit values. -/
theorem tgt160_eq_of_truncateHash {v w : HashOutput} (h : truncateHash v = truncateHash w) :
    tgt160 v = tgt160 w := by
  refine congrArg (bitsEquiv 160) (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  have e := congrArg (fun u ↦ u.getLsbD i) h
  have hd : i < digestBits := by rw [digestBits, hashBytes_eq]; omega
  simp only [truncateHash, BitVec.getLsbD_extractLsb', hd, decide_true, Bool.true_and,
    Nat.zero_add] at e
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  exact e

/-- **Equal truncated hashes are equal 160-bit outputs.** -/
theorem truncate160_eq_tgt160 {x : X} {v : HashOutput}
    (h : truncateHash (out256 x) = truncateHash v) : truncate160 x = tgt160 v := by
  rw [← truncate_out256]
  exact tgt160_eq_of_truncateHash h

/-- **The structural target of a tail**: at its slot `s`, for a tail of `s`'s round count other than
`s`'s honest tail, the first 20 bytes of `s`'s label. -/
noncomputable def graphTgt (y : Round → X) (t : List X) : Option (Bits 160) :=
  (slotOf t).bind fun s ↦
    @ite _ (t.length = nBlk s ∧ t ≠ honTail M y s) (Classical.propDecidable _)
      (some (tgt160 (lab M y s))) none

variable {M}

theorem graphTgt_eq_some_iff {y : Round → X} {t : List X} {v : Bits 160} :
    graphTgt M y t = some v ↔ ∃ s, slotOf t = some s ∧ t.length = nBlk s ∧
      t ≠ honTail M y s ∧ v = tgt160 (lab M y s) := by
  unfold graphTgt
  rw [Option.bind_eq_some_iff]
  refine exists_congr fun s ↦ and_congr Iff.rfl ?_
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e ↦ ⟨h.1, h.2, e.symm⟩, fun e ↦ e.2.2.symm⟩
  · exact ⟨(fun e ↦ by cases e), fun e ↦ absurd ⟨e.1, e.2.1⟩ h⟩

/-- At a full-length tail of slot `s`, no target exactly for the honest tail. -/
theorem graphTgt_eq_none_iff {y : Round → X} {t : List X} {s : Position}
    (hs : slotOf t = some s) (hl : t.length = nBlk s) :
    graphTgt M y t = none ↔ t = honTail M y s := by
  unfold graphTgt
  rw [hs]
  show @ite _ _ (Classical.propDecidable _) _ _ = none ↔ _
  split_ifs with h
  · exact ⟨(fun e ↦ by cases e), fun e ↦ absurd e h.2⟩
  · exact ⟨(fun _ ↦ by_contra fun hn ↦ h ⟨hl, hn⟩), fun _ ↦ rfl⟩

/-- **The exempted tails of a slot are the singleton of its honest tail.** -/
theorem exempt_eq_singleton (y : Round → X) (s : Position) :
    {t : List X | slotOf t = some s ∧ t.length = nBlk s ∧ graphTgt M y t = none} =
      {honTail M y s} := by
  ext t
  refine ⟨fun ⟨hs, hl, hn⟩ ↦ (graphTgt_eq_none_iff hs hl).1 hn, ?_⟩
  rintro rfl
  exact ⟨slotOf_honTail M y s, length_honTail M y s,
    (graphTgt_eq_none_iff (slotOf_honTail M y s) (length_honTail M y s)).2 rfl⟩

/-- A tail of another length than its slot's round count has no target: the intermediate tails of
the seven-round WOTS+C public keys and the three-round FORS roots. -/
theorem graphTgt_of_length {y : Round → X} {t : List X} {s : Position} (hs : slotOf t = some s)
    (hl : t.length ≠ nBlk s) : graphTgt M y t = none := by
  unfold graphTgt
  rw [hs]
  exact ite_eq_right fun h ↦ hl h.1

/-- **An `H_msg` tail has no structural target.** One-round positions are apart from the padded
120-byte first block, multi-round ones by length. -/
theorem graphTgt_hmsg (y : Round → X) {t : List X} (P : PublicParameter) (root : Digest)
    (m : Message) (R : Randomness)
    (ht : t.head? = (blocks (messageDigestInput P root m R)).head?) (hl : t.length = 1) :
    graphTgt M y t = none := by
  rcases hs : slotOf t with _ | s
  · unfold graphTgt
    rw [hs]
    rfl
  obtain ⟨b, hb, P', pl, hpl, hhead⟩ := slotOf_eq_some_iff.1 hs
  by_cases h1 : nBlk s = 1
  · exfalso
    have hlt : (tweakableHashInput P' s.domain pl).length < 136 := by
      rw [length_tweak, hpl]
      unfold nBlk at h1
      omega
    have e := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) hlt
      (by rw [length_hmsg]; omega) (firstBlock_eq_of_head (hhead.trans (hb.symm.trans ht)))).1
    have := congrArg List.length e
    rw [length_tweak, length_hmsg, hpl] at this
    omega
  · exact graphTgt_of_length hs (by rw [hl]; exact Ne.symm h1)

/-- **A WOTS+C encoding tail has no structural target**: its address type `WOTS_ENC` is no
position's. -/
theorem graphTgt_encoding (y : Round → X) {t : List X} (P : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (pl : HashInput)
    (ht : t.head? = (blocks (tweakableHashInput P (.encoding lay tree leaf) pl)).head?) :
    graphTgt M y t = none := by
  rcases hs : slotOf t with _ | s
  · unfold graphTgt
    rw [hs]
    rfl
  obtain ⟨b, hb, P', pl', -, hhead⟩ := slotOf_eq_some_iff.1 hs
  have hd := hashFields_injective (right := .encoding lay tree leaf) (Position.domain_inRange s)
    trivial (tweak_head_inj (hhead.trans (hb.symm.trans ht))).1
  cases s <;> simp [Position.domain] at hd

/-- **The coverage tails of fresh pairs carry no structural target.** -/
theorem graphTgt_pairTail (y : Round → X) {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} {t : List X}
    (h : pairTail parameter root signed t = true) : graphTgt M y t = none := by
  obtain ⟨message, randomness, rfl, -⟩ := pairTail_eq_true_iff.1 h
  exact graphTgt_hmsg y parameter root message randomness rfl (length_blocks_hmsg _ _ _ _)

/-! ## Verifier hits -/

/-- An input at the address of `s` with a payload of `s`'s length, distinct from the honest input,
has distinct blocks. -/
theorem blocks_ne_bl {y : Round → X} {P : PublicParameter} {s : Position} {pl : HashInput}
    (hpl : pl.length = 20 * slotCount s)
    (hne : tweakableHashInput P s.domain pl ≠ canonicalGraphInput M.P M.ots M.fts s (lab M y)) :
    blocks (tweakableHashInput P s.domain pl) ≠ bl M y s :=
  fun e ↦ hne (blocks_inj (by rw [length_tweak, length_cell, hpl]) e)

/-- **A structural verifier hit is a tail reaching its target.** If the rounds of `Paths.table`
output `y` at `(h, k, k')`, an input at the address of `s` with a payload of `s`'s length, with
blocks other than the honest input's and with the label's first 20 bytes as output, all of whose
reads `U` holds, gives a tail of `U` reaching its own target. -/
theorem reaches_graphTgt {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z} {y : Round → X}
    (hT : (table M π k k').tab h = y) {U : Dbs X Z} {P : PublicParameter} {s : Position}
    {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hne : blocks (tweakableHashInput P s.domain pl) ≠ bl M y s)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks (tweakableHashInput P s.domain pl)), e.HeldBy U)
    (hhit : truncateHash (spongeKeccak (spongePerm (h, k, k') π)
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    ∃ t v, graphTgt M y t = some v ∧ Reaches π U truncate160 t v := by
  set x := tweakableHashInput P s.domain pl
  have hlen : (blocks x).length = nBlk s := by
    rw [length_blocks, length_tweak, hpl]
    rfl
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact nBlk_pos s)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil hnil
  refine ⟨absorbTail (spongePerm (h, k, k') π) (blocks x), tgt160 (lab M y s),
    graphTgt_eq_some_iff.2 ⟨s, ?_, ?_, ?_, rfl⟩, ?_⟩
  · refine slotOf_eq_some (b := c) ?_ ⟨P, pl, hpl, by rw [hcl]; rfl⟩
    rw [head?_absorbTail, hcl]
    rfl
  · rw [length_absorbTail, hlen]
  · rw [← absorbTail_bl M hT s]
    exact fun e ↦ hne (absorbTail_injective _ e)
  · have r := reaches_of_agrees π h k k' (out := truncate160) hnil hag (hh hnil)
    rwa [truncate160_eq_tgt160 (x := spongeHash (spongePerm (h, k, k') π) (blocks x)) hhit] at r

variable {Mem : Type} {N : ℕ}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **A structural verifier hit is in the QRPM event**, the byte trace held in the union of the
hardwired and database cells. -/
theorem mem_qrpmBad_of_graphHit {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {y : Round → X} (hT : (table M π k k').tab h = y) {D : DbReg X Z} {W : Hw X Z} {m : Mem}
    (hN : dbGrade W ≤ N) {P : PublicParameter} {s : Position} {pl : HashInput}
    (hpl : pl.length = 20 * slotCount s)
    (hne : tweakableHashInput P s.domain pl ≠ canonicalGraphInput M.P M.ots M.fts s (lab M y))
    (hread : ∀ e ∈ spongeReads π h k k' (blocks (tweakableHashInput P s.domain pl)),
      e.HeldBy (union W D))
    (hhit : truncateHash (spongeKeccak (spongePerm (h, k, k') π)
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    (D, W, m) ∈ qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d := by
  obtain ⟨t, v, ht, hr⟩ := reaches_graphTgt hT hpl (blocks_ne_bl hpl hne) hread hhit
  exact mem_qrpmBad_of_struct hN ht hr

/-- The structural targets do not read the memory, so record ports cost `0`. -/
theorem labelFree_graph {S M' : Type} [Fintype S] [DecidableEq S] [Fintype M'] [DecidableEq M']
    {π : Equiv.Perm (X × Z)} (y : Round → X)
    {covTail : Hw KeccakRate KeccakCapacity → Finset S × M' → List KeccakRate → Bool}
    (hc : ∀ W T T' m, covTail W (T, m) = covTail W (T', m)) :
    _root_.Quantum.Xmss.Assembly.LabelFree KeccakRate KeccakCapacity S M'
      (qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d) :=
  labelFree_qrpmBad (fun _ _ _ _ ↦ rfl) hc

/-! ## Runtime 1 of `Core.graphWin` -/

section frozen

variable {π : Equiv.Perm (X × Z)} {y : Round → X}

theorem keccakOf_toKeccak (φ : Equiv.Perm (X × Z)) (x : HashInput) :
    Spec.keccakOf (Core.toKeccak φ) x = spongeKeccak φ x :=
  keccakOf_sigmaOf φ x

/-- **A verifier hit in runtime 1 is in the QRPM event.** Hardwired cells `frozen M π y f` on the
mask, any sampled `t`: an input at the address of `s` with a payload of `s`'s length, other than
the honest canonical input, whose truncated Keccak-256 under the permutation the honest algorithms
see is the label's, and all of whose reads the union holds. -/
theorem mem_qrpmBad_of_frozenHit {f : JointKey} (hf : Function.Injective (capAt M π y f))
    (t : SpongeKeys X Z) {D : DbReg X Z} {m : Mem} (hN : dbGrade (frozen M π y f) ≤ N)
    {P : PublicParameter} {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hne : tweakableHashInput P s.domain pl ≠ canonicalGraphInput M.P M.ots M.fts s (lab M y))
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)), e.HeldBy (union (frozen M π y f) D))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    (D, frozen M π y f, m) ∈ qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d := by
  rw [keccakOf_toKeccak] at hhit
  exact mem_qrpmBad_of_graphHit (GraphLabels.tab_overwrite M π y hf t) hN hpl hne hread hhit

/-- **Every hit at the address of `s` in runtime 1**: the input is in the QRPM event, or it is the
honest canonical input and the coordinate of `s`'s last round already meets the label's 160 bits.
At an internal position the second case is the honest computation; at a surrogate (`M.ovr s = some
v`) it is the coordinate event `truncate160 (y (lastR s)) = tgt160 v`, of a fixed target. -/
theorem frozenHit_cases {f : JointKey} (hf : Function.Injective (capAt M π y f))
    (t : SpongeKeys X Z) {D : DbReg X Z} {m : Mem} (hN : dbGrade (frozen M π y f) ≤ N)
    {P : PublicParameter} {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)), e.HeldBy (union (frozen M π y f) D))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    (D, frozen M π y f, m) ∈ qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d ∨
      (tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y) ∧
        truncate160 (y (lastR s)) = tgt160 (lab M y s)) := by
  by_cases hc : tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y)
  · refine .inr ⟨hc, ?_⟩
    rw [keccakOf_toKeccak, hc] at hhit
    have e := spongeHash_bl M π (overwrite (frozen M π y f) t).2.1
      (overwrite (frozen M π y f) t).2.2 (overwrite (frozen M π y f) t).1 s
    rw [GraphLabels.tab_overwrite M π y hf t] at e
    exact truncate160_eq_tgt160 (x := y (lastR s)) (by rw [← e]; exact hhit)
  · exact .inl (mem_qrpmBad_of_frozenHit hf t hN hpl hc hread hhit)

/-- **The C1 shape**: at an internal position (`M.ovr s = none`), a distinct input reaching the
truncated Keccak-256 of the canonical input is in the QRPM event. -/
theorem mem_qrpmBad_of_frozenHit_canonical {f : JointKey}
    (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z) {D : DbReg X Z} {m : Mem}
    (hN : dbGrade (frozen M π y f) ≤ N) {P : PublicParameter} {s : Position} (hs : M.ovr s = none)
    {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hne : tweakableHashInput P s.domain pl ≠ canonicalGraphInput M.P M.ots M.fts s (lab M y))
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)), e.HeldBy (union (frozen M π y f) D))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
        (tweakableHashInput P s.domain pl)) =
      truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
        (canonicalGraphInput M.P M.ots M.fts s (lab M y)))) :
    (D, frozen M π y f, m) ∈ qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d := by
  have e := agrees_lab M π (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
    (overwrite (frozen M π y f) t).1 s hs
  rw [GraphLabels.tab_overwrite M π y hf t] at e
  rw [keccakOf_toKeccak (spongePerm (overwrite (frozen M π y f) t) π)
    (canonicalGraphInput M.P M.ots M.fts s (lab M y)), e] at hhit
  exact mem_qrpmBad_of_frozenHit hf t hN hpl hne hread hhit

end frozen

end leanSphincs.QuantumGame.Qrpm.GraphTarget

end
