module

public import Proof.Qrpm.Assembly.FixedTrialInj
public import Proof.Qrpm.Assembly.ShadowEvent

@[expose] public section

/-!
# The mixed structural target: graph positions and WOTS+C encodings

`mixed M y sel` is a structural target of `Event.qrpmBad` on tails `List X`. It is the graph target
`GraphTarget.graphTgt M y` first, else the **encoding target** `encTgt160`:

* **Openings** (`EncOpen`): a tail `t` opens the input `x` of the key `K` when `t = blocks x` for a
  66-byte encoding cell `x` of `K` under `M.P` (`Qrom.Assembly.EncCell`) that is no static trial
  (`IsTrial`, the `FixedTrial.trials` at the graph's public data). The opening of a tail is unique
  (`EncOpen.unique`); its target is the selection's Enc digest `encDigest sel K (address x)`, as
  160 bits (`dig160`).
* **Priority** (`mixed_of_graphTgt`, `qrpmBad_graph_subset`): every graph target is kept, so every
  graph hit is in the mixed event. Openings carry no graph target (`graphTgt_of_encOpen`).
* **Encoding hits enter the event** (`mem_qrpmBad_of_encHit`, `mem_qrpmBad_of_encodingMatch`): a
  nonstatic opening whose actual 160-bit output is its Enc digest, with all reads held in the
  union, is in the event. A WOTS+C `EncodingMatch` gives such a hit when the selection memory knows
  the key's honest selection (`encHit_of_match`); on a committed table no hitting opening is static
  (`not_isTrial_of_hit`, from `Commit.staticSel_spec`).
* **No target** at digest tails (`mixed_hmsg`, `mixed_pairTail`), at the trial singletons
  (`mixed_trial`) and at the honest structural prefixes (`mixed_take_honTail`, `mixed_honPrefix`).
* **No coverage tail** among trials (`pairTail_trial`) and honest structural prefixes
  (`pairTail_take_honTail`) when the digest parameter is apart from the first address bytes of the
  multi-round positions (`ParamApart`).
-/

namespace leanSphincs.QuantumGame.Qrpm.MixedTarget

open Finset
open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
  leanSphincs.Security.GraphView Concrete Completeness TargetSum leanSphincs.Quantum.Selection
  StaticWave.GraphSigner
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths Event GraphTarget FixedTrial
open leanSphincs.QuantumGame.Qrom.Assembly.Commit

variable [Params]

/-! ## Digests as 160 bits -/

/-- The 160 bits of a digest. -/
def dig160 (d : Digest) : Bits 160 := bitsEquiv 160 (d.extractLsb' 0 160)

theorem dig160_truncateHash (v : HashOutput) : dig160 (truncateHash v) = tgt160 v := by
  refine congrArg (bitsEquiv 160) (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  have hd : i < digestBits := by rw [digestBits, hashBytes_eq]; omega
  simp only [truncateHash, BitVec.getLsbD_extractLsb', hi, hd, decide_true, Bool.true_and,
    Nat.zero_add]

/-- **A truncated output equal to a digest is its 160 bits.** -/
theorem truncate160_eq_dig160 {x : X} {d : Digest} (h : truncateHash (out256 x) = d) :
    truncate160 x = dig160 d := by
  subst h
  rw [← truncate_out256]
  exact (dig160_truncateHash (out256 x)).symm

/-! ## One-block tails -/

/-- The tail of a one-block message is the message. -/
theorem absorbTail_of_length_one (φ : Equiv.Perm (X × Z)) {m : List X} (hm : m.length = 1) :
    absorbTail φ m = m := by
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hm
  have hh := head?_absorbTail φ [b]
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 (length_absorbTail φ [b])
  rw [hc] at hh ⊢
  simpa using hh

/-! ## Static trials and openings -/

/-- `x` is a static WOTS+C trial of `(P, data)`: an active key's trial below the cutoff. -/
def IsTrial (P : PublicParameter) (data : PublicData) (x : HashInput) : Prop :=
  ∃ q ∈ trials, x = keyTrial P data q.1 q.2

/-- **`t` opens the encoding input `x` of the key `K`**: `t` is the block list of `x`, a 66-byte
encoding cell of `K` under `P` that is no static trial of `(P, data)`. -/
def EncOpen (P : PublicParameter) (data : PublicData) (t : List X) (K : OtsKey)
    (x : HashInput) : Prop :=
  blocks x = t ∧ x.length = 66 ∧ Qrom.Assembly.EncCell P K (address x) ∧ ¬IsTrial P data x

variable {P : PublicParameter} {data : PublicData} {t : List X} {K : OtsKey} {x : HashInput}
  {M : Mat} {y : Round → X}

/-- **The opening of a tail is unique.** -/
theorem EncOpen.unique {K' : OtsKey} {x' : HashInput} (h : EncOpen P data t K x)
    (h' : EncOpen P data t K' x') : K = K' ∧ x = x' := by
  obtain ⟨hb, hl, hK, -⟩ := h
  obtain ⟨hb', hl', hK', -⟩ := h'
  obtain rfl := blocks_inj (hl.trans hl'.symm) (hb.trans hb'.symm)
  exact ⟨Qrom.Assembly.encCell_unique hK hK', rfl⟩

theorem EncOpen.eq_tweak (h : EncOpen P data t K x) :
    ∃ pl, x = tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) pl := by
  obtain ⟨-, hl, ⟨msg, c, hm, he⟩, -⟩ := h
  exact ⟨_, address_inj (by omega)
    ((Qrom.Assembly.length_encInput P K c hm).le.trans (by norm_num)) he⟩

theorem EncOpen.length (h : EncOpen P data t K x) : t.length = 1 := by
  rw [← h.1, length_blocks, h.2.1]

/-- **The first block of an opening opens no structural position.** -/
theorem EncOpen.not_slotHead (h : EncOpen P data t K x) {b : X} (hb : t.head? = some b)
    (s : Position) : ¬SlotHead s b := by
  rintro ⟨P', pl', -, hhead⟩
  obtain ⟨pl, hx⟩ := h.eq_tweak
  have e : (blocks (tweakableHashInput P' s.domain pl')).head? =
      (blocks (tweakableHashInput P (.encoding K.1 K.2.1 K.2.2) pl)).head? := by
    rw [hhead, ← hb, ← h.1, hx]
  have hd := hashFields_injective (right := .encoding K.1 K.2.1 K.2.2)
    (Position.domain_inRange s) trivial (tweak_head_inj e).1
  cases s <;> simp [Position.domain] at hd

/-- **An opening carries no graph target.** -/
theorem graphTgt_of_encOpen (h : EncOpen P data t K x) (M : Mat) (y : Round → X) :
    graphTgt M y t = none := by
  obtain ⟨pl, hx⟩ := h.eq_tweak
  exact graphTgt_encoding (M := M) y P K.1 K.2.1 K.2.2 pl (by rw [← h.1, hx])

/-! ## The encoding target -/

open scoped Classical in
/-- **The encoding target of a tail**: at the opening `x` of the key `K`, the selection's Enc
digest of `x`'s cell, as 160 bits. -/
noncomputable def encTgt160 (P : PublicParameter) (data : PublicData)
    (sel : Qrom.Assembly.SelMem) (t : List X) : Option (Bits 160) :=
  if h : ∃ K x, EncOpen P data t K x then
    (Qrom.Assembly.encDigest sel h.choose (address h.choose_spec.choose)).map dig160
  else none

variable {sel : Qrom.Assembly.SelMem}

theorem encTgt160_of_encOpen (h : EncOpen P data t K x) :
    encTgt160 P data sel t = (Qrom.Assembly.encDigest sel K (address x)).map dig160 := by
  have hex : ∃ K x, EncOpen P data t K x := ⟨K, x, h⟩
  unfold encTgt160
  rw [dite_eq_left hex]
  obtain ⟨e1, e2⟩ := hex.choose_spec.choose_spec.unique h
  rw [← e1, ← e2]

theorem encTgt160_eq_none (h : ∀ K x, ¬EncOpen P data t K x) : encTgt160 P data sel t = none := by
  unfold encTgt160
  exact dite_eq_right fun hex ↦ absurd hex fun ⟨K, x, hK⟩ ↦ h K x hK

/-! ## The mixed target -/

/-- **The mixed structural target**: the graph target first, else the encoding target of the
openings under `M.P` beside the static trials of the graph's public data. -/
noncomputable def mixed (M : Mat) (y : Round → X) (sel : Qrom.Assembly.SelMem) (t : List X) :
    Option (Bits 160) :=
  (graphTgt M y t).or (encTgt160 M.P (GraphView.publicData (lab M y)) sel t)

/-- **Priority**: every graph target is a mixed target. -/
theorem mixed_of_graphTgt {v : Bits 160} (h : graphTgt M y t = some v) :
    mixed M y sel t = some v := by
  rw [mixed, h, Option.some_or]

theorem mixed_of_graphTgt_none (h : graphTgt M y t = none) :
    mixed M y sel t = encTgt160 M.P (GraphView.publicData (lab M y)) sel t := by
  rw [mixed, h, Option.none_or]

theorem mixed_eq_none_iff : mixed M y sel t = none ↔
    graphTgt M y t = none ∧ encTgt160 M.P (GraphView.publicData (lab M y)) sel t = none := by
  unfold mixed
  cases graphTgt M y t <;> simp

/-- **The target of an opening** is the selection's Enc digest of its cell. -/
theorem mixed_of_encOpen (h : EncOpen M.P (GraphView.publicData (lab M y)) t K x) :
    mixed M y sel t = (Qrom.Assembly.encDigest sel K (address x)).map dig160 := by
  rw [mixed_of_graphTgt_none (graphTgt_of_encOpen h M y), encTgt160_of_encOpen h]

variable {N : ℕ} {Mem : Type}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **The graph event is in the mixed event.** -/
theorem qrpmBad_graph_subset (π : Equiv.Perm (X × Z)) :
    qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d ⊆
      qrpmBad π N (fun _ _ ↦ mixed M y sel) covTail d := by
  rintro ⟨D, W, m⟩ (⟨hN, hb⟩ | h)
  · exact .inl ⟨hN, targetBad_mono (fun _ _ ht ↦ mixed_of_graphTgt ht) hb⟩
  · exact .inr h

theorem shadowBad_graph_subset (π : Equiv.Perm (X × Z)) (F : Hw KeccakRate KeccakCapacity) :
    Shadow.shadowBad π N F (fun _ _ ↦ graphTgt M y) covTail d ⊆
      Shadow.shadowBad π N F (fun _ _ ↦ mixed M y sel) covTail d := by
  rintro ⟨D, W, m⟩ hx
  rw [Shadow.mem_shadowBad_iff] at hx ⊢
  exact qrpmBad_graph_subset π hx

/-! ## Encoding hits -/

/-- **An encoding hit is a tail reaching its mixed target**: a nonstatic opening `x` of `K` whose
truncated actual output is the selection's Enc digest of its cell, all of whose reads `U` holds. -/
theorem reaches_mixed_of_encHit {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {U : Dbs X Z} (hx : EncOpen M.P (GraphView.publicData (lab M y)) (blocks x) K x)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy U)
    (hhit : Qrom.Assembly.encDigest sel K (address x) =
      some (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x))) :
    ∃ t v, mixed M y sel t = some v ∧ Reaches π U truncate160 t v := by
  have hl := hx.length
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [hl]; exact Nat.one_pos)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  refine ⟨blocks x, dig160 (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x)), ?_, ?_⟩
  · rw [mixed_of_encOpen hx, hhit, Option.map_some]
  · have r := reaches_of_agrees π h k k' (out := truncate160) hnil hag (hh hnil)
    have e : truncate160 (spongeHash (spongePerm (h, k, k') π) (blocks x)) =
        dig160 (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x)) :=
      truncate160_eq_dig160 rfl
    rwa [absorbTail_of_length_one _ hl, e] at r

/-- **An encoding hit is in the QRPM event of the mixed target**, the byte trace held in the union
of the hardwired and database cells. -/
theorem mem_qrpmBad_of_encHit {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {D : DbReg X Z} {W : Hw X Z} {m : Mem} (hN : dbGrade W ≤ N)
    (hx : EncOpen M.P (GraphView.publicData (lab M y)) (blocks x) K x)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy (union W D))
    (hhit : Qrom.Assembly.encDigest sel K (address x) =
      some (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x))) :
    (D, W, m) ∈ qrpmBad π N (fun _ _ ↦ mixed M y sel) covTail d := by
  obtain ⟨t, v, ht, hr⟩ := reaches_mixed_of_encHit hx hread hhit
  exact mem_qrpmBad_of_struct hN ht hr

/-- **No hitting opening is static** on a committed table, under any memory agreeing with the static
one on the active keys: a static trial hitting its key's Enc digest would be a co-hit of the first
accepted trial (`Commit.staticSel_spec`). -/
theorem not_isTrial_of_hit {f : QueryImpl HashSpec Id} (hc : Committed P data f)
    (hsel : ∀ K ∈ activeKeys, sel K = staticSel P data f K)
    (hK : Qrom.Assembly.EncCell P K (address x))
    (hhit : Qrom.Assembly.encDigest sel K (address x) = some (truncateHash (f x))) :
    ¬IsTrial P data x := by
  rintro ⟨q, hq, rfl⟩
  simp only [trials, mem_product, mem_range] at hq
  obtain ⟨hkey, hcL⟩ := hq
  obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hkey
  have hK' := encCell_trial P data i q.1.1 q.2
  rw [trialInput_val, hik] at hK'
  have hKq : K = q.1 := Qrom.Assembly.encCell_unique hK hK'
  subst hKq
  obtain ⟨c₀, -, w, hs, -, hother⟩ := staticSel_spec hc hi q.1.1
  rw [hik] at hs
  unfold Qrom.Assembly.encDigest at hhit
  rw [hsel _ hkey, hs] at hhit
  dsimp only at hhit
  split at hhit
  · cases hhit
  · rename_i hne
    refine hother q.2 hcL (fun e ↦ hne ?_) ?_
    · rw [e, trialInput_val, hik]
    · rw [trialInput_val, hik]
      exact (Option.some.inj hhit).symm

/-- **A hitting encoding cell on a committed actual table is an opening.** -/
theorem encOpen_of_hit {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    (hc : Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h))
    (hsel : ∀ K ∈ activeKeys,
      sel K = staticSel M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h) K)
    (hx : x.length = 66) (hK : Qrom.Assembly.EncCell M.P K (address x))
    (hhit : Qrom.Assembly.encDigest sel K (address x) =
      some (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x))) :
    EncOpen M.P (GraphView.publicData (lab M y)) (blocks x) K x :=
  ⟨rfl, hx, hK, not_isTrial_of_hit hc hsel hK (by rw [keccakAt, keccakOf_toKeccak]; exact hhit)⟩

/-- **A WOTS+C encoding match is an Enc digest hit** of a 66-byte encoding cell of its trace, when
the memory records the honest selection of the key. -/
theorem encHit_of_match (f : QueryImpl HashSpec Id) {refMsg : HashInput}
    (hrefMsg : refMsg.length = hashBytes) (hsel : sel K = Qrom.Assembly.honestSel P f K refMsg)
    {trace : List HashInput}
    (h : ReferenceChoice.EncodingMatch f P K.1 K.2.1 K.2.2 refMsg trace) :
    ∃ x ∈ trace, x.length = 66 ∧ Qrom.Assembly.EncCell P K (address x) ∧
      Qrom.Assembly.encDigest sel K (address x) = some (truncateHash (f x)) := by
  obtain ⟨msg, c, hm, hex, hmem, hout, -⟩ := h
  have hl := Qrom.Assembly.length_encInput P K c hm
  refine ⟨_, hmem, hl, ⟨msg, c, hm, rfl⟩, ?_⟩
  unfold Qrom.Assembly.encDigest
  rw [hsel, Qrom.Assembly.honestSel]
  unfold ReferenceChoice.exemptInput at hex
  unfold ReferenceChoice.target ReferenceChoice.word at hout
  cases hs : ReferenceChoice.selection f P K.1 K.2.1 K.2.2 refMsg with
  | none =>
    rw [hs] at hout
    simp only [Option.map_none, Option.getD_none] at hout ⊢
    rw [hout]
  | some pair =>
    rw [hs] at hout hex
    simp only [Option.map_some, Option.getD_some] at hout hex ⊢
    have hne : address (Wots.encodingInput P K.1 K.2.1 K.2.2 msg c) ≠
        address (Wots.encodingInput P K.1 K.2.1 K.2.2 refMsg pair.1) := fun he ↦ by
      have hl' := Qrom.Assembly.length_encInput P K pair.1 hrefMsg
      exact hex (congrArg some (address_inj (hl.le.trans (by norm_num))
        (hl'.le.trans (by norm_num)) he).symm)
    simp only [hne, ↓reduceIte]
    rw [hout]

/-- **A nonstatic WOTS+C encoding match is in the QRPM event of the mixed target**: on a committed
actual table, a memory agreeing with the static one on the active keys and recording the honest
selection of the key, with the reads of the trace held in the union. -/
theorem mem_qrpmBad_of_encodingMatch {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {D : DbReg X Z} {W : Hw X Z} {m : Mem} (hN : dbGrade W ≤ N)
    (hc : Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h))
    (hsel : ∀ K ∈ activeKeys,
      sel K = staticSel M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h) K)
    {refMsg : HashInput} (hrefMsg : refMsg.length = hashBytes)
    (hK : sel K = Qrom.Assembly.honestSel M.P (keccakAt π k k' h) K refMsg)
    {trace : List HashInput}
    (hm : ReferenceChoice.EncodingMatch (keccakAt π k k' h) M.P K.1 K.2.1 K.2.2 refMsg trace)
    (hread : ∀ x ∈ trace, ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy (union W D)) :
    (D, W, m) ∈ qrpmBad π N (fun _ _ ↦ mixed M y sel) covTail d := by
  obtain ⟨x, hmem, hl, hKx, hhit⟩ := encHit_of_match _ hrefMsg hK hm
  rw [keccakAt, keccakOf_toKeccak] at hhit
  exact mem_qrpmBad_of_encHit hN (encOpen_of_hit hc hsel hl hKx hhit) (hread x hmem) hhit

/-- **An encoding hit is in the shadow event** of the virtual register `F`. -/
theorem mem_shadowBad_of_encHit {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {F : Hw X Z} {D : DbReg X Z} {W : Hw X Z} {m : Mem} (hN : dbGrade F ≤ N)
    (hx : EncOpen M.P (GraphView.publicData (lab M y)) (blocks x) K x)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy (union F D))
    (hhit : Qrom.Assembly.encDigest sel K (address x) =
      some (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x))) :
    (D, W, m) ∈ Shadow.shadowBad π N F (fun _ _ ↦ mixed M y sel) covTail d :=
  Shadow.mem_shadowBad_iff.2 (mem_qrpmBad_of_encHit hN hx hread hhit)

/-- **A nonstatic WOTS+C encoding match is in the shadow event** of the virtual register `F`. -/
theorem mem_shadowBad_of_encodingMatch {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z}
    {F : Hw X Z} {D : DbReg X Z} {W : Hw X Z} {m : Mem} (hN : dbGrade F ≤ N)
    (hc : Committed M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h))
    (hsel : ∀ K ∈ activeKeys,
      sel K = staticSel M.P (GraphView.publicData (lab M y)) (keccakAt π k k' h) K)
    {refMsg : HashInput} (hrefMsg : refMsg.length = hashBytes)
    (hK : sel K = Qrom.Assembly.honestSel M.P (keccakAt π k k' h) K refMsg)
    {trace : List HashInput}
    (hm : ReferenceChoice.EncodingMatch (keccakAt π k k' h) M.P K.1 K.2.1 K.2.2 refMsg trace)
    (hread : ∀ x ∈ trace, ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy (union F D)) :
    (D, W, m) ∈ Shadow.shadowBad π N F (fun _ _ ↦ mixed M y sel) covTail d :=
  Shadow.mem_shadowBad_iff.2 (mem_qrpmBad_of_encodingMatch hN hc hsel hrefMsg hK hm hread)

/-! ## Tails without a mixed target -/

variable (y) in
theorem graphTgt_nil : graphTgt M y [] = none := by
  rcases hs : slotOf ([] : List X) with _ | s
  · unfold graphTgt
    rw [hs]
    rfl
  · obtain ⟨b, hb, -⟩ := slotOf_eq_some_iff.1 hs
    cases hb

variable (M y sel) in
theorem mixed_nil : mixed M y sel [] = none := by
  rw [mixed_of_graphTgt_none (graphTgt_nil y)]
  exact encTgt160_eq_none fun K x hx ↦ absurd hx.length (by simp)

variable (M y sel) in
/-- **A digest tail has no mixed target.** -/
theorem mixed_hmsg {t : List X} (P : PublicParameter) (root : Digest) (m : Message)
    (R : Randomness) (ht : t.head? = (blocks (messageDigestInput P root m R)).head?)
    (hl : t.length = 1) : mixed M y sel t = none := by
  rw [mixed_of_graphTgt_none (graphTgt_hmsg y P root m R ht hl)]
  refine encTgt160_eq_none fun K x hx ↦ ?_
  have e := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide)
    (a := x) (b := messageDigestInput P root m R) (by rw [hx.2.1]; omega)
    (by rw [length_hmsg]; omega) (firstBlock_eq_of_head (by rw [hx.1, ht]))).1
  have := congrArg List.length e
  rw [hx.2.1, length_hmsg] at this
  omega

variable (M y sel) in
/-- **The coverage tails carry no mixed target.** -/
theorem mixed_pairTail {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} {t : List X}
    (h : pairTail parameter root signed t = true) : mixed M y sel t = none := by
  obtain ⟨message, randomness, rfl, -⟩ := pairTail_eq_true_iff.1 h
  exact mixed_hmsg M y sel parameter root message randomness rfl (length_blocks_hmsg _ _ _ _)

variable (M y sel) in
/-- **A static trial singleton has no mixed target.** -/
theorem mixed_trial {q : OtsKey × ℕ} (hq : q ∈ trials) :
    mixed M y sel [trialRate M.P (GraphView.publicData (lab M y)) q.1 q.2] = none := by
  rw [← blocks_keyTrial, mixed_of_graphTgt_none (graphTgt_encoding y M.P q.1.1 q.1.2.1 q.1.2.2
    ((GraphView.publicData (lab M y)).keyMessage q.1.1 q.1.2.1 q.1.2.2 ++
      bytesBE 4 (BitVec.ofNat counterBits q.2)) (by rw [keyTrial_eq]))]
  exact encTgt160_eq_none fun K x hx ↦ hx.2.2.2
    ⟨q, hq, blocks_inj (by rw [hx.2.1, keyTrial_length66]) hx.1⟩

variable (M y) in
theorem head?_take_honTail (s : Position) {j : ℕ} (hj : 0 < j) :
    ∃ b, ((honTail M y s).take j).head? = some b ∧ SlotHead s b := by
  obtain ⟨b, hb, hsh⟩ := slotOf_eq_some_iff.1 (slotOf_honTail M y s)
  exact ⟨b, by rw [List.head?_take, ite_eq_right (by omega), hb], hsh⟩

variable (M y sel) in
/-- **An honest structural prefix has no mixed target.** -/
theorem mixed_take_honTail (s : Position) (j : ℕ) :
    mixed M y sel ((honTail M y s).take j) = none := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [List.take_zero]
    exact mixed_nil M y sel
  obtain ⟨b, hb, hsh⟩ := head?_take_honTail M y s hj
  have hg : graphTgt M y ((honTail M y s).take j) = none := by
    by_cases hjl : nBlk s ≤ j
    · rw [List.take_of_length_le (by rw [length_honTail]; exact hjl)]
      exact (graphTgt_eq_none_iff (slotOf_honTail M y s) (length_honTail M y s)).2 rfl
    · exact graphTgt_of_length (slotOf_eq_some hb hsh)
        (by rw [List.length_take, length_honTail]; omega)
  rw [mixed_of_graphTgt_none hg]
  exact encTgt160_eq_none fun K x hx ↦ hx.not_slotHead hb s hsh

variable (M y sel) in
theorem mixed_honPrefix (s : Position) {t : List X} (ht : t <+: honTail M y s) :
    mixed M y sel t = none := by
  rw [List.prefix_iff_eq_take.1 ht]
  exact mixed_take_honTail M y sel s _

/-! ## Tails that are no coverage tails -/

/-- **A one-block input of another length than `H_msg`'s is no digest tail.** -/
theorem pairTail_blocks_of_lt {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} {x : HashInput} (hx : x.length < 136)
    (hne : x.length ≠ 120) : pairTail parameter root signed (blocks x) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨m, R, e, -⟩ := pairTail_eq_true_iff.1 h
  have := congrArg List.length (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) hx
    (by rw [length_hmsg]; omega) (firstBlock_eq_of_head (congrArg List.head? e))).1
  rw [length_hmsg] at this
  exact hne this

/-- **A trial singleton is no digest tail.** -/
theorem pairTail_trial {parameter : PublicParameter} {root : Digest}
    {signed : Message → Randomness → Prop} (P : PublicParameter) (data : PublicData)
    (key : OtsKey) (c : ℕ) : pairTail parameter root signed [trialRate P data key c] = false := by
  rw [← blocks_keyTrial]
  exact pairTail_blocks_of_lt (by rw [keyTrial_length66]; omega) (by rw [keyTrial_length66]; omega)

/-- The digest parameter is apart from the first 20 address bytes of every multi-round
position. -/
def ParamApart (parameter : PublicParameter) : Prop :=
  ∀ s : Position, 1 < nBlk s → (tweakBytes s.domain).take 20 ≠ bytesLE hashBytes parameter

/-- **Equal first blocks of a tweakable and a digest input put the digest parameter at the first
address bytes.** -/
theorem tweak_head_ne_hmsg {P parameter : PublicParameter} {dom : HashDomain} {pl : HashInput}
    {root : Digest} {m : Message} {R : Randomness}
    (hd : (tweakBytes dom).take 20 ≠ bytesLE hashBytes parameter) :
    (blocks (tweakableHashInput P dom pl)).head? ≠
      (blocks (messageDigestInput parameter root m R)).head? := by
  intro h
  have t := Quantum.Layout.take_eq_of_firstBlock_eq (k := 40) (by norm_num)
    (by rw [length_tweak]; omega) (by rw [length_hmsg]; omega) (firstBlock_eq_of_head h)
  have e := congrArg (List.drop 20) t
  rw [List.drop_take, List.drop_take] at e
  have hR : (bytesBE hashBytes R).length = 20 := (bytesBE_length hashBytes R).trans hashBytes_eq
  have h1 : (tweakableHashInput P dom pl).drop 20 = tweakBytes dom ++ pl := by
    simp only [tweakableHashInput, List.append_assoc]
    rw [List.drop_left' (length_bytesP P)]
  have h2 : (messageDigestInput parameter root m R).drop 20 =
      bytesLE hashBytes parameter ++ (bytesLE hashBytes root ++ framedMessage m) := by
    simp only [messageDigestInput, List.append_assoc]
    rw [List.drop_left' hR]
  have hl : 20 ≤ (tweakBytes dom).length := by rw [tweakBytes, fieldBytes_length]; omega
  rw [h1, h2, show 40 - 20 = 20 from rfl, List.take_left' (length_bytesP parameter),
    List.take_append_of_le_length hl] at e
  exact hd e

variable (M y) in
/-- **An honest structural prefix is no digest tail**, the digest parameter apart from the first
address bytes of the multi-round positions. -/
theorem pairTail_take_honTail {parameter : PublicParameter} (hP : ParamApart parameter)
    {root : Digest} {signed : Message → Randomness → Prop} (s : Position) (j : ℕ) :
    pairTail parameter root signed ((honTail M y s).take j) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨m, R, e, -⟩ := pairTail_eq_true_iff.1 h
  have hl := congrArg List.length e
  rw [length_blocks_hmsg, List.length_take, length_honTail] at hl
  have hh : (bl M y s).head? = (blocks (messageDigestInput parameter root m R)).head? := by
    rw [head?_bl, ← e, List.head?_take, ite_eq_right (by omega)]
    simp [honTail, nBlk, List.range_succ_eq_map, xpAt]
  by_cases h1 : nBlk s = 1
  · exact cell_head_ne_hmsg M.P parameter M.ots M.fts h1 (lab M y) root m R hh
  · exact tweak_head_ne_hmsg (hP s (by have := nBlk_pos s; omega)) hh

theorem pairTail_honPrefix {parameter : PublicParameter} (hP : ParamApart parameter)
    {root : Digest} {signed : Message → Randomness → Prop} (s : Position) {t : List X}
    (ht : t <+: honTail M y s) : pairTail parameter root signed t = false := by
  rw [List.prefix_iff_eq_take.1 ht]
  exact pairTail_take_honTail M y hP s _

end leanSphincs.QuantumGame.Qrpm.MixedTarget

end
