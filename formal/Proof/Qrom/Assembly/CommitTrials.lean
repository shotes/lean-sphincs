module

public import Proof.Qrom.Assembly.CommitCore
public import Proof.Quantum.StaticWave.GraphCalls
public import Proof.Quantum.Selection.QromAddress
public import Proof.Qrom.Simulate
public import Proof.Spec.Codec
public import Proof.Qrom.Assembly.Graph

@[expose] public section

/-!
# The committed table of honest WOTS+C trials

For fixed graph data `data : PublicData` and public parameter `P`, every one-time key on the path of
a valid (landed) index signs the message the graph labels fix (`PublicData.keyMessage`), so its
trials `GraphSigner.trialInput P data i l c` are fixed inputs, before any table is sampled:

* **The honest trial cells** `trialCells P data cell` (the QROM addresses `trialAddrs P data`, a
  finite type `TrialAddr P data`): all trials of valid keys below the cutoff `2^19`. Trials are
  distinct by `(OtsKey, c)` (`keyTrial_inj`), so there are exactly `#activeKeys · 2^19` of them
  (`card_trialCells`), at most `2^50` for both profiles (`card_trialCells_le`,
  `keyBound_profile_le`).
* **Committed tables** (`Committed`): every valid key has an accepted trial below the cutoff, and no
  other trial below the cutoff carries the 160-bit digest of an accepted trial (`KeyBad`). On a
  committed table the per-key honest selection `selection` (the counter search stopped at `2^19`,
  `GraphSigner.tryWord … (2^19) 0`) succeeds, equals the real search (`2^32` counters,
  `Committed.firstEncoding_limit`), and its digest `pack w` is carried by no other trial of the key
  (`Committed.selection_spec`, `Committed.unique`).
* **Only the table on the trial cells matters** (`committed_congr`, `selection_congr`,
  `encodingsWith_congr`; for tables read through cells, `agreeTrials_tableOf`).
* **The bound** (`prob_not_committed_le`): a uniform table, read through cells separating the
  `66`-byte inputs and projected with constant fibers, fails to be committed with probability at most
  `2^-73`. No union over messages: the messages are fixed by `data`. The QROM digest table:
  `prob_not_committed_xor`.
-/

open Finset ENNReal OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly.Commit

open Security Security.GraphView Concrete Completeness TargetSum leanSphincs.Quantum.Selection
  QuantumBridge StaticWave.GraphSigner

section scheme

variable [Params] (P : PublicParameter) (data : PublicData)

attribute [local irreducible] Prefix.firstEncoding

/-! ### The trials of a key on its honest message -/

/-- Trial `c` of the one-time key `key` on the message the graph labels fix. -/
def keyTrial (key : OtsKey) (c : ℕ) : HashInput :=
  trial P key.1 key.2.1 key.2.2 (data.keyMessage key.1 key.2.1 key.2.2) c

theorem trialInput_val (i : Index) (l : Layer) (c : ℕ) :
    (trialInput P data i l c).val = keyTrial P data (keyAt i l) c := rfl

theorem keyTrial_length (key : OtsKey) (c : ℕ) : (keyTrial P data key c).length = encLength :=
  trial_length P _ _ _ (by rw [hashBytes_eq]; exact Qrom.Graph.keyMessage_length data _ _ _) c

theorem keyTrial_isShort (key : OtsKey) (c : ℕ) : Short.IsShort (keyTrial P data key c) :=
  trial_isShort P _ _ _ (by rw [hashBytes_eq]; exact Qrom.Graph.keyMessage_length data _ _ _) c

/-- **Distinct by `(OtsKey, c)`.** -/
theorem keyTrial_inj {key key' : OtsKey} {c c' : ℕ} (hc : c < selectionCutoff)
    (hc' : c' < selectionCutoff) (h : keyTrial P data key c = keyTrial P data key' c') :
    key = key' ∧ c = c' := by
  have hf := (tweakableInput_injective h).1
  have hd := hashFields_injective (by trivial) (by trivial) hf
  obtain ⟨h1, h2, h3⟩ := HashDomain.encoding.inj hd
  have hk : key = key' := Prod.ext h1 (Prod.ext h2 h3)
  subst hk
  exact ⟨rfl, trial_injOn_cutoff P _ _ _ _ hc hc' h⟩

/-! ### The honest trial cells -/

section cells

variable {α : Type} [DecidableEq α] (cell : HashInput → α)

/-- The cells of the honest trials: valid keys, counters below the cutoff. -/
def trialCells : Finset α :=
  (activeKeys ×ˢ range selectionCutoff).image fun kc => cell (keyTrial P data kc.1 kc.2)

theorem mem_trialCells {z : α} : z ∈ trialCells P data cell ↔
    ∃ i : Index, Landed i ∧ ∃ (l : Layer) (c : ℕ), c < selectionCutoff ∧
      cell (trialInput P data i l c).val = z := by
  simp only [trialCells, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨⟨key, c⟩, ⟨hk, hc⟩, rfl⟩
    obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hk
    exact ⟨i, hi, key.1, c, hc, by rw [trialInput_val, hik]⟩
  · rintro ⟨i, hi, l, c, hc, rfl⟩
    exact ⟨(keyAt i l, c), ⟨keyAt_mem_activeKeys hi l, hc⟩, rfl⟩

theorem trialInput_mem_trialCells {i : Index} (hi : Landed i) (l : Layer) {c : ℕ}
    (hc : c < selectionCutoff) : cell (trialInput P data i l c).val ∈ trialCells P data cell :=
  (mem_trialCells P data cell).2 ⟨i, hi, l, c, hc, rfl⟩

/-- The cells separate the short `66`-byte inputs (the encoding trials). -/
def SeparatesTrials : Prop :=
  ∀ x y : HashInput, Short.IsShort x → Short.IsShort y → x.length = encLength →
    y.length = encLength → cell x = cell y → x = y

variable {cell} in
theorem cell_keyTrial_inj (hcell : SeparatesTrials cell) {key key' : OtsKey} {c c' : ℕ}
    (hc : c < selectionCutoff) (hc' : c' < selectionCutoff)
    (h : cell (keyTrial P data key c) = cell (keyTrial P data key' c')) : key = key' ∧ c = c' :=
  keyTrial_inj P data hc hc' (hcell _ _ (keyTrial_isShort P data key c)
    (keyTrial_isShort P data key' c') (keyTrial_length P data key c)
    (keyTrial_length P data key' c') h)

variable {cell} in
/-- Exactly `#activeKeys · 2^19` honest trial cells. -/
theorem card_trialCells (hcell : SeparatesTrials cell) :
    #(trialCells P data cell) = #activeKeys * selectionCutoff := by
  rw [trialCells, card_image_of_injOn, card_product, card_range]
  rintro ⟨key, c⟩ hkc ⟨key', c'⟩ hkc' h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hkc hkc'
  obtain ⟨rfl, rfl⟩ := cell_keyTrial_inj P data hcell hkc.2 hkc'.2 h
  rfl

/-- At most `2^50` honest trial cells when there are at most `2^31` active keys. -/
theorem card_trialCells_le (hkeys : keyBound ≤ 2 ^ 31) : #(trialCells P data cell) ≤ 2 ^ 50 :=
  calc #(trialCells P data cell) ≤ #(activeKeys ×ˢ range selectionCutoff) := card_image_le
    _ = #activeKeys * selectionCutoff := by rw [card_product, card_range]
    _ ≤ 2 ^ 31 * 2 ^ 19 := Nat.mul_le_mul (card_activeKeys_le.trans hkeys) le_rfl
    _ = 2 ^ 50 := by norm_num

end cells

/-! ### Committed tables -/

/-- The values the table `f` gives the trials of the key `keyAt i l`. -/
def trialValues (f : QueryImpl HashSpec Id) (i : Index) (l : Layer) : ℕ → HashOutput :=
  fun c => f (trialInput P data i l c).val

/-- **A committed table**: every valid key has an accepted trial below the cutoff, and no trial of
the key below the cutoff other than an accepted one carries its digest. -/
def Committed (f : QueryImpl HashSpec Id) : Prop :=
  ∀ i : Index, Landed i → ∀ l : Layer, ¬KeyBad selectionCutoff (trialValues P data f i l)

/-- Not committed: some active key is bad on its honest trials. -/
theorem not_committed_iff (f : QueryImpl HashSpec Id) : ¬Committed P data f ↔
    ∃ key ∈ activeKeys, KeyBad selectionCutoff fun c => f (keyTrial P data key c) := by
  unfold Committed
  simp only [not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨i, hi, l, hb⟩
    exact ⟨keyAt i l, keyAt_mem_activeKeys hi l, hb⟩
  · rintro ⟨key, hk, hb⟩
    obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hk
    refine ⟨i, hi, key.1, ?_⟩
    show KeyBad _ fun c => f (keyTrial P data (keyAt i key.1) c)
    rw [hik]
    exact hb

/-- Two tables agree on all honest trials. -/
def AgreeTrials (f f' : QueryImpl HashSpec Id) : Prop :=
  ∀ i : Index, Landed i → ∀ (l : Layer) (c : ℕ), c < selectionCutoff →
    f (trialInput P data i l c).val = f' (trialInput P data i l c).val

theorem agreeTrials_tableOf {α : Type} [DecidableEq α] (cell : HashInput → α)
    {H H' : α → HashOutput} (h : ∀ z ∈ trialCells P data cell, H z = H' z) :
    AgreeTrials P data (tableOf cell H) (tableOf cell H') :=
  fun _ hi l _ hc => h _ (trialInput_mem_trialCells P data cell hi l hc)

/-- **Committedness reads the table only at the honest trials.** -/
theorem committed_congr {f f' : QueryImpl HashSpec Id} (h : AgreeTrials P data f f') :
    Committed P data f ↔ Committed P data f' :=
  forall₂_congr fun i hi => forall_congr' fun l =>
    not_congr (keyBad_congr fun c hc => h i hi l c hc)

/-! ### The counter search -/

section first

variable (f : QueryImpl HashSpec Id) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
  (msg : HashInput)

/-- The search returns the first accepted counter of its range. -/
theorem firstEncoding_some : ∀ (n s : ℕ) {r : Counter × Encoding},
    Prefix.firstEncoding f P lay tree leaf msg n s = some r →
    ∃ c, s ≤ c ∧ c < s + n ∧ ∃ w, r = (BitVec.ofNat counterBits c, w) ∧
      decodeOutput (f (trial P lay tree leaf msg c)) = some w ∧
      ∀ c', s ≤ c' → c' < c → decodeOutput (f (trial P lay tree leaf msg c')) = none
  | 0, s, r, h => by simp [Prefix.firstEncoding] at h
  | n + 1, s, r, h => by
      unfold Prefix.firstEncoding at h
      rw [eval_encode] at h
      split at h
      · rename_i w hw
        cases h
        exact ⟨s, le_rfl, by omega, w, rfl, hw, fun c' h1 h2 => absurd h2 (by omega)⟩
      · rename_i hnone
        obtain ⟨c, h1, h2, w, hr, hw, hfirst⟩ := firstEncoding_some n (s + 1) h
        refine ⟨c, by omega, by omega, w, hr, hw, fun c' hc1 hc2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hc1 with rfl | hlt
        · exact hnone
        · exact hfirst c' hlt hc2

/-- The search succeeds if some counter of its range is accepted. -/
theorem firstEncoding_isSome_of : ∀ (n s c : ℕ), s ≤ c → c < s + n →
    (decodeOutput (f (trial P lay tree leaf msg c))).isSome →
    (Prefix.firstEncoding f P lay tree leaf msg n s).isSome
  | 0, _, _, h1, h2, _ => absurd h2 (by omega)
  | n + 1, s, c, h1, h2, h => by
      unfold Prefix.firstEncoding
      rw [eval_encode]
      split
      · rfl
      · rename_i hnone
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · have hn : decodeOutput (f (trial P lay tree leaf msg s)) = none := hnone
          rw [hn] at h
          exact absurd h (by simp)
        · exact firstEncoding_isSome_of n (s + 1) c hlt (by omega) h

/-- A successful search keeps its result with more attempts. -/
theorem firstEncoding_extend : ∀ (a b s : ℕ), a ≤ b →
    (Prefix.firstEncoding f P lay tree leaf msg a s).isSome →
    Prefix.firstEncoding f P lay tree leaf msg b s = Prefix.firstEncoding f P lay tree leaf msg a s
  | 0, _, _, _, h => by simp [Prefix.firstEncoding] at h
  | a + 1, 0, _, hab, _ => absurd hab (by omega)
  | a + 1, b + 1, s, hab, h => by
      unfold Prefix.firstEncoding at h ⊢
      split
      · rfl
      · rename_i hnone
        rw [hnone] at h
        exact firstEncoding_extend a b (s + 1) (by omega) h

end first

/-- The search reads the table only at the counters of its range. -/
theorem firstEncoding_congr_trials {f f' : QueryImpl HashSpec Id} (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (msg : HashInput) : ∀ (n s : ℕ),
    (∀ c, s ≤ c → c < s + n → f (trial P lay tree leaf msg c) = f' (trial P lay tree leaf msg c)) →
    Prefix.firstEncoding f P lay tree leaf msg n s = Prefix.firstEncoding f' P lay tree leaf msg n s
  | 0, _, _ => by simp only [Prefix.firstEncoding]
  | n + 1, s, h => by
      unfold Prefix.firstEncoding
      rw [eval_encode, eval_encode]
      have e : f (Wots.encodingInput P lay tree leaf msg (BitVec.ofNat counterBits s)) =
          f' (Wots.encodingInput P lay tree leaf msg (BitVec.ofNat counterBits s)) :=
        h s le_rfl (by omega)
      rw [e, firstEncoding_congr_trials lay tree leaf msg n (s + 1)
        fun c h1 h2 => h c (by omega) (by omega)]

theorem selectionCutoff_le_limit : selectionCutoff ≤ encodingAttemptLimit := by
  unfold selectionCutoff encodingAttemptLimit
  exact Nat.pow_le_pow_right (by decide) (by decide)

/-! ### The per-key honest selection -/

/-- **The honest selection of the key `keyAt i l`**: its counter search on the message the graph
labels fix, stopped after `2^19` counters. -/
noncomputable def selection (f : QueryImpl HashSpec Id) (i : Index) (l : Layer) :
    Option (Counter × Encoding) :=
  Prefix.firstEncoding f P l (treeIndexAt i l) (leafIndexAt i l)
    (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) selectionCutoff 0

/-- The signer's call program for a layer computes the selection. -/
theorem eval_tryWord_selection (f : QueryImpl HashSpec Id) (i : Index) (l : Layer) :
    (tryWord P data i l selectionCutoff 0).eval (answer f) = selection P data f i l :=
  eval_tryWord P data f i l selectionCutoff 0

/-- **The selection reads the table only at the honest trials.** -/
theorem selection_congr {f f' : QueryImpl HashSpec Id} (h : AgreeTrials P data f f') {i : Index}
    (hi : Landed i) (l : Layer) : selection P data f i l = selection P data f' i l :=
  firstEncoding_congr_trials P _ _ _ _ selectionCutoff 0 fun c _ hc => h i hi l c (by omega)

/-- The layer searches of a valid index read the table only at the honest trials. -/
theorem encodingsWith_congr {f f' : QueryImpl HashSpec Id} (h : AgreeTrials P data f f')
    {i : Index} (hi : Landed i) :
    encodingsWith selectionCutoff f P data i = encodingsWith selectionCutoff f' P data i := by
  unfold encodingsWith
  congr 1
  funext l
  exact selection_congr P data h hi l

section committed

variable {P data} {f : QueryImpl HashSpec Id}

/-- **On a committed table the selection succeeds, at the first accepted counter `c`, and its digest
`pack w` is carried by no other trial of the key below the cutoff.** -/
theorem Committed.selection_spec (hc : Committed P data f) {i : Index} (hi : Landed i)
    (l : Layer) :
    ∃ c < selectionCutoff, ∃ w, selection P data f i l = some (BitVec.ofNat counterBits c, w) ∧
      decodeOutput (f (trialInput P data i l c).val) = some w ∧
      (∀ c' < c, decodeOutput (f (trialInput P data i l c').val) = none) ∧
      ∀ c' < selectionCutoff, c' ≠ c → truncateHash (f (trialInput P data i l c').val) ≠ pack w := by
  have hb := hc i hi l
  simp only [KeyBad, not_or] at hb
  obtain ⟨hrej, hclash⟩ := hb
  have hex : ∃ c < selectionCutoff, (decodeOutput (trialValues P data f i l c)).isSome := by
    by_contra hno
    exact hrej fun c hc => by
      by_contra hne
      exact hno ⟨c, hc, Option.isSome_iff_ne_none.2 hne⟩
  obtain ⟨c0, hc0, hs0⟩ := hex
  have hsome := firstEncoding_isSome_of P f l (treeIndexAt i l) (leafIndexAt i l)
    (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) selectionCutoff 0 c0 (Nat.zero_le _)
    (by omega) hs0
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨c, -, hcL, w, rfl, hw, hfirst⟩ := firstEncoding_some P f l _ _ _ selectionCutoff 0 hr
  exact ⟨c, by omega, w, hr, hw, fun c' h' => hfirst c' (Nat.zero_le _) h',
    fun c' hc' hne ht => hclash ⟨c, by omega, c', hc', Ne.symm hne, w, hw, ht⟩⟩

/-- On a committed table the selected codeword is accepted at one counter below the cutoff only. -/
theorem Committed.unique (hc : Committed P data f) {i : Index} (hi : Landed i) (l : Layer)
    {k : Counter} {w : Encoding} (hs : selection P data f i l = some (k, w))
    {c' : ℕ} (hc' : c' < selectionCutoff)
    (hw : decodeOutput (f (trialInput P data i l c').val) = some w) :
    BitVec.ofNat counterBits c' = k := by
  obtain ⟨c₀, -, w₀, hs₀, -, -, hother⟩ := hc.selection_spec hi l
  rw [hs] at hs₀
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₀)
  by_cases hne : c' = c₀
  · rw [hne]
  · exact absurd (truncateHash_of_decode hw) (hother c' hc' hne)

/-- On a committed table every valid key is good for its graph message. -/
theorem Committed.keyGood (hc : Committed P data f) {i : Index} (hi : Landed i) (l : Layer) :
    KeyGood f P l (treeIndexAt i l) (leafIndexAt i l)
      (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) := by
  obtain ⟨c, -, w, hs, -⟩ := hc.selection_spec hi l
  show (selection P data f i l).isSome
  rw [hs]
  rfl

/-- On a committed table the real counter search (`2^32` attempts) is the selection. -/
theorem Committed.firstEncoding_limit (hc : Committed P data f) {i : Index} (hi : Landed i)
    (l : Layer) :
    Prefix.firstEncoding f P l (treeIndexAt i l) (leafIndexAt i l)
      (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) encodingAttemptLimit 0 =
      selection P data f i l :=
  firstEncoding_extend P f _ _ _ _ _ _ 0 selectionCutoff_le_limit (hc.keyGood hi l)

/-- On a committed table the layer searches of a valid index are the stopped ones. -/
theorem Committed.encodingsWith_limit (hc : Committed P data f) {i : Index} (hi : Landed i) :
    encodingsWith encodingAttemptLimit f P data i = encodingsWith selectionCutoff f P data i := by
  unfold encodingsWith
  congr 1
  funext l
  exact hc.firstEncoding_limit hi l

end committed

/-! ### The bound -/

/-- **The committed-table bound.** A uniform table `G : α → β`, read at the cell of an input and
projected to its first `256` bits with `F` values per output, is not committed with probability at
most `2^-73`, whenever there are at most `2^31` active keys. -/
theorem prob_not_committed_le {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] [SampleableType (α → β)] (cell : HashInput → α) (hcell : SeparatesTrials cell)
    (proj : β → HashOutput) (F : ℕ) (hfib : ∀ y, #{s | proj s = y} = F)
    (hkeys : keyBound ≤ 2 ^ 31) :
    Pr{let G ← $ᵗ (α → β)}[¬Committed P data (tableOf cell fun z => proj (G z))] ≤
      ((2 : ℝ≥0∞) ^ 73)⁻¹ := by
  have hq : ∀ G : α → β, ¬Committed P data (tableOf cell fun z => proj (G z)) →
      ∃ key ∈ activeKeys, KeyBad selectionCutoff fun c => proj (G (cell (keyTrial P data key c))) := by
    intro G hG
    rw [not_committed_iff] at hG
    obtain ⟨key, hk, hb⟩ := hG
    refine ⟨key, hk, (keyBad_congr fun c _ => ?_).1 hb⟩
    rfl
  refine (prob_mono_uniform hq).trans ?_
  refine (prob_exists_keyBad_le proj F hfib activeKeys
    (fun key c => cell (keyTrial P data key c)) ?_).trans ?_
  · exact fun _ _ c hc c' hc' h => (cell_keyTrial_inj P data hcell hc hc' h).2
  · exact budget_le (card_activeKeys_le.trans hkeys)

/-! ### The QROM digest table -/

/-- The honest trial addresses. -/
def trialAddrs : Finset Address := trialCells P data address

/-- The honest trial addresses as a finite type. -/
abbrev TrialAddr := {a : Address // a ∈ trialAddrs P data}

theorem separates_address : SeparatesTrials address :=
  fun x y hx hy _ _ h => address_inj_short x y hx hy h

theorem card_trialAddrs : #(trialAddrs P data) = #activeKeys * selectionCutoff :=
  card_trialCells P data separates_address

theorem card_trialAddr_le (hkeys : keyBound ≤ 2 ^ 31) : Fintype.card (TrialAddr P data) ≤ 2 ^ 50 := by
  rw [Fintype.card_coe]
  exact card_trialCells_le P data address hkeys

theorem xorTable_eq (H : Digests) : xorTable H = tableOf address fun z => Graph.out (H z) := rfl

theorem card_out_fiber (y : HashOutput) :
    #{s : _root_.Quantum.Qrom.DigestResponse | Graph.out s = y} = 1 := by
  rw [card_eq_one]
  refine ⟨bitsEquiv 256 y, ?_⟩
  rw [eq_singleton_iff_unique_mem]
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨(bitsEquiv 256).symm_apply_apply y, fun s hs => ?_⟩
  rw [← hs]
  exact ((bitsEquiv 256).apply_symm_apply s).symm

/-- **QROM**: the uniform digest table is not committed with probability at most `2^-73`. -/
theorem prob_not_committed_xor [SampleableType Digests] (hkeys : keyBound ≤ 2 ^ 31) :
    Pr{let H ← $ᵗ Digests}[¬Committed P data (xorTable H)] ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  prob_not_committed_le P data address separates_address Graph.out 1 card_out_fiber hkeys

/-- Off the honest trial addresses the digest table does not affect committedness. -/
theorem committed_congr_xor {H H' : Digests} (h : ∀ a ∈ trialAddrs P data, H a = H' a) :
    Committed P data (xorTable H) ↔ Committed P data (xorTable H') :=
  committed_congr P data (agreeTrials_tableOf P data address fun z hz => congrArg Graph.out (h z hz))

/-- Off the honest trial addresses the digest table does not affect the selections. -/
theorem selection_congr_xor {H H' : Digests} (h : ∀ a ∈ trialAddrs P data, H a = H' a)
    {i : Index} (hi : Landed i) (l : Layer) :
    selection P data (xorTable H) i l = selection P data (xorTable H') i l :=
  selection_congr P data (agreeTrials_tableOf P data address fun z hz => congrArg Graph.out (h z hz)) hi l

end scheme

/-! ### The two profiles -/

/-- Both profiles have at most `2^31` active keys. -/
theorem keyBound_profile_le (p : Spec.Profile) : @keyBound p.params ≤ 2 ^ 31 := by
  cases p
  · show @keyBound standardUsersKey ≤ 2 ^ 31
    rw [keyBound_standard]
    norm_num
  · show @keyBound automatedUsersKey ≤ 2 ^ 31
    rw [keyBound_automated]
    norm_num

/-- **QROM, per profile.** -/
theorem prob_not_committed_xor_profile (p : Spec.Profile) [SampleableType Digests] :
    letI := p.params
    ∀ (P : PublicParameter) (data : PublicData),
      Pr{let H ← $ᵗ Digests}[¬Committed P data (xorTable H)] ≤ ((2 : ℝ≥0∞) ^ 73)⁻¹ :=
  letI := p.params
  fun P data => prob_not_committed_xor P data (keyBound_profile_le p)

/-- At most `2^50` honest trial addresses, per profile. -/
theorem card_trialAddr_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (P : PublicParameter) (data : PublicData), Fintype.card (TrialAddr P data) ≤ 2 ^ 50 :=
  letI := p.params
  fun P data => card_trialAddr_le P data (keyBound_profile_le p)

end leanSphincs.QuantumGame.Qrom.Assembly.Commit

end
