module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Stopped.Canonical
public import Proof.Quantum.Stopped.Bytes
public import Proof.GraphView.Pruned
public import Proof.GraphView.Secrets

@[expose] public section

/-!
# The structural table of the QROM digest oracle

The honest key's structural graph (`Security.Position`: WOTS+C chains and public keys, the layers'
tree nodes, FORS leaves, nodes and `T_k`), cut down to the positions the honest key computes
(`PrunedGraph.active`, `Act`), as a ranked table (`Stopped.RankedTable`) of the actual digest oracle
`H : Address → DigestResponse` of the QROM games: a 256-bit XOR response on the bounded encoding
`address` of the byte input.

* `table P ots fts sur`: the cell of `s` is `address` of the canonical input of `s`
  (`Stopped.Canonical.table`'s cell, `cell_eq_canonical`) at the labels `labels sur v`: the
  value `v c` (as a typed output, `out`) at a retained child `c`, the initial label (the surrogate)
  at a pruned one. A position is `sealed` when it reads a secret chain start or FORS leaf secret
  (`keyed`) or a pruned child (a surrogate).
* Every honest input has `42 + 20 k` bytes with `k ≤ 40` (`length_input`, `length_input_le`): at
  most 842, where `address` is injective, so **slots are injective**: equal cells are at the same
  position (`eq_of_cell_eq`) and carry the same truncated child values (`truncate_eq_of_cell_eq`).
* **Secret-free decoding.** The table's address map `posOf` reads the position off the encoded input
  alone (`posOf_cell`); `slotBytes z k` is the `k`-th 20-byte payload slot of `z`.
* **Carried values.** The cell of `s` carries at each dependency `c` the low 20 bytes of its value
  (`carriedBytes_cell`); `carry z c` collects the values compatible with the input `z`
  (`mem_carry`), at most `2^96` of the `2^256` (`card_carry_le`). A sealed cell carries its secret
  (`slotBytes_chain_zero`, `slotBytes_fleaf`) or a surrogate (`slotBytes_pruned`).
* **Digest separation.** An input of at most 842 bytes whose length is not `42 + 20 k` addresses no
  position (`addr_address_eq_none`): the `H_msg` inputs (120 bytes, `hmsg_free`, typed
  `messageDigest_free`), the `PRF_msg` inputs (112 bytes, `prf_free`) and the WOTS+C encoding inputs
  (66 bytes, `encoding_free`).
* **The sampled table law** in the games' averages (`avg_tab_joint`, `avg_tab`).
* **Unique predecessor** on the actual chain: a positive-step chain cell depends on its previous
  step alone and is hidden exactly when that step is secret (`deps_chain`, `hiddenCell_chain_iff`).
-/

namespace leanSphincs.QuantumGame.Qrom.Graph

open Security Security.Graph Security.PrunedGraph Concrete Completeness QuantumBridge
  _root_.Quantum.Qrom Stopped
open scoped ENNReal

variable [Params]

noncomputable instance activeDecidable : DecidablePred (active : Position → Prop) :=
  Classical.decPred _

/-- The retained structural positions of the honest key. -/
abbrev Act := {s : Position // active s}

/-- A response register as the typed 256-bit hash output. -/
def out (y : DigestResponse) : HashOutput := (bitsEquiv 256).symm y

theorem out_injective : Function.Injective out := (bitsEquiv 256).symm.injective

/-- The labels the honest computation reads: the table values at retained positions, the initial
labels (the surrogates at the boundary) elsewhere. -/
noncomputable def labels (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) :
    CanonicalGraphLabels :=
  fun c ↦ if h : active c then out (v ⟨c, h⟩) else initialLabels sur c

theorem labels_active (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse) (c : Act) :
    labels sur v c.1 = out (v c) := by
  simp only [labels, dite_eq_left c.2]

/-- A chain start or a FORS leaf: the input holds a secret outside the table. -/
def keyed : Position → Prop
  | .chain _ _ _ _ i => i.val = 0
  | .fleaf .. => True
  | _ => False

/-! ## Lengths -/

section lengths

variable (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)

theorem length_slots (lab : CanonicalGraphLabels) (s : Position) :
    (canonicalGraphSlots ots fts lab s).length ≤ 40 := by
  have h36 := numChains_eq
  have hk := Params.forsTrees_le
  cases s with
  | chain lay tree leaf chain step =>
    simp only [canonicalGraphSlots]
    split_ifs with h
    · simp
    · simp only [List.length_map, Position.children]
      split_ifs <;> simp
  | leaf => simp [canonicalGraphSlots, Position.children, h36]
  | node lay tree level idx =>
    simp only [canonicalGraphSlots, List.length_map, Position.children]
    split_ifs <;> simp
  | fleaf => simp [canonicalGraphSlots]
  | fnode index κ level nd =>
    simp only [canonicalGraphSlots, List.length_map, Position.children]
    split_ifs <;> simp
  | froots => simp only [canonicalGraphSlots, List.length_map, Position.children,
      List.length_ofFn]; omega

theorem length_children (s : Position) : s.children.length ≤ 40 := by
  have h36 := numChains_eq
  have hk := Params.forsTrees_le
  cases s with
  | chain lay tree leaf chain step =>
    simp only [Position.children]
    split_ifs <;> simp
  | leaf => simp [Position.children, h36]
  | node lay tree level idx =>
    simp only [Position.children]
    split_ifs <;> simp
  | fleaf => simp [Position.children]
  | fnode index κ level nd =>
    simp only [Position.children]
    split_ifs <;> simp
  | froots => simp only [Position.children, List.length_ofFn]; omega

theorem length_canonical (P : PublicParameter) (lab : CanonicalGraphLabels) (s : Position) :
    (canonicalGraphInput P ots fts s lab).length =
      42 + 20 * (canonicalGraphSlots ots fts lab s).length := by
  rw [canonicalGraphInput, tweakableHashInput_length', flatMap_digests_length, hashBytes_eq]

theorem length_canonical_le (P : PublicParameter) (lab : CanonicalGraphLabels) (s : Position) :
    (canonicalGraphInput P ots fts s lab).length ≤ 842 := by
  rw [length_canonical]
  have := length_slots ots fts lab s
  omega

theorem flatMap_bytesLE_inj {n : ℕ} (hn : 0 < n) : ∀ {a b : List (BitVec (8 * n))},
    a.flatMap (bytesLE n) = b.flatMap (bytesLE n) → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by
    have hl := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
      bytesLE_length] at hl
    omega
  | x :: a, [], h => by
    have hl := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
      bytesLE_length] at hl
    omega
  | x :: a, y :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [bytesLE_length, bytesLE_length])
    rw [bytesLE_injective h1, flatMap_bytesLE_inj hn h2]

theorem flatMap_bytesLE_injective {a b : List Digest}
    (h : a.flatMap (bytesLE hashBytes) = b.flatMap (bytesLE hashBytes)) : a = b :=
  flatMap_bytesLE_inj (n := hashBytes) (by rw [hashBytes_eq]; omega) h

theorem slots_eq_map (lab : CanonicalGraphLabels) {s : Position} (hs : s.children ≠ []) :
    canonicalGraphSlots ots fts lab s = s.children.map fun c ↦ truncateHash (lab c) := by
  cases s with
  | chain lay tree leaf chain step =>
    simp only [canonicalGraphSlots]
    rw [ite_eq_right]
    intro h0
    apply hs
    simp [Position.children, h0]
  | fleaf => simp [Position.children] at hs
  | _ => rfl

/-- **An input determines the truncated values of its children.** -/
theorem truncate_eq_of_canonical_eq (P : PublicParameter) {lab lab' : CanonicalGraphLabels}
    {s : Position} (h : canonicalGraphInput P ots fts s lab = canonicalGraphInput P ots fts s lab') :
    ∀ c ∈ s.children, truncateHash (lab c) = truncateHash (lab' c) := by
  intro c hc
  have hs : s.children ≠ [] := List.ne_nil_of_mem hc
  unfold canonicalGraphInput tweakableHashInput at h
  have hp := flatMap_bytesLE_injective (List.append_cancel_left h)
  rw [slots_eq_map ots fts lab hs, slots_eq_map ots fts lab' hs] at hp
  exact List.map_inj_left.mp hp c hc

end lengths

/-! ## Secret-free decoding -/

/-- The retained position an encoded input addresses, read off the encoded input alone: its length
and address bytes; no secret, no table value and not even the public parameter enters. -/
noncomputable def posOf (z : Address) : Option Act := by
  classical
  exact if h : ∃ s : Act, ∃ (P' : PublicParameter) (pl : HashInput), (∃ k ≤ 40, pl.length = 20 * k) ∧
      address (tweakableHashInput P' s.1.domain pl) = z then some h.choose else none

theorem length_tweakable_le {P' : PublicParameter} {d : HashDomain} {pl : HashInput}
    (h : ∃ k ≤ 40, pl.length = 20 * k) : (tweakableHashInput P' d pl).length ≤ 842 := by
  obtain ⟨k, hk, hl⟩ := h
  rw [tweakableHashInput_length', hashBytes_eq, hl]
  omega

theorem posOf_eq {s : Act} {P' : PublicParameter} {pl : HashInput}
    (hl : ∃ k ≤ 40, pl.length = 20 * k) :
    posOf (address (tweakableHashInput P' s.1.domain pl)) = some s := by
  classical
  have h : ∃ t : Act, ∃ (P'' : PublicParameter) (pl' : HashInput), (∃ k ≤ 40, pl'.length = 20 * k) ∧
      address (tweakableHashInput P'' t.1.domain pl') =
        address (tweakableHashInput P' s.1.domain pl) := ⟨s, P', pl, hl, rfl⟩
  unfold posOf
  rw [dite_eq_left h]
  obtain ⟨P'', pl', hl', he⟩ := h.choose_spec
  have e := address_inj (length_tweakable_le hl') (length_tweakable_le hl) he
  exact congrArg some (Subtype.ext (Position.fields_injective (tweakableInput_injective e).1))

/-- An input of at most 842 bytes of another length than `42 + 20 k` addresses no position. -/
theorem posOf_address_eq_none {x : List UInt8} (hx : x.length ≤ 842)
    (hk : ∀ k, x.length ≠ 42 + 20 * k) : posOf (address x) = none := by
  classical
  unfold posOf
  rw [dite_eq_right]
  rintro ⟨s, P', pl, ⟨k, hk36, hl⟩, he⟩
  have e := address_inj (length_tweakable_le ⟨k, hk36, hl⟩) hx he
  have hlen := congrArg List.length e
  rw [tweakableHashInput_length', hashBytes_eq, hl] at hlen
  exact hk k (by omega)

/-- The bytes an encoded input of at most 842 bytes encodes. -/
noncomputable def unaddr (z : Address) : List UInt8 := by
  classical
  exact if h : ∃ x : List UInt8, x.length ≤ 842 ∧ address x = z then h.choose else []

theorem unaddr_address {x : List UInt8} (hx : x.length ≤ 842) : unaddr (address x) = x := by
  classical
  have h : ∃ y : List UInt8, y.length ≤ 842 ∧ address y = address x := ⟨x, hx, rfl⟩
  unfold unaddr
  rw [dite_eq_left h]
  exact address_inj h.choose_spec.1 hx h.choose_spec.2

/-- The `k`-th 20-byte slot of the payload of an encoded input. -/
noncomputable def slotBytes (z : Address) (k : ℕ) : List UInt8 :=
  (((unaddr z).drop 42).drop (20 * k)).take 20

theorem take_drop_flatMap {n : ℕ} : ∀ (L : List (BitVec (8 * n))) (k : ℕ), k < L.length →
    ((L.flatMap (bytesLE n)).drop (n * k)).take n = bytesLE n (L.getD k 0)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: L, 0, _ => by
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (bytesLE_length n x)]
    simp
  | x :: L, k + 1, hk => by
    rw [List.flatMap_cons, List.drop_append,
      List.drop_eq_nil_of_le (by rw [bytesLE_length, Nat.mul_succ]; omega), List.nil_append,
      bytesLE_length, show n * (k + 1) - n = n * k by rw [Nat.mul_succ, Nat.add_sub_cancel],
      List.getD_cons_succ]
    exact take_drop_flatMap L k (by simp at hk; omega)

/-- The low 20 bytes of a 32-byte output are the bytes of its truncation. -/
theorem take_bytesLE (o : HashOutput) : (bytesLE 32 o).take 20 = bytesLE hashBytes (truncateHash o) := by
  have h20 := hashBytes_eq
  apply List.ext_getElem
  · simp only [List.length_take, bytesLE, List.length_ofFn, h20]
    rfl
  · intro i h1 h2
    have hi : i < 20 := by simp only [List.length_take, bytesLE, List.length_ofFn] at h1; omega
    rw [List.getElem_take]
    simp only [bytesLE, List.getElem_ofFn]
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hd := digestBits_eq
    have : 8 * i + j < digestBits := by omega
    have e1 : ∀ (w : ℕ) (x : BitVec w), (x.extractLsb' (8 * i) 8).getLsbD j = x.getLsbD (8 * i + j) :=
      fun w x ↦ by simp [hj]
    have e2 : (truncateHash o).getLsbD (8 * i + j) = o.getLsbD (8 * i + j) := by
      simp [truncateHash, this]
    exact (e1 _ o).trans (e2.symm.trans (e1 _ (truncateHash o)).symm)

/-! ## The table -/

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest)

/-- The byte input the honest computation hashes at a retained position. -/
noncomputable def input (s : Act) (v : Act → DigestResponse) : HashInput :=
  canonicalGraphInput P ots fts s.1 (labels sur v)

/-- The cell of a retained position: the encoded input. -/
noncomputable def cell (s : Act) (v : Act → DigestResponse) : Address :=
  address (input P ots fts sur s v)

theorem length_input (s : Act) (v : Act → DigestResponse) :
    ∃ k ≤ 40, (input P ots fts sur s v).length = 42 + 20 * k :=
  ⟨_, length_slots ots fts _ s.1, length_canonical ots fts P _ s.1⟩

theorem length_input_le (s : Act) (v : Act → DigestResponse) :
    (input P ots fts sur s v).length ≤ 842 :=
  length_canonical_le ots fts P _ s.1

variable {P ots fts sur} in
/-- Equal cells are equal inputs: honest inputs are short. -/
theorem input_eq_of_cell_eq {s t : Act} {v w : Act → DigestResponse}
    (h : cell P ots fts sur s v = cell P ots fts sur t w) :
    input P ots fts sur s v = input P ots fts sur t w :=
  address_inj (length_input_le P ots fts sur s v) (length_input_le P ots fts sur t w) h

variable {P ots fts sur} in
/-- **Slot injectivity.** -/
theorem eq_of_cell_eq {s t : Act} {v w : Act → DigestResponse}
    (h : cell P ots fts sur s v = cell P ots fts sur t w) : s = t :=
  Subtype.ext (by_contra fun hne ↦
    canonicalGraphInput_separated P ots fts _ _ hne _ _ (input_eq_of_cell_eq h))

theorem posOf_cell (s : Act) (v : Act → DigestResponse) :
    posOf (cell P ots fts sur s v) = some s :=
  posOf_eq (s := s) (P' := P)
    (pl := (canonicalGraphSlots ots fts (labels sur v) s.1).flatMap (bytesLE hashBytes))
    ⟨_, length_slots ots fts _ s.1, by rw [flatMap_digests_length, hashBytes_eq]⟩

/-- The slots of an honest cell are its canonical slots. -/
theorem slotBytes_cell (s : Act) (v : Act → DigestResponse) {k : ℕ}
    (hk : k < (canonicalGraphSlots ots fts (labels sur v) s.1).length) :
    slotBytes (cell P ots fts sur s v) k =
      bytesLE hashBytes ((canonicalGraphSlots ots fts (labels sur v) s.1).getD k 0) := by
  have h20 := hashBytes_eq
  rw [slotBytes, cell, unaddr_address (length_input_le P ots fts sur s v)]
  unfold input canonicalGraphInput tweakableHashInput
  rw [List.drop_left' (by simp only [List.length_append, bytesLE, List.length_ofFn, tweakBytes,
    fieldBytes_length, h20]), show (20 : ℕ) = hashBytes from h20.symm]
  exact take_drop_flatMap (n := hashBytes) _ _ hk

/-- **The structural table** of the digest oracle on the retained positions. -/
noncomputable def table : RankedTable Act Address DigestResponse where
  rank s := s.1.depth
  deps s := Finset.univ.filter fun c : Act ↦ c.1 ∈ s.1.children
  deps_rank _ _ h := Position.depth_lt_of_mem_children (Finset.mem_filter.mp h).2
  cell := cell P ots fts sur
  dep s v w h := congrArg address (canonicalGraphInput_congr P ots fts s.1 _ _ fun c hc ↦ by
    unfold labels
    by_cases hac : active c
    · rw [dite_eq_left hac, dite_eq_left hac, h ⟨c, hac⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)]
    · rw [dite_eq_right hac, dite_eq_right hac])
  addr := posOf
  addr_cell := posOf_cell P ots fts sur
  sealed s := keyed s.1 ∨ ∃ c ∈ s.1.children, ¬ active c

theorem mem_deps {s c : Act} : c ∈ (table P ots fts sur).deps s ↔ c.1 ∈ s.1.children := by
  simp [table]

/-- The cell is the encoded cell of `Stopped.Canonical.table` at the honest labels. -/
theorem cell_eq_canonical (s : Act) (v : Act → DigestResponse) :
    (table P ots fts sur).cell s v =
      address ((Canonical.table P ots fts).cell s.1 (labels sur v)) := rfl

theorem card_deps_le_length (s : Act) :
    ((table P ots fts sur).deps s).card ≤ s.1.children.length :=
  (Finset.card_le_card_of_injOn Subtype.val
    (fun _ hc ↦ List.mem_toFinset.mpr ((mem_deps P ots fts sur).mp hc))
    (fun _ _ _ _ h ↦ Subtype.ext h)).trans (List.toFinset_card_le _)

theorem card_deps_le (s : Act) : ((table P ots fts sur).deps s).card ≤ 40 :=
  (card_deps_le_length P ots fts sur s).trans (length_children s.1)

/-! ## Carried values -/

variable {P ots fts sur} in
/-- Two equal cells carry the same truncated dependency values. -/
theorem truncate_eq_of_cell_eq {s t : Act} {v w : Act → DigestResponse}
    (h : cell P ots fts sur s v = cell P ots fts sur t w) (c : Act)
    (hc : c ∈ (table P ots fts sur).deps s) : truncateHash (out (v c)) = truncateHash (out (w c)) := by
  obtain rfl := eq_of_cell_eq h
  have e := truncate_eq_of_canonical_eq ots fts P (input_eq_of_cell_eq h) c.1
    ((mem_deps P ots fts sur).mp hc)
  rwa [labels_active, labels_active] at e

/-- The bytes of the dependency `c` that the input `z` carries, read off `z` alone. -/
noncomputable def carriedBytes (z : Address) (c : Act) : List UInt8 :=
  slotBytes z ((posOf z).elim 0 fun s ↦ s.1.children.idxOf c.1)

/-- **Secret-free carried values**: an honest cell carries the low 20 bytes of each dependency. -/
theorem carriedBytes_cell (s : Act) (v : Act → DigestResponse) (c : Act)
    (hc : c ∈ (table P ots fts sur).deps s) :
    carriedBytes ((table P ots fts sur).cell s v) c = bytesLE hashBytes (truncateHash (out (v c))) := by
  have hm := (mem_deps P ots fts sur).mp hc
  have hk := List.idxOf_lt_length_of_mem hm
  have hne : s.1.children ≠ [] := List.ne_nil_of_mem hm
  change slotBytes (cell P ots fts sur s v) ((posOf (cell P ots fts sur s v)).elim 0
    fun s ↦ s.1.children.idxOf c.1) = _
  rw [posOf_cell, Option.elim_some, slotBytes_cell P ots fts sur s v
    (by rw [slots_eq_map ots fts _ hne, List.length_map]; exact hk), slots_eq_map ots fts _ hne,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, List.getElem_idxOf hk, labels_active]

theorem carriedBytes_cell' (s : Act) (v : Act → DigestResponse) (c : Act)
    (hc : c ∈ (table P ots fts sur).deps s) :
    carriedBytes ((table P ots fts sur).cell s v) c = (bytesLE 32 (out (v c))).take 20 := by
  rw [carriedBytes_cell P ots fts sur s v c hc, take_bytesLE]

/-- A pruned child's slot carries its initial label: the surrogate at the boundary. -/
theorem slotBytes_pruned (s : Act) (v : Act → DigestResponse) {c : Position}
    (hm : c ∈ s.1.children) (hc : ¬ active c) :
    slotBytes ((table P ots fts sur).cell s v) (s.1.children.idxOf c) =
      bytesLE hashBytes (truncateHash (initialLabels sur c)) := by
  have hk := List.idxOf_lt_length_of_mem hm
  have hne : s.1.children ≠ [] := List.ne_nil_of_mem hm
  change slotBytes (cell P ots fts sur s v) _ = _
  rw [slotBytes_cell P ots fts sur s v
    (by rw [slots_eq_map ots fts _ hne, List.length_map]; exact hk), slots_eq_map ots fts _ hne,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some, List.getElem_idxOf hk]
  simp only [labels, dite_eq_right hc]

/-- The secret a chain start carries in its single slot. -/
theorem slotBytes_chain_zero {l : Layer} {t : TreeIndex} {a : LeafIndex} {i : ChainIndex}
    {j : ChainStep} (hj : j.val = 0) (h : active (.chain l t a i j)) (v : Act → DigestResponse) :
    slotBytes ((table P ots fts sur).cell ⟨_, h⟩ v) 0 = bytesLE hashBytes (ots l t a i) := by
  change slotBytes (cell P ots fts sur _ v) 0 = _
  rw [slotBytes_cell P ots fts sur _ v (by simp [canonicalGraphSlots, hj])]
  simp [canonicalGraphSlots, hj]

/-- The secret a FORS leaf carries in its single slot. -/
theorem slotBytes_fleaf {idx : Index} {κ : FTree} {lf : FLeaf} (h : active (.fleaf idx κ lf))
    (v : Act → DigestResponse) :
    slotBytes ((table P ots fts sur).cell ⟨_, h⟩ v) 0 = bytesLE hashBytes (fts idx κ lf) := by
  change slotBytes (cell P ots fts sur _ v) 0 = _
  rw [slotBytes_cell P ots fts sur _ v (by simp [canonicalGraphSlots])]
  simp [canonicalGraphSlots]

/-- The values of the dependency `c` compatible with the input `z`: those whose low 20 bytes are
the bytes `z` carries for `c`. A function of `z` alone. -/
noncomputable def carry (z : Address) (c : Act) : Finset DigestResponse :=
  Finset.univ.filter fun y ↦ (bytesLE 32 (out y)).take 20 = carriedBytes z c

theorem mem_carry (s : Act) (v : Act → DigestResponse) (c : Act)
    (hc : c ∈ (table P ots fts sur).deps s) :
    v c ∈ carry ((table P ots fts sur).cell s v) c := by
  have e := (carriedBytes_cell' P ots fts sur s v c hc).symm
  simp only [carry, Finset.mem_filter, Finset.mem_univ, true_and]
  exact e

/-- A 160-bit truncation is shared by `2^96` of the `2^256` responses. -/
theorem card_fiber_le (d : Digest) :
    (Finset.univ.filter fun y : DigestResponse ↦ truncateHash (out y) = d).card ≤ 2 ^ 96 := by
  rw [← Fintype.card_subtype]
  calc _ ≤ Fintype.card Prefix.High :=
        Fintype.card_le_of_injective (fun y ↦ (splitHashOutput digestBits (out y.1)).2)
          fun y y' e ↦ Subtype.ext (out_injective (by
            rw [← Prefix.combine_split (out y.1), ← Prefix.combine_split (out y'.1), y.2, y'.2]
            exact congrArg (Prefix.combine d) e))
    _ = 2 ^ 96 := by
        rw [Fintype.card_bitVec, digestBits_eq]
        rfl

theorem card_carry_le (z : Address) (c : Act) : (carry z c).card ≤ 2 ^ 96 := by
  rw [carry, ← Fintype.card_subtype]
  calc _ ≤ Fintype.card Prefix.High :=
        Fintype.card_le_of_injective (fun y ↦ (splitHashOutput digestBits (out y.1)).2)
          fun y y' e ↦ Subtype.ext (out_injective (by
            have ht : truncateHash (out y.1) = truncateHash (out y'.1) := by
              have e' := y.2.trans y'.2.symm
              rw [take_bytesLE, take_bytesLE] at e'
              exact bytesLE_injective e'
            rw [← Prefix.combine_split (out y.1), ← Prefix.combine_split (out y'.1), ht]
            exact congrArg (Prefix.combine _) e))
    _ = 2 ^ 96 := by
        rw [Fintype.card_bitVec, digestBits_eq]
        rfl

theorem card_digestResponse : (Fintype.card DigestResponse : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_bits, Nat.cast_pow, Nat.cast_ofNat]

/-- **The carried mass of an input**: `2^-160` per dependency. -/
theorem sum_carry_le (z : Address) (s : Act) :
    ∑ c ∈ (table P ots fts sur).deps s,
        ((carry z c).card : ℝ≥0∞) * (Fintype.card DigestResponse : ℝ≥0∞)⁻¹ ≤
      ((table P ots fts sur).deps s).card * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have key : (2 ^ 96 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 96 * 2 ^ 160 by rw [← pow_add],
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  calc _ ≤ ∑ _c ∈ (table P ots fts sur).deps s, (2 ^ 160 : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [card_digestResponse, ← key]
        gcongr
        exact_mod_cast card_carry_le z c
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Digest separation -/

variable {P ots fts sur} in
/-- An input of at most 842 bytes of another length than `42 + 20 k` is no cell. -/
theorem cell_ne_address {x : List UInt8} (hx : x.length ≤ 842)
    (hk : ∀ k, x.length ≠ 42 + 20 * k) (s : Act) (v : Act → DigestResponse) :
    cell P ots fts sur s v ≠ address x := fun h ↦ by
  obtain ⟨k, -, hl⟩ := length_input P ots fts sur s v
  exact hk k ((congrArg List.length (address_inj (length_input_le P ots fts sur s v) hx h)).symm.trans hl)

variable {P ots fts sur} in
theorem addr_address_eq_none {x : List UInt8} (hx : x.length ≤ 842)
    (hk : ∀ k, x.length ≠ 42 + 20 * k) : (table P ots fts sur).addr (address x) = none := by
  exact posOf_address_eq_none hx hk

/-- The `H_msg` inputs (120 bytes) address no position. -/
theorem hmsg_free (R : ℕ) (P' root m : Spec.Bytes) (hP : P'.length = 20) (hr : root.length = 20)
    (hm : m.length = 40) :
    (table P ots fts sur).addr (address (leanSphincs.Quantum.Windows.hmsgInput R P' root m)) = none := by
  have hl : (leanSphincs.Quantum.Windows.hmsgInput R P' root m).length = 120 := by
    rw [Stopped.Wire.length_hmsgInput, hP, hr, hm]
    rfl
  exact addr_address_eq_none (by omega) fun k ↦ by omega

/-- The digest window of the private signer addresses no position. -/
theorem window_free (P' : Private.Word) (root : Spec.Bytes) (hr : root.length = 20) (m : Req)
    (b : Base) : (table P ots fts sur).addr (address (Stopped.addr P'.toList root m b)) = none :=
  hmsg_free P ots fts sur _ _ _ _ Vector.length_toList hr Vector.length_toList

/-- The typed digest inputs address no position. -/
theorem messageDigest_free (P' : PublicParameter) (root : Digest) (m : Message) (r : Randomness) :
    (table P ots fts sur).addr (address (messageDigestInput P' root m r)) = none := by
  have hl := messageDigestInput_length' P' root m r
  rw [hashBytes_eq] at hl
  exact addr_address_eq_none (by omega) fun k ↦ by omega

/-- The `PRF_msg` inputs (112 bytes) address no position. -/
theorem prf_free (P' : Private.Word) (k : Seed) (m : Req) :
    (table P ots fts sur).addr (address (Private.prfInput P' k m)) = none := by
  have hl := Private.length_prfInput P' k m
  exact addr_address_eq_none (by omega) fun k ↦ by omega

/-- The typed randomizer inputs address no position. -/
theorem randomizer_free (prf : HashOutput) (P' : PublicParameter) (m : Message) :
    (table P ots fts sur).addr (address (randomizerHashInput prf P' m)) = none := by
  have hl := randomizerHashInput_length prf P' m
  rw [hashBytes_eq] at hl
  exact addr_address_eq_none (by omega) fun k ↦ by omega

/-- The WOTS+C encoding inputs `P ‖ ADRS ‖ M ‖ counter` (66 bytes) address no position. -/
theorem encoding_free (P' M c : Spec.Bytes) (hP : P'.length = 20) (hM : M.length = 20)
    (hc : c.length = 4) (l t kp w2 w3 : ℕ) :
    (table P ots fts sur).addr
      (address (P' ++ Spec.adrs l t Spec.ENCODING kp w2 w3 ++ M ++ c)) = none := by
  have hl : (P' ++ Spec.adrs l t Spec.ENCODING kp w2 w3 ++ M ++ c).length = 66 := by
    simp only [List.length_append, hP, hM, hc, Spec.adrs_length]
  exact addr_address_eq_none (by omega) fun k ↦ by omega

/-! ## The sampled table law -/

/-- **The joint sampled table law** in the games' averages: a uniform digest oracle and its table
are a uniform table `v` and runtime 1, an independent uniform oracle with the cells of `v`
hardwired to `v`. -/
theorem avg_tab_joint (F : (Act → DigestResponse) → (Address → DigestResponse) → ℝ≥0∞) :
    avg (fun H ↦ F ((table P ots fts sur).tab H) H) =
      avg fun v ↦ avg fun H ↦ F v ((table P ots fts sur).toLazy.fill v v H) := by
  simp only [avg, ← Finset.mul_sum]
  exact (table P ots fts sur).avg_tab_joint F

/-- The table of a uniform digest oracle is uniform. -/
theorem avg_tab (f : (Act → DigestResponse) → ℝ≥0∞) :
    avg (fun H : Address → DigestResponse ↦ f ((table P ots fts sur).tab H)) = avg f :=
  (table P ots fts sur).avg_tab f

/-! ## Unique predecessor on the chains -/

section chain

variable {l : Layer} {t : TreeIndex} {a : LeafIndex} {i : ChainIndex} {j : ChainStep}

/-- The previous step of a positive chain step, retained with it. -/
def prev (hj : 0 < j.val) (h : active (.chain l t a i j)) : Act :=
  ⟨.chain l t a i ⟨j.val - 1, by omega⟩, h⟩

theorem deps_chain (hj : 0 < j.val) (h : active (.chain l t a i j)) :
    (table P ots fts sur).deps ⟨_, h⟩ = {prev hj h} := by
  ext c
  rw [mem_deps, Finset.mem_singleton]
  simp only [Position.children, hj, ↓reduceDIte, List.mem_singleton]
  exact ⟨fun e ↦ Subtype.ext e, fun e ↦ e ▸ rfl⟩

theorem not_sealed_chain (hj : 0 < j.val) (h : active (.chain l t a i j)) :
    ¬ (table P ots fts sur).sealed ⟨_, h⟩ := by
  intro hs
  rcases hs with hk | ⟨c, hc, hn⟩
  · exact Nat.ne_of_gt hj hk
  · simp only [Position.children, hj, ↓reduceDIte, List.mem_singleton] at hc
    subst hc
    exact hn h

/-- **Unique predecessor.** A positive chain step is hidden exactly when its previous step is
secret. -/
theorem hiddenCell_chain_iff {R : Set Act} (hj : 0 < j.val) (h : active (.chain l t a i j)) :
    (table P ots fts sur).HiddenCell R ⟨_, h⟩ ↔ ¬ (table P ots fts sur).Known R (prev hj h) := by
  rw [RankedTable.hiddenCell_iff_of_unique (not_sealed_chain P ots fts sur hj h)
    (fun c hc ↦ by rwa [deps_chain P ots fts sur hj h, Finset.mem_singleton] at hc),
    deps_chain P ots fts sur hj h]
  simp

/-- A hidden cell addressed as a positive chain step identifies one undisclosed predecessor,
whatever the values. -/
theorem hidden_chain {R : Set Act} {z : Address} {s : Act} {v : Act → DigestResponse}
    (hj : 0 < j.val) (h : active (.chain l t a i j))
    (hz : (table P ots fts sur).addr z = some ⟨_, h⟩) (hc : (table P ots fts sur).cell s v = z)
    (hh : (table P ots fts sur).HiddenCell R s) :
    s = ⟨_, h⟩ ∧ prev hj h ∉ R ∧ (table P ots fts sur).HiddenCell R (prev hj h) := by
  obtain rfl := (table P ots fts sur).eq_of_addr hz hc
  exact ⟨rfl, RankedTable.not_known_iff.mp ((hiddenCell_chain_iff P ots fts sur hj h).mp hh)⟩

end chain

end leanSphincs.QuantumGame.Qrom.Graph
