module

public import Proof.GraphView.Graph
public import Proof.Quantum.Sponge.Typed
public import Proof.Scheme.Domains
public import Proof.Spec.Codec
public import Proof.Qrpm.Assembly.PathsSponge

@[expose] public section

/-!
# The Keccak-256 paths of the actual structural and `H_msg` inputs

A Keccak-256 call on `x` is the sponge path on the blocks `blocks x` (`hashBits_eq_spongeHash`):
`⌊|x| / 136⌋ + 1` rounds, the first entered at the call's first permutation input
(`enter_blocks_zero`, `firstState_eq`).

* **Lengths.** A structural position `s` of D's canonical table hashes `P ‖ ADRS ‖ payload` with
  `slotCount s` values of 20 bytes (`length_cell`), so its path has `nBlk s` rounds
  (`length_blocks_cell`): one for chain steps, tree nodes and FORS leaves and nodes
  (`nBlk_chain`, `nBlk_node`, `nBlk_fleaf`, `nBlk_fnode`), seven for a WOTS+C public key
  (`nBlk_leaf`, 842 bytes) and `⌊(42 + 20 k) / 136⌋ + 1` for `T_k` (`nBlk_froots`; three for both
  profiles, `nBlk_froots_profile`), never more than seven (`nBlk_le`). An `H_msg` input has 120 bytes
  and one round (`length_blocks_hmsg`).
* **First blocks.** Equal first rounds mean equal first blocks (`firstBlock_eq_of_head`); the first
  42 bytes `P ‖ ADRS` of a tweakable input are in its first block, so **distinct positions have
  distinct first blocks, for every parameter, secrets and labels** (`cell_head_ne`). One-round
  positions are also apart from every `H_msg` input (`cell_head_ne_hmsg`); multi-round inputs are
  not separated from `H_msg` blocks structurally.
-/

namespace leanSphincs.QuantumGame.Qrpm.Paths

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.Graph
open Keccak (padFirst)

/-- The first permutation input of a call with padding byte `f`, as rate and capacity. -/
def firstState (f : UInt8) (x : List UInt8) : X × Z :=
  keccakStateEquiv (Quantum.Layout.firstInput f x)

theorem firstState_eq (f : UInt8) (x : List UInt8) :
    firstState f x = (blockOf (Quantum.Layout.firstBlock f x), 0) := by
  rw [firstState, Quantum.Layout.firstInput, Quantum.Layout.absorbInput, Quantum.Layout.zeroState,
    keccakStateEquiv_xorBlock, keccakStateEquiv_zero]
  simp

theorem head_blocks (x : List UInt8) :
    (blocks x).head? = some (blockOf (Quantum.Layout.firstBlock padFirst x)) := by
  have hr : Keccak.rate = 136 := rfl
  unfold blocks
  by_cases h : x.length < 136
  · rw [Nat.div_eq_of_lt (show x.length < Keccak.rate by rw [hr]; exact h),
      Quantum.Layout.firstBlock_of_lt h]
    rfl
  · obtain ⟨n, hn⟩ : ∃ n, x.length / Keccak.rate = n + 1 :=
      ⟨x.length / 136 - 1, by rw [hr]; omega⟩
    rw [hn, Quantum.Layout.firstBlock_of_le (by omega)]
    simp [blockBytes, hr]

/-- **The first round of the path of `x` enters at the call's first permutation input.** -/
theorem enter_blocks_zero (φ : Equiv.Perm (X × Z)) (x : List UInt8) :
    enter φ (blocks x) 0 = firstState padFirst x := by
  rw [enter_zero, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, head_blocks, firstState_eq]
  rfl

theorem firstBlock_eq_of_head {x y : List UInt8} (h : (blocks x).head? = (blocks y).head?) :
    Quantum.Layout.firstBlock padFirst x = Quantum.Layout.firstBlock padFirst y := by
  rw [head_blocks, head_blocks] at h
  have e : firstState padFirst x = firstState padFirst y := by
    rw [firstState_eq, firstState_eq, Option.some.inj h]
  exact Quantum.Layout.firstInput_inj.mp (keccakStateEquiv.injective e)

section params

variable [Params]

/-! ## Tweakable inputs -/

theorem length_bytesP (P : PublicParameter) : (bytesLE hashBytes P).length = 20 :=
  (bytesLE_length hashBytes P).trans hashBytes_eq

theorem length_tweak (P : PublicParameter) (d : HashDomain) (pl : HashInput) :
    (tweakableHashInput P d pl).length = 42 + pl.length := by
  simp only [tweakableHashInput, tweakBytes, List.length_append, fieldBytes_length, length_bytesP]

theorem take_tweak (P : PublicParameter) (d : HashDomain) (pl : HashInput) :
    (tweakableHashInput P d pl).take 42 = bytesLE hashBytes P ++ tweakBytes d := by
  rw [tweakableHashInput, List.take_left']
  simp only [tweakBytes, List.length_append, fieldBytes_length, length_bytesP]

/-- **Equal first rounds of tweakable inputs**: equal parameters and address fields. -/
theorem tweak_head_inj {P P' : PublicParameter} {d d' : HashDomain} {pl pl' : HashInput}
    (h : (blocks (tweakableHashInput P d pl)).head? = (blocks (tweakableHashInput P' d' pl')).head?) :
    hashDomainFields d = hashDomainFields d' ∧ P = P' := by
  have t := Quantum.Layout.take_eq_of_firstBlock_eq (k := 42) (by norm_num)
    (by rw [length_tweak]; omega) (by rw [length_tweak]; omega) (firstBlock_eq_of_head h)
  rw [take_tweak, take_tweak] at t
  obtain ⟨hP, hf⟩ := List.append_inj t (by rw [length_bytesP, length_bytesP])
  exact ⟨fieldBytes_injective hf, bytesLE_injective hP⟩

/-! ## Structural positions -/

/-- The number of 20-byte values in the payload of a position. -/
def slotCount : Position → ℕ
  | .chain .. => 1
  | .fleaf .. => 1
  | s => s.children.length

theorem length_slots (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (fts : ForsSecrets) (v : CanonicalGraphLabels) (s : Position) :
    (canonicalGraphSlots ots fts v s).length = slotCount s := by
  cases s with
  | chain lay tree leaf c step =>
    simp only [canonicalGraphSlots, slotCount]
    split_ifs with h
    · rfl
    · simp [Position.children, show 0 < step.val by omega]
  | fleaf => rfl
  | _ => simp [canonicalGraphSlots, slotCount]

theorem length_cell (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (s : Position) (v : CanonicalGraphLabels) :
    (canonicalGraphInput P ots fts s v).length = 42 + 20 * slotCount s := by
  rw [canonicalGraphInput, length_tweak, flatMap_digests_length, length_slots, hashBytes_eq]

/-- The rounds of the path of a position. -/
def nBlk (s : Position) : ℕ := (42 + 20 * slotCount s) / 136 + 1

theorem length_blocks_cell (P : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    (s : Position) (v : CanonicalGraphLabels) :
    (blocks (canonicalGraphInput P ots fts s v)).length = nBlk s := by
  rw [length_blocks, length_cell]
  rfl

theorem nBlk_chain (lay : Layer) (t : TreeIndex) (e : LeafIndex) (c : ChainIndex)
    (j : ChainStep) : nBlk (.chain lay t e c j) = 1 := by simp [nBlk, slotCount]

theorem nBlk_fleaf (i : Index) (κ : FTree) (l : FLeaf) : nBlk (.fleaf i κ l) = 1 := by
  simp [nBlk, slotCount]

theorem nBlk_node (lay : Layer) (t : TreeIndex) (z : Fin maxLayerHeight) (e : LeafIndex) :
    nBlk (.node lay t z e) = 1 := by
  simp only [nBlk, slotCount, Position.children]
  split_ifs <;> simp

theorem nBlk_fnode (i : Index) (κ : FTree) (z : FLevel)
    (nd : Fin (2 ^ (forsHeight - (z.val + 1)))) : nBlk (.fnode i κ z nd) = 1 := by
  simp only [nBlk, slotCount, Position.children]
  split_ifs <;> simp

theorem nBlk_leaf (lay : Layer) (t : TreeIndex) (e : LeafIndex) : nBlk (.leaf lay t e) = 7 := by
  simp [nBlk, slotCount, Position.children, numChains_eq]

theorem nBlk_froots (i : Index) : nBlk (.froots i) = (42 + 20 * forsTrees) / 136 + 1 := by
  simp [nBlk, slotCount, Position.children]

theorem nBlk_le (s : Position) : nBlk s ≤ 7 := by
  have hk := Params.forsTrees_le
  rw [numChains_eq] at hk
  cases s with
  | chain => simp [nBlk_chain]
  | leaf => simp [nBlk_leaf]
  | node => simp [nBlk_node]
  | fleaf => simp [nBlk_fleaf]
  | fnode => simp [nBlk_fnode]
  | froots i => rw [nBlk_froots]; omega

/-- **Distinct positions have distinct first blocks**, whatever the parameters, the secrets and
the labels. -/
theorem cell_head_ne (P P' : PublicParameter)
    (ots ots' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts fts' : ForsSecrets)
    {s s' : Position} (hs : s ≠ s') (v v' : CanonicalGraphLabels) :
    (blocks (canonicalGraphInput P ots fts s v)).head? ≠
      (blocks (canonicalGraphInput P' ots' fts' s' v')).head? :=
  fun h ↦ hs (Position.fields_injective (tweak_head_inj h).1)

/-! ## `H_msg` -/

theorem length_hmsg (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    (messageDigestInput P root m R).length = 120 := by
  have hR : (bytesBE hashBytes R).length = 20 := (bytesBE_length hashBytes R).trans hashBytes_eq
  have hr : (bytesLE hashBytes root).length = 20 := (bytesLE_length hashBytes root).trans hashBytes_eq
  simp only [messageDigestInput, framedMessage, messageContext, seedTag, List.length_append,
    length_bytesP, hR, hr, List.length_cons, List.length_nil]
  have hm : (bytesLE 40 m).length = 40 := bytesLE_length 40 m
  rw [hm]

theorem length_blocks_hmsg (P : PublicParameter) (root : Digest) (m : Message) (R : Randomness) :
    (blocks (messageDigestInput P root m R)).length = 1 := by
  rw [length_blocks, length_hmsg]

/-- One-round positions are apart from every `H_msg` input. -/
theorem cell_head_ne_hmsg (P P' : PublicParameter)
    (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (fts : ForsSecrets)
    {s : Position} (hs : nBlk s = 1) (v : CanonicalGraphLabels) (root : Digest) (m : Message)
    (R : Randomness) :
    (blocks (canonicalGraphInput P ots fts s v)).head? ≠
      (blocks (messageDigestInput P' root m R)).head? := by
  intro h
  have hl : (canonicalGraphInput P ots fts s v).length < 136 := by
    have := length_blocks_cell P ots fts s v
    rw [length_blocks, hs] at this
    omega
  have e := (Quantum.Layout.firstBlock_inj_of_lt (by decide) (by decide) hl
    (by rw [length_hmsg]; omega) (firstBlock_eq_of_head h)).1
  have := congrArg List.length e
  rw [length_cell, length_hmsg] at this
  have hc := length_blocks_cell P ots fts s v
  rw [length_blocks, length_cell] at hc
  omega

end params

theorem nBlk_froots_profile (p : Spec.Profile) :
    letI := p.params; ∀ i : Index, nBlk (.froots i) = 3 := by
  cases p <;> intro i <;> simp only [nBlk, slotCount, Position.children, List.length_ofFn] <;> rfl

end leanSphincs.QuantumGame.Qrpm.Paths
