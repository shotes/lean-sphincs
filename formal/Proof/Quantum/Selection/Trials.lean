module

public import Proof.Quantum.Selection.Good
public import Proof.Reduction.ShortInputs

@[expose] public section

/-!
# Distinct trials and fixed messages

The local classification behind the selection cutoff.

* **Distinct trials.** The counters `c < 2^32` of one key and message give distinct encoding inputs
  (`trial_injective`), each of `encLength = n + 22 + n + 4 = 66` bytes (`trial_length`).
* **Fixed messages.** What a key signs is computed (`Seeded.keyMessage`: the FORS key, or the root of
  the tree below) by queries that are short and never `66` bytes long (`Within.keyMessage`): chain,
  leaf, node, FORS leaf, FORS node and FORS roots hashes have `n + 22 + n k` bytes and the SHAKE
  derivations `n + 54`. So the message is a function of the table off the `66`-byte inputs
  (`keyMessageValue_congr`), and it is `rootPayload` of a hash value (`keyMessageValue_eq_rootPayload`).
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Selection

variable [Params] [ShakeTable]

open Concrete Security

/-- The bytes of an encoding input of an `n`-byte message: `66`. -/
def encLength : Nat := hashBytes + 22 + (hashBytes + 4)

omit [ShakeTable] in
theorem encLength_eq : encLength = 66 := by
  rw [encLength, hashBytes_eq]

/-- Trial `c` of key `(lay, tree, leaf)` for a message. -/
def trial (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (c : Nat) : HashInput :=
  Wots.encodingInput parameter lay tree leaf message (BitVec.ofNat counterBits c)

omit [ShakeTable] in
theorem trial_injective (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) {c c' : Nat} (hc : c < 2 ^ counterBits)
    (hc' : c' < 2 ^ counterBits)
    (h : trial parameter lay tree leaf message c = trial parameter lay tree leaf message c') :
    c = c' := by
  have h2 := (Wots.encodingInput_injective parameter lay tree leaf h).2
  have h3 := congrArg BitVec.toNat h2
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h3

omit [ShakeTable] in
theorem trial_injOn_cutoff (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) {c c' : Nat} (hc : c < selectionCutoff)
    (hc' : c' < selectionCutoff)
    (h : trial parameter lay tree leaf message c = trial parameter lay tree leaf message c') :
    c = c' := by
  have hle : selectionCutoff ≤ 2 ^ counterBits := by
    unfold selectionCutoff counterBits
    exact Nat.pow_le_pow_right (by decide) (by decide)
  exact trial_injective parameter lay tree leaf message (by omega) (by omega) h

omit [ShakeTable] in
theorem trial_length (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {message : HashInput} (hm : message.length = hashBytes) (c : Nat) :
    (trial parameter lay tree leaf message c).length = encLength := by
  have hb : (bytesBE 4 (BitVec.ofNat counterBits c)).length = 4 :=
    bytesBE_length 4 (BitVec.ofNat counterBits c)
  simp only [trial, Wots.encodingInput, Short.tweakableHashInput_length, List.length_append, hm,
    encLength, hb]

omit [ShakeTable] in
theorem trial_isShort (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {message : HashInput} (hm : message.length = hashBytes) (c : Nat) :
    Short.IsShort (trial parameter lay tree leaf message c) := by
  have := Short.bound_ge
  rw [Short.IsShort, trial_length parameter lay tree leaf hm, encLength_eq]
  omega

/-! ### Computations whose queries satisfy a predicate -/

/-- Every hash query of the computation satisfies `P`. -/
def Within (P : HashInput → Prop) [DecidablePred P] {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  oa.IsQueryBoundP (fun input => ¬P input) 0

section Within

variable {P : HashInput → Prop} [DecidablePred P]

omit [ShakeTable] in
theorem Within.pure' {α : Type} (value : α) : Within P (pure value : OracleComp HashSpec α) :=
  trivial

omit [ShakeTable] in
theorem Within.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Within P oa) (hnext : ∀ value, Within P (next value)) : Within P (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [Within] using this

omit [ShakeTable] in
theorem Within.query {input : HashInput} (h : P input) :
    Within P (oracleHash input : OracleComp HashSpec HashOutput) := by
  simp only [Within, oracleHash, HasQuery.query]
  rw [isQueryBoundP_query_iff]
  intro hnot
  exact absurd h hnot

omit [ShakeTable] in
theorem Within.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Within P (computation i)) : Within P (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact Within.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact Within.bind (h 0) (fun _ => Within.bind (ih _ (fun i => h i.succ)) (fun _ => Within.pure' _))

omit [ShakeTable] in
/-- A computation whose queries satisfy `P` evaluates alike under tables that agree on `P`. -/
theorem Within.eval_congr {α : Type} {oa : OracleComp HashSpec α} (h : Within P oa)
    {f f' : QueryImpl HashSpec Id} (hf : ∀ input, P input → f input = f' input) :
    evalWithAnswerFn f oa = evalWithAnswerFn f' oa := by
  induction oa using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [Within, isQueryBoundP_query_bind_iff] at h
      have hin : P input := by
        rcases h.1 with hnot | hzero
        · exact Classical.not_not.mp hnot
        · omega
      have hnext : ∀ answer, Within P (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [Within] using this
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
        evalWithAnswerFn_liftM_query, hf input hin]
      exact ih _ (hnext _)

end Within

/-! ### The message computations avoid the encoding inputs -/

/-- A short input that is not `66` bytes long: never an encoding trial. -/
def Clean (input : HashInput) : Prop := Short.IsShort input ∧ input.length ≠ encLength

instance : DecidablePred Clean := fun input =>
  inferInstanceAs (Decidable (Short.IsShort input ∧ input.length ≠ encLength))

omit [ShakeTable] in
theorem Within.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (k : Nat) (hk : payload.length = hashBytes * k) (hkv : k ≤ numChains) :
    Within Clean (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  refine Within.bind (Within.query ?_) (fun _ => Within.pure' _)
  have hn := hashBytes_eq
  have := Nat.mul_le_mul_left hashBytes hkv
  refine ⟨?_, ?_⟩
  · simp only [Short.IsShort, Short.bound, Short.tweakableHashInput_length]
    omega
  · rw [Short.tweakableHashInput_length, encLength, hk, hn]
    omega

theorem Within.deriveSecrets (read : ShakeRead) (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    Within Clean (leanSphincs.deriveSecrets read parameter domain seed :
      OracleComp HashSpec ShakeOutput) := by
  rw [deriveSecrets_table, tableQuery, map_eq_bind_pure_comp, bind_assoc]
  refine Within.bind (Within.query ?_) (fun _ => ?_)
  · have := Short.bound_ge; have := hashBytes_eq
    refine ⟨?_, ?_⟩
    · simp only [Short.IsShort, Short.keygenHashInput_length]
      omega
    · rw [Short.keygenHashInput_length, encLength]
      omega
  · rw [pure_bind]
    exact Within.pure' _

omit [ShakeTable] in
theorem one_le_numChains : 1 ≤ numChains := by rw [numChains_eq]; decide

omit [ShakeTable] in
theorem two_le_numChains : 2 ≤ numChains := by rw [numChains_eq]; decide

omit [ShakeTable] in
theorem Within.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Within Clean (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp HashSpec Digest)
  | 0, value => Within.pure' _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine Within.bind (Within.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
      intro previous
      split
      · exact Within.tweakableHash _ _ _ 1 (by rw [Short.bytes16_length, Nat.mul_one])
          one_le_numChains
      · exact Within.pure' _

omit [ShakeTable] in
theorem Within.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Within Clean (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) :=
  Within.tweakableHash _ _ _ numChains (Short.leafPayload_length _) le_rfl

omit [ShakeTable] in
theorem Within.node (parameter : PublicParameter) (domain : HashDomain) (left right : Digest) :
    Within Clean (Concrete.tweakableHash parameter domain (nodePayload left right) :
      OracleComp HashSpec Digest) :=
  Within.tweakableHash _ _ _ 2 (by rw [Short.nodePayload_length, Nat.mul_comm]) two_le_numChains

namespace Seeded
open leanSphincs.Seeded

theorem Within.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    Within Clean (oneTimePublicKey parameter lay tree leaf seed :
      OracleComp HashSpec (ChainIndex → Digest)) :=
  Selection.Within.bind (Selection.Within.bind (Selection.Within.deriveSecrets _ _ _ _)
    (fun _ => Selection.Within.pure' _)) (fun _ =>
    Selection.Within.sequenceFin _ fun _ => Selection.Within.chainWalk _ _ _ _ _ _ _ _)

theorem Within.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, Within Clean (treeNode parameter lay tree seed level nodeIdx :
      OracleComp HashSpec Digest)
  | 0, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Selection.Within.bind (Within.oneTimePublicKey _ _ _ _ _)
        (fun _ => Selection.Within.leafHash _ _ _ _ _)
  | level + 1, nodeIdx => by
      rw [leanSphincs.Seeded.treeNode]
      exact Selection.Within.bind (Within.treeNode parameter lay tree seed level _) (fun _ =>
        Selection.Within.bind (Within.treeNode parameter lay tree seed level _) (fun _ =>
          Selection.Within.node _ _ _ _))

theorem Within.surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    Within Clean (surrogates parameter seed lay : OracleComp HashSpec (Nat → Digest)) := by
  unfold leanSphincs.Seeded.surrogates
  split
  · exact Selection.Within.bind (Selection.Within.deriveSecrets _ _ _ _)
      (fun _ => Selection.Within.pure' _)
  · exact Selection.Within.pure' _

omit [ShakeTable] in
theorem Within.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : Nat → Digest) (keptRoot : Digest) :
    ∀ steps, Within Clean (spineNode parameter lay tree sibling keptRoot steps :
      OracleComp HashSpec Digest)
  | 0 => by
      rw [leanSphincs.Seeded.spineNode]
      exact Selection.Within.pure' _
  | steps + 1 => by
      rw [leanSphincs.Seeded.spineNode]
      exact Selection.Within.bind (Within.spineNode parameter lay tree sibling keptRoot steps)
        (fun _ => Selection.Within.node _ _ _ _)

theorem Within.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : Within Clean (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) :=
  Selection.Within.bind (Within.surrogates _ _ _) (fun _ =>
    Selection.Within.bind (Within.treeNode _ _ _ _ _ _) (fun _ => Within.spineNode _ _ _ _ _ _))

omit [ShakeTable] in
theorem Within.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) :
    ∀ level node, Within Clean (forsNode parameter index κ secrets level node :
      OracleComp HashSpec Digest)
  | 0, node => by
      rw [leanSphincs.Seeded.forsNode]
      exact Selection.Within.tweakableHash _ _ _ 1 (by rw [Short.bytes16_length, Nat.mul_one])
        one_le_numChains
  | level + 1, node => by
      rw [leanSphincs.Seeded.forsNode]
      refine Selection.Within.bind (Within.forsNode parameter index κ secrets level _) (fun _ =>
        Selection.Within.bind (Within.forsNode parameter index κ secrets level _) (fun _ => ?_))
      split
      · exact Selection.Within.node _ _ _ _
      · exact Selection.Within.pure' _

theorem Within.forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    Within Clean (forsKey parameter index seed : OracleComp HashSpec ForsKey) := by
  unfold leanSphincs.Seeded.forsKey leanSphincs.Seeded.forsRoot leanSphincs.Seeded.forsSecrets
  exact Selection.Within.bind (Selection.Within.sequenceFin _ fun κ =>
      Selection.Within.bind (Selection.Within.bind (Selection.Within.deriveSecrets _ _ _ _)
        (fun _ => Selection.Within.pure' _)) (fun _ => Within.forsNode _ _ _ _ _ _))
    (fun _ => Selection.Within.tweakableHash _ _ _ forsTrees (Short.rootsPayload_length _)
      Params.forsTrees_le)

theorem Within.keyMessage (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) :
    Within Clean (keyMessage parameter seed lay tree leaf : OracleComp HashSpec HashInput) := by
  unfold leanSphincs.Seeded.keyMessage
  split
  · exact Selection.Within.bind (Within.treeRoot _ _ _ _) (fun _ => Selection.Within.pure' _)
  · exact Selection.Within.bind (Within.forsKey _ _ _) (fun _ => Selection.Within.pure' _)

end Seeded

/-- What a key signs depends on the table only off the encoding-length inputs. -/
theorem keyMessageValue_congr {f f' : QueryImpl HashSpec Id} (parameter : PublicParameter)
    (seed : MasterSeed) (key : OtsKey) (hf : ∀ input, Clean input → f input = f' input) :
    SignatureWitness.keyMessageValue f parameter seed key =
      SignatureWitness.keyMessageValue f' parameter seed key :=
  (Seeded.Within.keyMessage parameter seed key.1 key.2.1 key.2.2).eval_congr hf

/-- What a key signs is the bytes of one hash value. -/
theorem keyMessageValue_eq_rootPayload (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (key : OtsKey) :
    ∃ value : Digest, SignatureWitness.keyMessageValue f parameter seed key = rootPayload value := by
  unfold SignatureWitness.keyMessageValue leanSphincs.Seeded.keyMessage
  split
  · exact ⟨_, by rw [evalWithAnswerFn_bind]; rfl⟩
  · exact ⟨_, by rw [evalWithAnswerFn_bind]; rfl⟩

theorem keyMessageValue_length (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (key : OtsKey) :
    (SignatureWitness.keyMessageValue f parameter seed key).length = hashBytes := by
  obtain ⟨value, hv⟩ := keyMessageValue_eq_rootPayload f parameter seed key
  rw [hv, rootPayload]
  exact Short.bytes16_length value

end leanSphincs.Quantum.Selection
