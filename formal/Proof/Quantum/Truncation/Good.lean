module

public import Proof.Quantum.Truncation.Agreement

@[expose] public section

/-!
# The good tables of a key

`GoodTable f sk L`: under the Keccak-256 function `f` (and the ambient SHAKE256 table), every
WOTS+C key on the path of a kept index finds a counter for its canonical message among its first
`2^19` counters (`Selection.WotsGood`), and every window of `L` randomizers lands
(`WindowsGood`). Both are static properties of the tables: the bad-table probabilities are paid
once. On a good table the analysis signer (`2^19` counters, `L` randomizers) is the real signer.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum.Truncation

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id)

open Concrete Seeded Security

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

/-- The good tables of a secret key, for the randomizer cutoff `L`. -/
structure GoodTable (secretKey : SecretKey) (L : ℕ) : Prop where
  wots : Selection.WotsGood f secretKey.parameter secretKey.seed
  windows : WindowsGood f secretKey.parameter secretKey.root L

variable {f}

theorem GoodTable.keys {secretKey : SecretKey} {L : ℕ} (h : GoodTable f secretKey L) :
    ∀ index : Index, Landed index → ∀ lay : Layer,
      (Prefix.firstEncoding f secretKey.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay)
        Selection.selectionCutoff 0).isSome :=
  h.wots

/-- **Agreement on good tables.** The analysis signer returns what the real signer returns. -/
theorem eval_analysisSign_eq_sign {L : ℕ} (hL : L ≤ digestAttemptLimit) {secretKey : SecretKey}
    (h : GoodTable f secretKey L) (message : Message) :
    evalWithAnswerFn f (analysisSign L secretKey message : OracleComp HashSpec (Option Signature)) =
      evalWithAnswerFn f (Seeded.sign secretKey message : OracleComp HashSpec (Option Signature)) :=
  eval_signWith_eq_sign f Selection.selectionCutoff L Selection.selectionCutoff_le hL secretKey h.keys h.windows message

/-- The two signing oracles are the same function: any request sequence, with repeated or failing
requests, gets the same answers. -/
theorem eval_analysisSign_funext {L : ℕ} (hL : L ≤ digestAttemptLimit) {secretKey : SecretKey}
    (h : GoodTable f secretKey L) :
    (fun message => evalWithAnswerFn f (analysisSign L secretKey message
        : OracleComp HashSpec (Option Signature))) =
      fun message => evalWithAnswerFn f (Seeded.sign secretKey message
        : OracleComp HashSpec (Option Signature)) :=
  funext (eval_analysisSign_eq_sign hL h)

/-- On a good table no honest search fails: the real signer returns a signature. -/
theorem eval_sign_isSome_of_good {L : ℕ} (hL : L ≤ digestAttemptLimit) {secretKey : SecretKey}
    (h : GoodTable f secretKey L) (message : Message) :
    (evalWithAnswerFn f (Seeded.sign secretKey message
      : OracleComp HashSpec (Option Signature))).isSome :=
  eval_sign_isSome f Selection.selectionCutoff L Selection.selectionCutoff_le hL secretKey h.keys h.windows message

/-- **Fixed signed node** on a good table: the key of layer `lay` on the path of a kept index signs
its canonical message with the reference counter and word, under both signers. -/
theorem eval_signLayer_reference_of_good {L : ℕ} {secretKey : SecretKey} (h : GoodTable f secretKey L)
    {index : Index} (hl : Landed index) (lay : Layer) :
    ∃ counter : Counter,
      ReferenceChoice.selection f secretKey.parameter lay (SignatureWitness.keyTree index lay)
          (SignatureWitness.keyLeaf index lay)
          (SignatureWitness.canonicalMessage f secretKey.parameter secretKey.seed index lay) =
        some (counter, SignatureWitness.chosenWord f secretKey.parameter secretKey.seed index lay) ∧
      SignatureWitness.chosenCounter f secretKey.parameter secretKey.seed index lay = some counter ∧
      evalWithAnswerFn f (signLayerWith Selection.selectionCutoff secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) =
        some ⟨counter, fun chain => evalWithAnswerFn f (chainWalk secretKey.parameter lay
            (treeIndexAt index lay) (leafIndexAt index lay) chain 0
            (SignatureWitness.chosenWord f secretKey.parameter secretKey.seed index lay chain).val
            (Prefix.derivedSecrets f secretKey.parameter secretKey.seed
              (lay, treeIndexAt index lay, leafIndexAt index lay, chain)) : OracleComp HashSpec Digest),
          evalWithAnswerFn f (layerPath secretKey lay (treeIndexAt index lay) (leafIndexAt index lay)
            : OracleComp HashSpec (Fin (layerHeight lay) → Digest))⟩ ∧
      evalWithAnswerFn f (Seeded.signLayer secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) =
        evalWithAnswerFn f (signLayerWith Selection.selectionCutoff secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) :=
  eval_signLayer_reference f Selection.selectionCutoff Selection.selectionCutoff_le secretKey index lay (h.keys index hl lay)

/-! ### Full trees: one randomizer -/

omit [ShakeTable] in
/-- When the signer keeps every instance, every index lands. -/
theorem landed_of_full (hfull : totalHeight ≤ subtreeHeight) (index : Index) : Landed index :=
  Nat.div_eq_of_lt (lt_of_lt_of_le index.isLt (Nat.pow_le_pow_right (by decide) hfull))

omit [ShakeTable] in
/-- When the signer keeps every instance, every window of one randomizer lands. -/
theorem windowsGood_one_of_full (f : QueryImpl HashSpec Id) (hfull : totalHeight ≤ subtreeHeight)
    (parameter : PublicParameter) (root : Digest) : WindowsGood f parameter root 1 :=
  fun _ _ => ⟨0, Nat.one_pos, landed_of_full hfull _⟩

end leanSphincs.Quantum.Truncation
