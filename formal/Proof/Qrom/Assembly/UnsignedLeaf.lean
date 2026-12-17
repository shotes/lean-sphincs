module

public import Proof.Quantum.Classification.Event

@[expose] public section

/-! # A reached WOTS+C leaf without the honest selection

The verifier recovers the WOTS+C leaf of a key from its message, counter and chain values. When the
recovered leaf is the honest leaf (the tree above folds to the honest root), the classical walk
compares the decoded word with the honest *selected* word. For a key that was never signed that
comparison is useless (the honest selection is unknown to everyone), and it is not needed:

* the decoded word is a codeword, so its digit sum is `T = 375 < 40 · 15` and some digit is below the
  top `w - 1 = 15` (`exists_digit_lt`);
* the endpoints are the honest endpoints, or a distinct endpoint vector reaches the honest leaf
  (a leaf output match);
* walking the chain of that digit backward from the honest endpoint, either some queried chain input
  above it is a distinct input reaching the honest next value (a chain output match), or the
  signature's value *is* the honest chain value at that digit, and the verifier queried its chain
  input: a hidden predecessor below the top word `topWord` (all steps `< 15`, including the secret
  chain start at step `0`).

`unselected_otsLeaf` states this with no reference to the honest selection (`UnselectedAlt`).
`layer_reach` and `walk_reach` thread it through the verifier's walk down the layers: at the first
layer whose recovered leaf is honest but whose opening is not the chosen one, the WOTS exception comes
with `UnselectedAlt` at the same key. `accepted_recovered_reach` is the accepted classification with
this extra conjunct.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open leanSphincs.Security leanSphincs.Security.SignatureWitness Concrete PrunedGraph Chain

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath encode

variable [Params]

/-- The top word: every chain at its last position `w - 1`. -/
def topWord : Encoding := fun _ ↦ ⟨chainLength - 1, Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩

/-- **A codeword has a digit below the top**: `T = 375 < 40 · 15`. -/
theorem exists_digit_lt {word : Encoding} (h : TargetSum.Valid word) :
    ∃ i, (word i).val < chainLength - 1 := by
  by_contra hall
  push Not at hall
  have hs : TargetSum.sum word = ∑ _i : ChainIndex, (chainLength - 1) :=
    Finset.sum_congr rfl fun i _ ↦ le_antisymm (Nat.le_pred_of_lt (word i).isLt) (hall i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hv : TargetSum.sum word = targetSum := h
  rw [hv, targetSum_eq, numChains_eq, chainLength_eq] at hs
  omega

variable [ShakeTable]

/-- The selection-free WOTS+C classes of a reached leaf: a leaf output match, a chain output match,
or a queried honest chain input strictly below the top (never disclosed at an unsigned key). -/
def UnselectedAlt (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secret : ChainIndex → Digest) (trace : List HashInput) :
    Prop :=
  Wots.LeafOutputMatch f parameter lay tree leaf secret trace ∨
    Wots.ChainOutputMatch f parameter lay tree leaf secret trace ∨
    Wots.HiddenPredecessor f parameter lay tree leaf topWord secret trace

/-- **A reached leaf without the honest selection.** If the verifier's recovered one-time leaf is the
honest leaf, its trace has a leaf output match, a chain output match, or a queried honest chain input
below the top. -/
theorem unselected_otsLeaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (secret : ChainIndex → Digest) (message : HashInput)
    (counter : Counter) (values : ChainIndex → Digest) (candidate : Encoding)
    (trace : List HashInput)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (hleaf : evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values :
      OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf f parameter lay tree leaf secret)) :
    UnselectedAlt f parameter lay tree leaf secret trace := by
  let endpoints := fun index ↦ evalWithAnswerFn f
    (recoverChain parameter lay tree leaf index (candidate index) (values index) :
      OracleComp HashSpec Digest)
  have heval : evalWithAnswerFn f (leafHash parameter lay tree leaf endpoints :
      OracleComp HashSpec Digest) = Wots.canonicalLeaf f parameter lay tree leaf secret := by
    simpa only [otsLeaf, evalWithAnswerFn_bind, hencode, Completeness.eval_sequenceFin,
      evalWithAnswerFn_pure, Option.some.injEq, endpoints] using hleaf
  by_cases hp : leafPayload endpoints = leafPayload
      (fun index ↦ honestChain f parameter lay tree leaf index (secret index) (chainLength - 1))
  · have hend := fun index ↦ congrFun (Wots.leafPayload_injective hp) index
    obtain ⟨index, hlt⟩ := exists_digit_lt (EncodingCode.decode_valid
      (Wots.decode_of_encode f parameter lay tree leaf message counter candidate hencode))
    have hc := Wots.otsLeaf_chain_run f parameter lay tree leaf message counter values candidate
      trace hencode hrun index
    by_cases hforward : ForwardMatch f parameter lay tree leaf index (secret index)
        (candidate index) trace
    · obtain ⟨step, payload, -, hmem, hhit⟩ := hforward
      exact Or.inr (Or.inl ⟨index, step, payload, hmem, hhit⟩)
    · have hval := recover_value f parameter lay tree leaf index (secret index) (candidate index)
        (candidate index) (values index) trace le_rfl (hend index) hc hforward
      have hlt' : (candidate index).val + 0 < chainLength - 1 := by omega
      have hmem := chainWalk_query_mem f parameter lay tree leaf index (candidate index).val
        (chainLength - 1 - (candidate index).val) (values index) 0 (by omega) hlt'
      have hw : walkValue f parameter lay tree leaf index (candidate index).val (values index) 0 =
          values index := by
        simp only [walkValue, chainWalk, evalWithAnswerFn_pure]
      rw [hw] at hmem
      have htr := hc _ hmem
      rw [hval] at htr
      exact Or.inr (Or.inr ⟨index, ⟨(candidate index).val, hlt⟩,
        show (candidate index).val < chainLength - 1 from hlt, htr⟩)
  · exact Or.inl ⟨endpoints, hp,
      hrun _ (Wots.otsLeaf_leaf_query_mem f parameter lay tree leaf message counter values candidate
        hencode),
      by simpa only [leafHash, Completeness.eval_tweakableHash] using heval⟩

end leanSphincs.QuantumGame.Qrom.Assembly
