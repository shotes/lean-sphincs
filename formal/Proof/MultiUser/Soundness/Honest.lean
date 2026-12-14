module

public import Proof.MultiUser.Soundness.Walk
public import Proof.Classification.Hidden

@[expose] public section

/-!
# Honest values along a canonical path

Facts about the one-oracle world used to name the honest input behind a match of the single-user
classification: the payload of a node over two children read in path order (`ordered_children`),
the value that the canonical authentication path of a kept leaf reaches at every level of a layer's
tree (a node of the kept part, then a node of the spine) and of a FORS tree, and that a word of the
target-sum code has a digit below the top of its chain (`exists_digit_lt`).
-/

open OracleComp OracleSpec

namespace leanSphincs.MultiUser.Core

open Concrete Security

variable [Params]

theorem div_two_pow_succ (n level : Nat) : n / 2 ^ (level + 1) = n / 2 ^ level / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- The payload of the node above position `n / 2^level`, read in path order (the current node and
its sibling, ordered by bit `level` of `n`), is the payload of its two children in index order. -/
theorem ordered_children (n level : Nat) (g : Nat → Digest) :
    orderedPayload (n.testBit level) (g (n / 2 ^ level)) (g (Nat.xor (n / 2 ^ level) 1)) =
      nodePayload (g (2 * (n / 2 ^ (level + 1)))) (g (2 * (n / 2 ^ (level + 1)) + 1)) := by
  have hb : n.testBit level = (n / 2 ^ level).testBit 0 := by
    simpa only [Nat.zero_add] using Nat.testBit_add n 0 level
  rw [hb, div_two_pow_succ]
  generalize n / 2 ^ level = q
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have hbit : q.testBit 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp h
    have hx : Nat.xor q 1 = 2 * (q / 2) + 1 := by
      show q ^^^ 1 = _
      rw [Nat.xor_one_of_even (Nat.even_iff.mpr h)]
      omega
    have hq : q = 2 * (q / 2) := by omega
    rw [hbit, hx]
    simp only [orderedPayload, Bool.false_eq_true, ↓reduceIte]
    rw [← hq]
  · have hbit : q.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp h
    have hx : Nat.xor q 1 = 2 * (q / 2) := by
      show q ^^^ 1 = _
      rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr h)]
      omega
    have hq : q = 2 * (q / 2) + 1 := by omega
    rw [hbit, hx]
    simp only [orderedPayload, ↓reduceIte]
    rw [← hq]

theorem orderedPayload_length (bit : Bool) (current sibling : Digest) :
    (orderedPayload bit current sibling).length = 2 * hashBytes := by
  unfold orderedPayload
  split <;> exact Short.nodePayload_length _ _

/-- A word of the target-sum code has a digit below the top of its chain: the digits sum to
`375 < 40 · 15`. -/
theorem exists_digit_lt {word : Encoding} (hword : TargetSum.Valid word) :
    ∃ chainIdx, (word chainIdx).val < chainLength - 1 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ chainIdx, (word chainIdx).val = chainLength - 1 :=
    fun chainIdx => le_antisymm (Nat.le_pred_of_lt (word chainIdx).isLt) (hcon chainIdx)
  have hsum : TargetSum.sum word = numChains * (chainLength - 1) := by
    simp only [TargetSum.sum, hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hvalid : TargetSum.sum word = targetSum := hword
  rw [hsum, numChains_eq, chainLength_eq, targetSum_eq] at hvalid
  omega

section Paths

variable [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
  (tree : TreeIndex) (seed : MasterSeed)

theorem canonicalTreePath_below (ref : LeafIndex) (level : Nat) (hlevel : level < keptHeight lay) :
    canonicalTreePath f parameter lay tree seed ref level =
      Completeness.node f parameter lay tree seed level (Nat.xor (ref.val / 2 ^ level) 1) := by
  have hl : level < layerHeight lay := lt_of_lt_of_le hlevel (Completeness.keptHeight_le lay)
  rw [canonicalTreePath, dite_eq_left hl, Completeness.eval_treePath, ite_eq_left hlevel]

/-- Below the top of the kept part, the canonical path of a leaf reaches the honest node above it. -/
theorem merkleValue_canonical_below (ref : LeafIndex) (level : Nat)
    (hlevel : level ≤ keptHeight lay) :
    merkleValue f parameter (fun height index => .node lay tree height index) ref.val
        (canonicalTreePath f parameter lay tree seed ref)
        (Completeness.node f parameter lay tree seed 0 ref.val) level =
      Completeness.node f parameter lay tree seed level (ref.val / 2 ^ level) := by
  rw [merkleValue, merkleFold_treeFold]
  exact Completeness.eval_treeFold_path f parameter lay tree seed ref _ level
    (fun l hl => canonicalTreePath_below f parameter lay tree seed ref l (by omega))

/-- Above the kept part, the canonical path of a kept leaf reaches the node of the spine. -/
theorem merkleValue_canonical_spine (ref : LeafIndex) (hkept : Kept lay ref) (steps : Nat)
    (hsteps : keptHeight lay + steps ≤ layerHeight lay) :
    merkleValue f parameter (fun height index => .node lay tree height index) ref.val
        (canonicalTreePath f parameter lay tree seed ref)
        (Completeness.node f parameter lay tree seed 0 ref.val) (keptHeight lay + steps) =
      evalWithAnswerFn f (Seeded.spineNode parameter lay tree
        (Completeness.surrogateValue parameter seed)
        (Completeness.node f parameter lay tree seed (keptHeight lay) 0) steps :
          OracleComp HashSpec Digest) := by
  rw [merkleValue, merkleFold_treeFold]
  exact Completeness.eval_treeFold_spine f parameter lay tree seed ref hkept _ _
    (fun l hl => canonicalTreePath_below f parameter lay tree seed ref l hl) steps
    (fun t ht => canonicalTreePath_surrogate f parameter lay tree seed ref _
      (Nat.le_add_right _ _) (by omega))

end Paths

section ForsPaths

variable [ShakeTable] (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index)
  (κ : FTree) (seed : MasterSeed)

theorem forsDomain_succ (level node : Nat) (hlevel : level < forsHeight)
    (hnode : node < 2 ^ forsHeight) :
    Fors.forsDomain index κ (level + 1) node = .forsNode index κ ⟨level, hlevel⟩ ⟨node, hnode⟩ := by
  rw [Fors.forsDomain, dite_eq_left ⟨by omega, by omega⟩]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hnode)

/-- The canonical opening of a FORS leaf reaches the honest node above it at every level. -/
theorem merkleValue_fors_canonical (leaf : FLeaf) (level : Nat) (hlevel : level ≤ forsHeight) :
    merkleValue f parameter (Fors.forsDomain index κ) leaf.val
        (Fors.extendPath (Fors.canonicalPath f parameter index κ seed leaf))
        (Fors.leafValue f parameter index κ leaf
          (Completeness.forsSecretValue f parameter index κ seed leaf)) level =
      Completeness.forsNodeValue f parameter index κ seed level (leaf.val / 2 ^ level) := by
  rw [merkleValue, Fors.merkleFold_forsFold _ _ _ _ _ _ hlevel, Fors.leafValue_canonical]
  exact Completeness.eval_forsFold_path f parameter index κ seed leaf _ level hlevel
    (fun _ _ _ => rfl)

theorem extendPath_canonical (leaf : FLeaf) (level : Nat) (hlevel : level < forsHeight) :
    Fors.extendPath (Fors.canonicalPath f parameter index κ seed leaf) level =
      Completeness.forsNodeValue f parameter index κ seed level (Nat.xor (leaf.val / 2 ^ level) 1) := by
  rw [Fors.extendPath, dite_eq_left hlevel]
  rfl

end ForsPaths

end leanSphincs.MultiUser.Core

end
