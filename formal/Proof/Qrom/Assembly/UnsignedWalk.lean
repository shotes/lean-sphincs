module

public import Proof.Qrom.Assembly.UnsignedLeaf

@[expose] public section

/-! # The verifier's walk with the selection-free WOTS+C classes

`leaf_reached`: at a layer of a landed index whose fold is the honest root of its tree, either the
layer has a tree hit or its recovered one-time leaf is the honest leaf, hence `UnselectedAlt` at its
key (`unselected_otsLeaf`). `layer_reach` adds this to the classical `layer_step`: a WOTS exception
found at a reached layer comes with `UnselectedAlt` at the same key. `walk_reach` and
`accepted_recovered_reach` carry it through the walk and the accepted classification.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open leanSphincs.Security leanSphincs.Security.SignatureWitness Concrete PrunedGraph

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
  (message : Message) (signature : Signature)

/-- `UnselectedAlt` at the key of layer `lay` of the forgery's path, against its honest secrets. -/
def AltAt (lay : Layer) : Prop :=
  UnselectedAlt f pk.parameter lay (keyTree (index f pk message signature) lay)
    (keyLeaf (index f pk message signature) lay)
    (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay) seed)
    (trace f pk message signature)

/-- **A reached layer**: a tree hit, or the selection-free WOTS+C classes at its key. -/
theorem leaf_reached
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) (j : Nat) (hj : j < numLayers)
    (hfold : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) j =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest)) :
    TreeHit f pk seed message signature j ∨ AltAt f pk seed message signature (layerUp j) := by
  obtain ⟨-, hlayers⟩ := verified_layers f pk message signature hverified
  have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
  simp only [hidx] at hlayers
  obtain ⟨⟨value, hvalue⟩, hrunLeaf, hrunFold⟩ := hlayers j hj
  set leaf := index f pk message signature with hleafdef
  set lay := layerUp j with hlaydef
  change layerLeaf f pk.parameter leaf signature lay (verificationMessage f pk message signature j) =
    some value at hvalue
  have hfold' : evalWithAnswerFn f (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay) value : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter lay (keyTree leaf lay) seed :
        OracleComp HashSpec Digest) := by
    rw [← hfold]
    change _ = layerFold f pk.parameter leaf signature lay
      ((layerLeaf f pk.parameter leaf signature lay
        (verificationMessage f pk message signature j)).getD 0)
    rw [hvalue, Option.getD_some]
    rfl
  have hrunFold' : ContainsRun f (trace f pk message signature)
      (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) (signaturePath signature lay)
        (layerHeight lay) value) := by
    have h := hrunFold
    change ContainsRun f _ (treeFold pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (signaturePath signature lay) (layerHeight lay)
      ((layerLeaf f pk.parameter leaf signature lay
        (verificationMessage f pk message signature j)).getD 0)) at h
    rwa [hvalue, Option.getD_some] at h
  have hkept : Kept lay (keyLeaf leaf lay) :=
    Completeness.kept_leafIndexAt leaf hland lay
  have hactive : KeyActive lay (keyTree leaf lay) (keyLeaf leaf lay) := ⟨leaf, hland, rfl, rfl⟩
  rcases inside_subtree_treeFold_witness f pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay)
      (signaturePath signature lay) value hkept hfold' with hopen | hmatch
  · have hcanonical : evalWithAnswerFn f (otsLeaf pk.parameter lay (keyTree leaf lay)
        (keyLeaf leaf lay) (verificationMessage f pk message signature j)
        (signature.layers lay).counter (signature.layers lay).chainValues :
          OracleComp HashSpec (Option Digest)) =
        some (Wots.canonicalLeaf f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)) :=
      hvalue.trans (congrArg some (hopen.1.trans (canonical_wots_leaf f pk.parameter seed _ _ _)))
    obtain ⟨candidate, hencode⟩ : ∃ candidate, evalWithAnswerFn f
        (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
          (verificationMessage f pk message signature j) (signature.layers lay).counter :
          OracleComp HashSpec (Option Encoding)) = some candidate := by
      cases henc : evalWithAnswerFn f
          (encode pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
            (verificationMessage f pk message signature j) (signature.layers lay).counter :
            OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [otsLeaf, evalWithAnswerFn_bind, henc, evalWithAnswerFn_pure,
            reduceCtorEq] at hcanonical
      | some candidate => exact ⟨candidate, rfl⟩
    exact Or.inr (unselected_otsLeaf f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
      (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed)
      (verificationMessage f pk message signature j) (signature.layers lay).counter
      (signature.layers lay).chainValues candidate (trace f pk message signature)
      hencode hrunLeaf hcanonical)
  · exact Or.inl ⟨⟨leaf, hland, rfl⟩, value, hvalue, hrunFold',
      Or.inl ⟨keyLeaf leaf lay, hactive, hmatch⟩⟩

/-- **`layer_step` with the selection-free classes**: a WOTS exception at a reached layer comes with
`UnselectedAlt` at its key. -/
theorem layer_reach
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) (j : Nat) (hj : j < numLayers)
    (hfold : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) j =
      evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
        (keyTree (index f pk message signature) (layerUp j)) seed : OracleComp HashSpec Digest)) :
    (ChosenLayer f pk seed message signature (layerUp j) ∧
        verificationMessage f pk message signature j =
          canonicalMessage f pk.parameter seed (index f pk message signature) (layerUp j)) ∨
      TreeHit f pk seed message signature j ∨
      (WotsException f pk seed message signature (layerUp j) ∧
        AltAt f pk seed message signature (layerUp j)) := by
  rcases layer_step f pk seed message signature hverified hland j hj hfold with h | h | hw
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases leaf_reached f pk seed message signature hverified hland j hj hfold with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hw, h⟩)

/-- **The walk with the selection-free classes.** -/
theorem walk_reach
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = true)
    (hland : Landed (index f pk message signature)) :
    ∀ j, j < numLayers →
      walkFold f pk.parameter (index f pk message signature) signature
          (verificationFors f pk message signature) j =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
          (keyTree (index f pk message signature) (layerUp j)) seed :
            OracleComp HashSpec Digest) →
      ((∀ j', j' ≤ j → ChosenLayer f pk seed message signature (layerUp j')) ∧
          verificationFors f pk message signature = canonicalFors f pk.parameter seed
            (index f pk message signature)) ∨
        (∃ j', j' ≤ j ∧ TreeHit f pk seed message signature j') ∨
        (∃ j', j' ≤ j ∧ WotsException f pk seed message signature (layerUp j') ∧
          AltAt f pk seed message signature (layerUp j')) := by
  intro j
  induction j with
  | zero =>
      intro hj hfold
      rcases layer_reach f pk seed message signature hverified hland 0 hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · left
        refine ⟨fun j' hj' ↦ by rw [Nat.le_zero.mp hj']; exact hchosen, ?_⟩
        rw [canonicalMessage_bottom] at hmsg
        exact bytesLE_injective hmsg
      · exact Or.inr (Or.inl ⟨0, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨0, le_rfl, hwots⟩)
  | succ j ih =>
      intro hj hfold
      rcases layer_reach f pk seed message signature hverified hland (j + 1) hj hfold with
        ⟨hchosen, hmsg⟩ | htree | hwots
      · rw [canonicalMessage_succ f pk.parameter seed _ j hj] at hmsg
        have hbelow : walkFold f pk.parameter (index f pk message signature) signature
            (verificationFors f pk message signature) j =
            evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp j)
              (keyTree (index f pk message signature) (layerUp j)) seed :
                OracleComp HashSpec Digest) := by
          have h : rootPayload (walkFold f pk.parameter (index f pk message signature) signature
              (verificationFors f pk message signature) j) = _ := hmsg
          exact bytesLE_injective h
        rcases ih (by omega) hbelow with ⟨hall, hfors⟩ | ⟨j', hj', htree⟩ | ⟨j', hj', hwots⟩
        · refine Or.inl ⟨fun j' hj' ↦ ?_, hfors⟩
          rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
          · exact hall j' (by omega)
          · rw [show j' = j + 1 by omega]; exact hchosen
        · exact Or.inr (Or.inl ⟨j', by omega, htree⟩)
        · exact Or.inr (Or.inr ⟨j', by omega, hwots⟩)
      · exact Or.inr (Or.inl ⟨j + 1, le_rfl, htree⟩)
      · exact Or.inr (Or.inr ⟨j + 1, le_rfl, hwots⟩)

/-- **The accepted classification with the selection-free classes**: a recovered opening, a tree
hit, or a WOTS exception at a landed key that also has `UnselectedAlt`. -/
theorem accepted_recovered_reach (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      RecoveredOpening f pk seed message signature counter) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ∃ lay, WotsException f pk seed message signature lay ∧
        AltAt f pk seed message signature lay) := by
  by_cases hland : Landed (index f pk message signature)
  · obtain ⟨hpk, -⟩ := verified_layers f pk message signature hverified
    have hidx : verificationIndex f pk message signature = index f pk message signature := rfl
    simp only [hidx] at hpk
    have htop : layerUp (numLayers - 1) = topLayer := layerUp_top
    have hd : numLayers - 1 < numLayers := Nat.sub_lt numLayers_pos Nat.one_pos
    have hfoldTop : walkFold f pk.parameter (index f pk message signature) signature
        (verificationFors f pk message signature) (numLayers - 1) =
        evalWithAnswerFn f (Seeded.treeRoot pk.parameter (layerUp (numLayers - 1))
          (keyTree (index f pk message signature) (layerUp (numLayers - 1))) seed :
            OracleComp HashSpec Digest) := by
      rw [htop]
      simp only [keyTree, Completeness.treeIndexAt_top, ← hroot]
      exact hpk
    rcases walk_reach f pk seed message signature hverified hland (numLayers - 1) hd hfoldTop with
      ⟨hall, hfors⟩ | ⟨j, hj, htree⟩ | ⟨j, hj, hwots⟩
    · have hchosen : ∀ lay, ChosenLayer f pk seed message signature lay := by
        intro lay
        have hlay : layerUp (numLayers - 1 - lay.val) = lay := by
          apply Fin.ext; simp only [layerUp]; have := lay.isLt; omega
        rw [← hlay]
        exact hall _ (by omega)
      choose counter hcounter hcanon using hchosen
      exact Or.inl ⟨counter, hcounter, hland, hcanon, hfors⟩
    · exact Or.inr (Or.inl ⟨j, by omega, htree⟩)
    · exact Or.inr (Or.inr ⟨hland, layerUp j, hwots⟩)
  · rcases accepted_recovered_classification f pk seed message signature hb hroot hverified with
      ⟨-, -, h, -⟩ | h | ⟨h, -⟩
    · exact absurd h hland
    · exact Or.inr (Or.inl h)
    · exact absurd h hland

end leanSphincs.QuantumGame.Qrom.Assembly
