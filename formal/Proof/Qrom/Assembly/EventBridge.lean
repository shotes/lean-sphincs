module

public import Proof.Quantum.Classification.Event
public import Proof.Classification.Win

@[expose] public section

/-! # C1's event as fixed structural targets, selections, hidden queries and coverage

At a fixed Keccak-256 `f` whose canonical graph labels are consistent with the honest computation
(`GraphCorrectness.Consistent`) and whose boundary carries the surrogates (`BoundaryCorrect`), C1's
`Event` of an accepted forgery splits into four classes, each a predicate of the verifier's trace
(`event_classes`):

* **a fixed structural target**: a queried input whose 160-bit truncated output is the target of its
  tweak in the reference table (`HiddenBridge.graphTable`): the honest value of an active position
  at a non-canonical input, or a surrogate at its boundary address (tree hits, WOTS+C leaf and chain
  output matches, forward matches, FORS leaf, node and roots matches);
* **a WOTS+C encoding match** at a landed key (the qualifying selection class);
* **a hidden chain predecessor** at a landed key (a contact through the true hidden predecessor);
* **the canonical opening of a fresh pair**, covered or querying an unrevealed FORS secret.

The quantum ledger charges the first class at the fixed-target fraction `2^-160`, the second at the
selection rate, the third through the hidden mass, and the last through coverage or hidden mass.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

variable [Params] [ShakeTable]

/-- **The four classes of C1's event.** -/
theorem event_classes (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (labels : CanonicalGraphLabels) (hcons : Consistent f pk.parameter seed labels)
    (hbound : BoundaryCorrect pk.parameter seed labels) (transcript : Transcript)
    (message : Message) (signature : Signature)
    (h : Event f pk seed transcript message signature) :
    (∃ x ∈ trace f pk message signature, truncateHash (f x) ∈
      targets pk.parameter (graphTable f pk.parameter seed labels) x) ∨
    (Landed (index f pk message signature) ∧ ∃ lay : Layer,
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
        (trace f pk message signature)) ∨
    (Landed (index f pk message signature) ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (chosenWord f pk.parameter seed (index f pk message signature) lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) seed)
        (trace f pk message signature)) ∨
    FreshCanonical f pk seed transcript message signature := by
  rcases h with ⟨j, -, htree⟩ | ⟨hland, lay, hw⟩ | ⟨hland, hfors⟩ | hfresh
  · exact Or.inl (treeHit_hit f pk.parameter seed labels hcons hbound pk rfl message signature j htree)
  · have hactive : PrunedGraph.KeyActive lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay) := ⟨_, hland, rfl, rfl⟩
    rcases hw with henc | hleaf | ⟨chain, step, payload, -, hmem, hhit⟩ | ⟨chain, hcontact⟩
    · exact Or.inr (Or.inl ⟨hland, lay, henc⟩)
    · exact Or.inl (leafOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hleaf)
    · exact Or.inl (chainOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _
        ⟨chain, step, payload, hmem, hhit⟩)
    · rcases Wots.Contact.hidden_or_output hcontact with hhid | hout
      · exact Or.inr (Or.inr (Or.inl ⟨hland, lay, hhid⟩))
      · exact Or.inl (chainOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hout)
  · obtain ⟨x, hx, hmem⟩ := forsException_hit f pk.parameter seed labels hcons _ _ _ hfors.1
    exact Or.inl ⟨x, verification_fors_run f pk message signature x hx, hmem⟩
  · exact Or.inr (Or.inr (Or.inr hfresh))

end leanSphincs.QuantumGame.Qrom.Assembly
