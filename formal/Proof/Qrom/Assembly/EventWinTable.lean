module

public import Proof.Qrom.Assembly.EventWin
public import Proof.Qrom.Assembly.GraphHonest

@[expose] public section

/-! # A win of the private QROM game is in the event, at an agreeing table

`win_classes_agree`: `win_classes` with the surrogates of the honest key and the only remaining
hypothesis that the digest oracle holds the table value `v s` at the honest cell of every retained
position (runtime 1 hardwires exactly this; `Stopped.RankedTable.agrees_fill`). The boundary
hypothesis is `Graph.boundaryCorrect_labels`, consistency is `consistent_of_agree`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

/-- **The four classes of a win, at a table the digest oracle agrees with.** -/
theorem win_classes_agree (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH H) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH H) P T R) o) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let f := keccakFn H R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let ots := otsSecrets f pk.parameter seed
    let fts := ftsSecrets f pk.parameter seed
    let sur := surrogates pk.parameter seed
    (∀ s : Act, H (cell pk.parameter ots fts sur s v) = v s) →
    (∃ x ∈ trace f pk m σ, H (address x) ∈ structTgt pk.parameter ots fts sur v (address x)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (canonicalMessage f pk.parameter seed (index f pk m σ) lay)
        (trace f pk m σ)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (chosenWord f pk.parameter seed (index f pk m σ) lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk m σ) lay)
          (keyLeaf (index f pk m σ) lay) seed)
        (trace f pk m σ)) ∨
    FreshCanonical f pk seed (typedLog p f (shakeFn p P T) Private.zeros o.2) m σ := by
  let := p.params
  let : ShakeTable := ⟨shakeFn p P T⟩
  intro f pk seed m σ ots fts sur hagree
  exact win_classes p H P T R o hlog hw sur v
    (consistent_of_agree p H R pk.parameter seed (shakeFn p P T) sur v hagree)
    (boundaryCorrect_labels (P := pk.parameter) (seed := seed) (v := v)) rfl

end leanSphincs.QuantumGame.Qrom.Assembly
