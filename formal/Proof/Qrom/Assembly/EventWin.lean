module

public import Proof.Qrom.Assembly.EventClassify
public import Proof.Qrom.Assembly.EventBridge
public import Proof.Qrom.Assembly.EventTrace
public import Proof.Qrom.Assembly.EventTargets

@[expose] public section

/-! # A win of the private QROM game is in the event

For the private honest party of Q1 (`Private.detached p (publicH H) P T R`, both profiles), a winning
output whose log is the signer's answers lands in one of four classes, each read off the verifier's
trace against the digest oracle `H : Address → DigestResponse` (`win_classes`):

* **a cell in its fixed structural target**: a queried input `x` whose cell `address x` holds
  `H (address x) ∈ structTgt …` (`EventTargets`, fresh fraction `2^-160`), relative to the
  structural table `v` and surrogates `sur` of the honest graph;
* **a WOTS+C encoding match** at a landed key (selection);
* **a hidden chain predecessor** at a landed key (hidden mass);
* **the canonical opening of a fresh message/randomizer pair** whose digest input is queried, covered
  by the transcript's disclosures or querying an unrevealed FORS secret.

The hypotheses are on the table only: the canonical labels of `v` are consistent with the actual
honest computation (`Consistent`), carry the surrogates at the boundary (`BoundaryCorrect`), and
`sur` are the actual surrogates. The forgery, the log and the adversary are arbitrary.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

/-- **The four classes of a win of the private QROM game.** -/
theorem win_classes (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH H) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH H) P T R) o)
    (sur : @Fin (@maxLayerHeight p.params) → @Digest p.params)
    (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let f := keccakFn H R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    Consistent f pk.parameter seed (labels sur v) →
    BoundaryCorrect pk.parameter seed (labels sur v) →
    surrogates pk.parameter seed = sur →
    (∃ x ∈ trace f pk m σ, H (address x) ∈
      structTgt pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed) sur v
        (address x)) ∨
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
  intro f pk seed m σ hcons hbound hsur
  subst hsur
  rcases event_classes f pk seed (labels _ v) hcons hbound _ m σ
      (event_of_wins_detached p H P T R o hlog hw) with ⟨x, hx, hmem⟩ | h | h | h
  · refine Or.inl ⟨x, hx, ?_⟩
    obtain ⟨hlen, h128⟩ := fit_of_mem_trace f pk m σ hx
    show truncateHash (out (H (address x))) ∈ targets pk.parameter
      (refTable pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) v)
      (unaddr (address x))
    rw [unaddr_address hlen]
    have hf : out (H (address x)) = f x := (keccakFn_of_ne H R h128).symm
    rw [hf]
    exact hmem
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
/-- **Consistency from table agreement.** If the digest oracle holds the table value at the honest
cell of every retained position, the canonical labels are consistent with the private game's
Keccak-256: canonical inputs have `42 + 20 k` bytes, never `112`. -/
theorem consistent_of_agree (p : Profile) (H : Digests) (R : Private.Bases)
    (P : @PublicParameter p.params) (seed : MasterSeed) (sh : HashInput → @ShakeOutput p.params)
    (sur : @Fin (@maxLayerHeight p.params) → @Digest p.params) (v : @Act p.params → DigestResponse) :
    letI := p.params
    letI : ShakeTable := ⟨sh⟩
    (∀ s : Act, H (cell P (otsSecrets (keccakFn H R) P seed) (ftsSecrets (keccakFn H R) P seed)
      sur s v) = v s) →
    Consistent (keccakFn H R) P seed (labels sur v) := by
  let := p.params
  let : ShakeTable := ⟨sh⟩
  intro hagree position hactive
  let s : Act := ⟨position, hactive⟩
  obtain ⟨k, hk, hlen⟩ := length_input P (otsSecrets (keccakFn H R) P seed)
    (ftsSecrets (keccakFn H R) P seed) sur s v
  have h128 : (input P (otsSecrets (keccakFn H R) P seed) (ftsSecrets (keccakFn H R) P seed) sur s
      v).length ≠ 112 := by omega
  change labels sur v s.1 = keccakFn H R (input P (otsSecrets (keccakFn H R) P seed)
    (ftsSecrets (keccakFn H R) P seed) sur s v)
  rw [keccakFn_of_ne H R h128, labels_active]
  exact congrArg out (hagree s).symm

end leanSphincs.QuantumGame.Qrom.Assembly
