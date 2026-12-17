module

public import Proof.Qrom.Assembly.UnsignedWalk
public import Proof.Qrom.Assembly.WinHitWired

@[expose] public section

/-! # C1's event with the selection-free WOTS+C classes, through the private game

`EventR` is C1's `Event` whose WOTS+C disjunct also carries `AltAt` at the same landed key: a leaf
output match, a chain output match, or a queried honest chain input below the top word. It holds for
every accepted, non-replayed forgery (`eventR_of_key`, `eventR_fixed`), hence for every win of the
private game (`eventR_of_wins_detached`).

In the four classes (`classesR`, `win_classesR`, `win_classesR_wired`) the WOTS+C encoding match is
then strengthened to **an encoding match together with a queried honest chain input below the top
at the same key** (`Wots.HiddenPredecessor … topWord …`): the leaf and chain output alternatives are
structural targets. At a key the transcript never signed, every honest chain value below the top is
undisclosed, so this is a nondisclosure hit that does not mention the honest selection.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

section event

variable [Params] [ShakeTable]

/-- C1's event with `AltAt` at the WOTS+C key. -/
def EventR (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (transcript : Transcript) (message : Message) (signature : Signature) : Prop :=
  (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
  (Landed (index f pk message signature) ∧ ∃ lay, WotsEvent f pk seed message signature lay ∧
    AltAt f pk seed message signature lay) ∨
  (Landed (index f pk message signature) ∧ ForsException f pk seed message signature) ∨
  FreshCanonical f pk seed transcript message signature

/-- **The full accepted classification with the selection-free classes.** -/
theorem accepted_full_reach (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (seed : MasterSeed) (message : Message) (signature : Signature) (hb : 0 < keptHeight topLayer)
    (hroot : pk.root = evalWithAnswerFn f
      (Seeded.treeRoot pk.parameter topLayer rootTree seed : OracleComp HashSpec Digest))
    (hverified : evalWithAnswerFn f
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    (∃ counter : Layer → Counter,
      (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay =
        some (counter lay)) ∧
      CanonicalOpening f pk seed message signature counter
        (chosenWord f pk.parameter seed (index f pk message signature))) ∨
    (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
    (Landed (index f pk message signature) ∧
      ((∃ lay, WotsException f pk seed message signature lay ∧
          AltAt f pk seed message signature lay) ∨
        ForsException f pk seed message signature)) := by
  rcases accepted_recovered_reach f pk seed message signature hb hroot hverified with
    ⟨counter, hcounter, hland, hlayers, hfors⟩ | htree | ⟨hland, hwots⟩
  · rcases Fors.recover_classification f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors
        hfors with hforsOpening | hforsException
    · exact Or.inl ⟨counter, hcounter, hland, hlayers, hforsOpening⟩
    · refine Or.inr (Or.inr ⟨hland, Or.inr ⟨hforsException, ?_⟩⟩)
      obtain ⟨input, canonicalInput, hinput, hne, hout⟩ :=
        Fors.Exception.queried_output_match f pk.parameter (index f pk message signature) seed
          (digestLeaves (verificationDigest f pk message signature)) signature.fors
          hforsException
      exact ⟨input, canonicalInput, verification_fors_run f pk message signature input hinput, hne,
        hout⟩
  · exact Or.inr (Or.inl htree)
  · exact Or.inr (Or.inr ⟨hland, Or.inl hwots⟩)

/-- **`EventR` for a consistent honest key.** -/
theorem eventR_of_key (f : QueryImpl HashSpec Id) (hb : 0 < keptHeight topLayer)
    (sk : Seeded.SecretKey)
    (hroot : sk.root = evalWithAnswerFn f
      (Seeded.treeRoot sk.parameter topLayer rootTree sk.seed : OracleComp HashSpec Digest))
    (hkept : Completeness.KeptCorrect f sk)
    (transcript : Transcript) (hreal : Realizable f sk transcript)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify ⟨sk.root, sk.parameter⟩ message signature :
      OracleComp HashSpec Bool) = true)
    (hfresh : ¬Replay transcript message signature) :
    EventR f ⟨sk.root, sk.parameter⟩ sk.seed transcript message signature := by
  rcases accepted_full_reach f ⟨sk.root, sk.parameter⟩ sk.seed message signature hb hroot
    hverified with ⟨counter, hchosen, hcanonical⟩ | htree | ⟨hland, ⟨lay, hwots, halt⟩ | hfors⟩
  · by_cases hpair : PairSigned transcript message signature.randomness
    · exfalso
      obtain ⟨entry, hentry, honest, hsome, hmessage, hrandomness⟩ := hpair
      have hsign : evalWithAnswerFn f (Seeded.sign sk message :
          OracleComp HashSpec (Option Signature)) = some honest := by
        rw [← hmessage, ← hreal entry hentry]
        exact hsome
      have heq := eq_of_canonical_signed f sk hkept message signature honest hsign hrandomness
        counter hchosen hcanonical
      exact hfresh ⟨entry, hentry, hmessage, hsome.trans (congrArg some heq.symm)⟩
    · refine Or.inr (Or.inr (Or.inr ⟨⟨counter, hchosen, hcanonical⟩, hpair,
        digestInput_mem f _ message signature, ?_⟩))
      exact Fors.Opening.covered_or_hidden f _ _ sk.seed _ signature.fors _ _ hcanonical.2.2
        (verification_fors_run f _ message signature)
  · exact Or.inl htree
  · exact Or.inr (Or.inl ⟨hland, lay, wotsEvent_of_exception f _ sk.seed message signature lay hwots,
      halt⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hland, hfors⟩))

/-- **`EventR` under the key that key generation returns.** -/
theorem eventR_of_keygen (f : QueryImpl HashSpec Id) (hb : 0 < keptHeight topLayer)
    (seed : MasterSeed) (pk : PublicKey) (sk : Seeded.SecretKey)
    (hkey : evalWithAnswerFn f (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) = (pk, sk))
    (transcript : Transcript) (hreal : Realizable f sk transcript)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = true)
    (hfresh : ¬Replay transcript message signature) :
    EventR f pk seed transcript message signature := by
  generalize hkeys : evalWithAnswerFn f (deriveKeys seed : OracleComp HashSpec ShakeOutput) = keys
  generalize hrootval : evalWithAnswerFn f
    (Seeded.treeRoot (keyParameter keys) topLayer rootTree seed : OracleComp HashSpec Digest) = root
  rw [eval_keygenFromSeed_honestKey f seed keys hkeys root hrootval, Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl⟩ := hkey
  exact eventR_of_key f hb _ hrootval.symm
    (keptCorrect_honestKey f seed (keyParameter keys) root (keyPrf keys)) transcript hreal message
    signature hverified hfresh

end event

/-- **`EventR` for the real algorithms at fixed functions.** -/
theorem eventR_fixed [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (hb : 0 < keptHeight topLayer) (seed : MasterSeed)
    (transcript : Transcript)
    (hreal : ∀ entry ∈ transcript, entry.2 = fixedSign f T (fixedKeys f T seed).2 entry.1)
    (message : Message) (signature : Signature)
    (hverified : fixedVerify f (fixedKeys f T seed).1 message signature = true)
    (hfresh : ¬Replay transcript message signature) :
    letI : ShakeTable := ⟨T⟩
    EventR f (fixedKeys f T seed).1 seed transcript message signature := by
  let _ : ShakeTable := ⟨T⟩
  have hk : evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) seed) = fixedKeys f T seed :=
    @Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (Rpm.idHash f) (Rpm.idShake T) (Rpm.tableEvalHom f T) seed
  have hs : ∀ sk message, evalWithAnswerFn f (@Seeded.sign _ (OracleComp HashSpec) _ _
      (@shakeTableCall _ ⟨T⟩) sk message) = fixedSign f T sk message :=
    fun sk message ↦ @Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (Rpm.idHash f) (Rpm.idShake T) (Rpm.tableEvalHom f T) sk message
  have hv : ∀ pk, evalWithAnswerFn f (Concrete.verify pk message signature :
      OracleComp HashSpec Bool) = fixedVerify f pk message signature :=
    fun pk ↦ @Security.Natural.SchemeHom.map_verify _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (Rpm.idHash f) (Rpm.idShake T) (Rpm.tableEvalHom f T) pk message signature
  exact eventR_of_keygen f hb seed _ _ hk transcript
    (fun entry hentry ↦ (hreal entry hentry).trans (hs _ _).symm) message signature
    ((hv _).trans hverified) hfresh

section wins

variable (p : Profile) {G : Hashes Id} {f : QueryImpl HashSpec Id}
  {Tsh : HashInput → @ShakeOutput p.params}

/-- **`EventR` for the byte game at agreeing hashes.** -/
theorem eventR_of_wins (hG : @HashesAgree p.params G f Tsh) (s : Seed) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (honest p s G).sign e.1) (hw : wins (honest p s G) o) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    EventR f (keysOf p f Tsh s).1 (decSeed s) (typedLog p f Tsh s o.2) (decMessage o.1.1)
      (decSignature p o.1.2) := by
  let := p.params
  obtain ⟨hv, hfresh⟩ := hw
  rw [honest_verify hG, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlen, hv⟩ := hv
  refine eventR_fixed f Tsh (keptHeight_top_pos p) (decSeed s) _ (fun e he ↦ ?_) _ _ hv ?_
  · obtain ⟨e', -, rfl⟩ := List.mem_map.mp he
    rfl
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have hm : e'.1 = o.1.1 := by
      have := congrArg reqOf h1
      rwa [reqOf_decMessage, reqOf_decMessage] at this
    refine hfresh ?_
    have hs : e'.2 = some o.1.2 := by
      rw [hlog e' he', honest_sign hG]
      change Option.map (@encSignature p.params)
        (signOf p f Tsh (keysOf p f Tsh s).2 (decMessage e'.1)) = _
      rw [show signOf p f Tsh (keysOf p f Tsh s).2 (decMessage e'.1) =
        some (decSignature p o.1.2) from h2, Option.map_some, encSignature_decSignature p _ hlen]
    have : e' = (o.1.1, some o.1.2) := Prod.ext hm hs
    exact this ▸ he'

/-- **`EventR` for the private QROM game.** -/
theorem eventR_of_wins_detached (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH H) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH H) P T R) o) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    EventR (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T) Private.zeros).1
      (decSeed Private.zeros) (typedLog p (keccakFn H R) (shakeFn p P T) Private.zeros o.2)
      (decMessage o.1.1) (decSignature p o.1.2) :=
  eventR_of_wins p (hashesAgree_detached p H P T R) Private.zeros o hlog hw

end wins

/-! ### The four classes, the encoding match with a hidden chain input below the top -/

section classes

variable [Params] [ShakeTable]

/-- **The four classes of `EventR`.** An encoding match comes with a queried honest chain input
below the top word at the same key. -/
theorem classesR (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (labels : CanonicalGraphLabels) (hcons : Consistent f pk.parameter seed labels)
    (hbound : BoundaryCorrect pk.parameter seed labels) (transcript : Transcript)
    (message : Message) (signature : Signature)
    (h : EventR f pk seed transcript message signature) :
    (∃ x ∈ trace f pk message signature, truncateHash (f x) ∈
      targets pk.parameter (graphTable f pk.parameter seed labels) x) ∨
    (Landed (index f pk message signature) ∧ ∃ lay : Layer,
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
        (trace f pk message signature) ∧
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay) topWord
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) seed)
        (trace f pk message signature)) ∨
    (Landed (index f pk message signature) ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (chosenWord f pk.parameter seed (index f pk message signature) lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) seed)
        (trace f pk message signature)) ∨
    FreshCanonical f pk seed transcript message signature := by
  rcases h with ⟨j, -, htree⟩ | ⟨hland, lay, hw, halt⟩ | ⟨hland, hfors⟩ | hfresh
  · exact Or.inl (treeHit_hit f pk.parameter seed labels hcons hbound pk rfl message signature j htree)
  · have hactive : PrunedGraph.KeyActive lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay) := ⟨_, hland, rfl, rfl⟩
    rcases hw with henc | hleaf | ⟨chain, step, payload, -, hmem, hhit⟩ | ⟨chain, hcontact⟩
    · rcases halt with hleaf | hout | htop
      · exact Or.inl (leafOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hleaf)
      · exact Or.inl (chainOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hout)
      · exact Or.inr (Or.inl ⟨hland, lay, henc, htop⟩)
    · exact Or.inl (leafOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hleaf)
    · exact Or.inl (chainOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _
        ⟨chain, step, payload, hmem, hhit⟩)
    · rcases Wots.Contact.hidden_or_output hcontact with hhid | hout
      · exact Or.inr (Or.inr (Or.inl ⟨hland, lay, hhid⟩))
      · exact Or.inl (chainOutput_hit f pk.parameter seed labels hcons lay _ _ hactive _ hout)
  · obtain ⟨x, hx, hmem⟩ := forsException_hit f pk.parameter seed labels hcons _ _ _ hfors.1
    exact Or.inl ⟨x, verification_fors_run f pk message signature x hx, hmem⟩
  · exact Or.inr (Or.inr (Or.inr hfresh))

end classes

/-! ### The private game -/

/-- **The four classes of a win of the private QROM game**, the encoding match with a hidden chain
input below the top, at table values whose labels are consistent. -/
theorem win_classesR (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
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
        (trace f pk m σ) ∧
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) topWord
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk m σ) lay)
          (keyLeaf (index f pk m σ) lay) seed)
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
  rcases classesR f pk seed (labels sur v)
      (consistent_of_agree p H R pk.parameter seed (shakeFn p P T) sur v hagree)
      (boundaryCorrect_labels (P := pk.parameter) (seed := seed) (v := v)) _ m σ
      (eventR_of_wins_detached p H P T R o hlog hw) with ⟨x, hx, hmem⟩ | h | h | h
  · refine Or.inl ⟨x, hx, ?_⟩
    obtain ⟨hlen, h128⟩ := fit_of_mem_trace f pk m σ hx
    show truncateHash (out (H (address x))) ∈ targets pk.parameter
      (refTable pk.parameter ots fts sur v) (unaddr (address x))
    rw [unaddr_address hlen]
    have hf : out (H (address x)) = f x := (keccakFn_of_ne H R h128).symm
    rw [hf]
    exact hmem
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The four classes at runtime 1**, with no hypothesis on the table. -/
theorem win_classesR_wired (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (v : @Act p.params → DigestResponse) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH (wired p P T v H)) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH (wired p P T v H)) P T R) o) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let G := wired p P T v H
    let f := keccakFn G R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let ots := otsSecrets f pk.parameter seed
    let fts := ftsSecrets f pk.parameter seed
    let sur := surrogates pk.parameter seed
    (∃ x ∈ trace f pk m σ, G (address x) ∈ structTgt pk.parameter ots fts sur v (address x)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (canonicalMessage f pk.parameter seed (index f pk m σ) lay)
        (trace f pk m σ) ∧
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) topWord
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk m σ) lay)
          (keyLeaf (index f pk m σ) lay) seed)
        (trace f pk m σ)) ∨
    (Landed (index f pk m σ) ∧ ∃ lay : Layer,
      Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk m σ) lay)
        (keyLeaf (index f pk m σ) lay) (chosenWord f pk.parameter seed (index f pk m σ) lay)
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk m σ) lay)
          (keyLeaf (index f pk m σ) lay) seed)
        (trace f pk m σ)) ∨
    FreshCanonical f pk seed (typedLog p f (shakeFn p P T) Private.zeros o.2) m σ :=
  win_classesR p (wired p P T v H) P T R o hlog hw v (agree_wired p H P T R v)

end leanSphincs.QuantumGame.Qrom.Assembly
