module

public import Proof.Classification.Accepted
public import Proof.Quantum.Classification.Chain

@[expose] public section

/-! # From acceptance to a strong-forgery event, deterministically

At fixed hash functions (Keccak-256 `f` and a SHAKE256 table), take an honestly generated key, a
signing transcript that the deterministic signer realizes, and a forgery that the verifier accepts and
that is not an exact replay of a transcript entry. Then `win_implies_event`: the verifier's own trace
of the forgery contains

* a tree hit (a distinct input reaching an honest tree node, or an outside-kept path reaching a
  surrogate at its boundary address),
* a WOTS+C event at a landed index: a qualifying encoding match (changed counter or message), a
  distinct endpoint vector reaching the honest leaf, a forward match, or a contact (which may use the
  true hidden predecessor),
* a FORS exception at a landed index (a distinct input reaching a FORS target), or
* the canonical opening of a message/randomizer pair that no signature of the transcript used, whose
  digest input the verifier queried, and whose digest's FORS leaves are all disclosed by the
  transcript's signatures or one of whose unrevealed honest FORS secrets the verifier queried.

No event refers to a log of adversary queries: they are predicates of the accepted forgery's
verifier trace, the honest structure and the classical transcript. A signed pair with the same
randomizer and a canonical opening forces the forgery to be that signature
(`eq_of_canonical_signed`), so freshness is exact replay of the pair `(message, signature)`, not of
the message. Failed signing requests (exhausted searches) are entries with no signature and disclose
nothing. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.QuantumClassification

variable [Params] [ShakeTable]

open Concrete Completeness SignatureWitness

set_option backward.isDefEq.respectTransparency false

/-- The classical signing transcript: requests with the signer's responses. -/
abbrev Transcript := List (Message × Option Signature)

/-- Every response of the transcript is what the deterministic signer returns under `sk`. -/
def Realizable (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (transcript : Transcript) : Prop :=
  ∀ entry ∈ transcript,
    entry.2 = evalWithAnswerFn f (Seeded.sign sk entry.1 : OracleComp HashSpec (Option Signature))

/-- The forgery is an exact replay: the same message with the same signature was returned. -/
def Replay (transcript : Transcript) (message : Message) (signature : Signature) : Prop :=
  ∃ entry ∈ transcript, entry.1 = message ∧ entry.2 = some signature

/-- Some signature of the transcript signed this message with this randomizer. -/
def PairSigned (transcript : Transcript) (message : Message) (randomness : Randomness) : Prop :=
  ∃ entry ∈ transcript, ∃ signature, entry.2 = some signature ∧ entry.1 = message ∧
    signature.randomness = randomness

open Classical in
/-- The FORS leaves disclosed by the transcript's signatures: the leaf of every tree that the digest
of a signed message/randomizer pair selects. -/
noncomputable def disclosed (f : QueryImpl HashSpec Id) (pk : PublicKey) (transcript : Transcript) :
    Disclosures := fun forsIndex κ =>
  Finset.univ.filter fun leaf => ∃ entry ∈ transcript, ∃ signature, entry.2 = some signature ∧
    index f pk entry.1 signature = forsIndex ∧
    digestLeaves (verificationDigest f pk entry.1 signature) κ = leaf

/-- The WOTS+C events at the key of layer `lay` of the forgery's path: a qualifying encoding match,
a distinct endpoint vector reaching the honest leaf, a forward match or a contact at some chain. -/
def WotsEvent (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer) : Prop :=
  let leaf := index f pk message signature
  let inputs := trace f pk message signature
  let secret := Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed
  let word := chosenWord f pk.parameter seed leaf lay
  ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f pk.parameter seed leaf lay) inputs ∨
  Wots.LeafOutputMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) secret inputs ∨
  (∃ chain, Chain.ForwardMatch f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) chain
    (secret chain) (word chain) inputs) ∨
  ∃ chain, Chain.Contact f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) chain (word chain)
    (Wots.frontier f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) word secret chain) inputs

/-- The canonical opening of a fresh message/randomizer pair: its digest input is queried, and its
FORS leaves are covered by the disclosed leaves, or an unrevealed honest FORS secret is queried. -/
def FreshCanonical (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (transcript : Transcript) (message : Message) (signature : Signature) : Prop :=
  (∃ counter : Layer → Counter,
    (∀ lay, chosenCounter f pk.parameter seed (index f pk message signature) lay = some (counter lay)) ∧
    CanonicalOpening f pk seed message signature counter
      (chosenWord f pk.parameter seed (index f pk message signature))) ∧
  ¬PairSigned transcript message signature.randomness ∧
  messageDigestInput pk.parameter pk.root message signature.randomness ∈ trace f pk message signature ∧
  (Covered (disclosed f pk transcript) (fullDigestView (verificationDigest f pk message signature)) ∨
    Fors.HiddenSecretQuery f pk.parameter seed (disclosed f pk transcript) (trace f pk message signature))

/-- The strong-forgery event of an accepted, non-replayed forgery. -/
def Event (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (transcript : Transcript) (message : Message) (signature : Signature) : Prop :=
  (∃ j, j < numLayers ∧ TreeHit f pk seed message signature j) ∨
  (Landed (index f pk message signature) ∧ ∃ lay, WotsEvent f pk seed message signature lay) ∨
  (Landed (index f pk message signature) ∧ ForsException f pk seed message signature) ∨
  FreshCanonical f pk seed transcript message signature

/-! ### The WOTS+C exceptions as events -/

theorem wotsEvent_of_exception (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (lay : Layer)
    (h : WotsException f pk seed message signature lay) :
    WotsEvent f pk seed message signature lay := by
  rcases h with hencoding | hleaf | hchain
  · exact Or.inl hencoding
  · exact Or.inr (Or.inl hleaf)
  · rcases Wots.ChainException.forward_or_contact hchain with hforward | hcontact
    · exact Or.inr (Or.inr (Or.inl hforward))
    · exact Or.inr (Or.inr (Or.inr hcontact))

/-! ### Honest signatures are canonical openings -/

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

theorem otsSignFrom_firstEncoding (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    ∀ (attempts start : Nat) {counter : Counter} {values : ChainIndex → Digest},
      evalWithAnswerFn f (Seeded.otsSignFrom parameter lay tree leaf seed message attempts start
          : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) = some (counter, values) →
      ∃ word, Prefix.firstEncoding f parameter lay tree leaf message attempts start =
        some (counter, word) := by
  intro attempts
  induction attempts with
  | zero => intro start counter values h; simp [Seeded.otsSignFrom] at h
  | succ attempts ih =>
      intro start counter values h
      rw [Seeded.otsSignFrom, evalWithAnswerFn_bind] at h
      cases hencode : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) with
      | none =>
          rw [hencode] at h
          obtain ⟨word, hword⟩ := ih (start + 1) h
          exact ⟨word, by simp only [Prefix.firstEncoding, hencode, hword]⟩
      | some encoding =>
          rw [hencode] at h
          simp only [eval_sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨encoding, by simp only [Prefix.firstEncoding, hencode]⟩

/-- The counter of an honest layer is the one the canonical encoding search chooses. -/
theorem honest_counter (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (signature : Signature)
    (hlayers : ∀ lay, evalWithAnswerFn f (Seeded.signLayer sk
      (digestIndex (Completeness.digestValue f sk message signature.randomness)) lay :
        OracleComp HashSpec (Option (LayerSignature lay))) = some (signature.layers lay))
    (lay : Layer) :
    chosenCounter f sk.parameter sk.seed (index f ⟨sk.root, sk.parameter⟩ message signature) lay =
      some (signature.layers lay).counter := by
  obtain ⟨hots, -⟩ := Completeness.signLayer_ots f sk _ lay (hlayers lay)
  obtain ⟨word, hword⟩ := otsSignFrom_firstEncoding f sk.parameter lay _ _ sk.seed _
    encodingAttemptLimit 0 hots
  have hindex : index f ⟨sk.root, sk.parameter⟩ message signature =
      digestIndex (Completeness.digestValue f sk message signature.randomness) := rfl
  rw [hindex]
  simp only [chosenCounter, ReferenceChoice.selection]
  rw [canonicalMessage_eq, hword]
  rfl

attribute [local irreducible] Seeded.signLayer Seeded.forsOpen sequenceFin

/-- A signature that the signer returns is a canonical opening with its own counters. -/
theorem canonical_of_sign (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (hkept : Completeness.KeptCorrect f sk) (message : Message) (signature : Signature)
    (hsign : evalWithAnswerFn f (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) =
      some signature) :
    ∃ word : Layer → Encoding,
      (∀ lay, ReferenceCertificate f sk.parameter sk.seed
        (index f ⟨sk.root, sk.parameter⟩ message signature) lay (signature.layers lay).counter (word lay)) ∧
      CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature
        (fun lay => (signature.layers lay).counter) word := by
  obtain ⟨hland, hfors, hlayers⟩ := Completeness.sign_spec f sk message hsign
  choose word href hvalues hpath using
    fun lay => reference_of_signLayer f sk hkept _ hland lay _ (hlayers lay)
  refine ⟨word, href, hland, fun lay => ⟨rfl, hvalues lay, hpath lay⟩, ?_⟩
  intro κ
  have hκ := congrFun hfors κ
  simp only [Seeded.forsOpen, Completeness.eval_sequenceFin, Completeness.eval_treeOpen] at hκ
  refine ⟨?_, ?_⟩
  · rw [hκ]; rfl
  · rw [hκ]; rfl

/-- A canonical opening at the chosen counters with the randomizer of a returned signature of the
same message is that signature. -/
theorem eq_of_canonical_signed (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (hkept : Completeness.KeptCorrect f sk) (message : Message) (signature honest : Signature)
    (hsign : evalWithAnswerFn f (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) =
      some honest)
    (hrandomness : honest.randomness = signature.randomness) (counter : Layer → Counter)
    (hchosen : ∀ lay, chosenCounter f sk.parameter sk.seed
      (index f ⟨sk.root, sk.parameter⟩ message signature) lay = some (counter lay))
    (hcanonical : CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature counter
      (chosenWord f sk.parameter sk.seed (index f ⟨sk.root, sk.parameter⟩ message signature))) :
    signature = honest := by
  have hindex : index f ⟨sk.root, sk.parameter⟩ message honest =
      index f ⟨sk.root, sk.parameter⟩ message signature := by
    simp only [index, verificationDigest, hrandomness]
  obtain ⟨-, -, hlayers⟩ := Completeness.sign_spec f sk message hsign
  have hcounter : ∀ lay, (honest.layers lay).counter = counter lay := by
    intro lay
    have h := honest_counter f sk message honest hlayers lay
    rw [hindex, hchosen lay, Option.some.injEq] at h
    exact h.symm
  obtain ⟨word, href, hhonest⟩ := canonical_of_sign f sk hkept message honest hsign
  rw [hindex] at href
  have hcounterFn : (fun lay => (honest.layers lay).counter) = counter := funext hcounter
  rw [hcounterFn] at hhonest
  have hword : word = chosenWord f sk.parameter sk.seed
      (index f ⟨sk.root, sk.parameter⟩ message signature) := by
    funext lay
    have hchosenLay := hchosen lay
    obtain ⟨pair, hpair⟩ : ∃ pair, ReferenceChoice.selection f sk.parameter lay
        (keyTree (index f ⟨sk.root, sk.parameter⟩ message signature) lay)
        (keyLeaf (index f ⟨sk.root, sk.parameter⟩ message signature) lay)
        (canonicalMessage f sk.parameter sk.seed
          (index f ⟨sk.root, sk.parameter⟩ message signature) lay) = some pair := by
      cases h : ReferenceChoice.selection f sk.parameter lay
          (keyTree (index f ⟨sk.root, sk.parameter⟩ message signature) lay)
          (keyLeaf (index f ⟨sk.root, sk.parameter⟩ message signature) lay)
          (canonicalMessage f sk.parameter sk.seed
            (index f ⟨sk.root, sk.parameter⟩ message signature) lay) with
      | none => simp [chosenCounter, h] at hchosenLay
      | some pair => exact ⟨pair, rfl⟩
    have hpairCounter : pair.1 = counter lay := by
      simpa [chosenCounter, hpair] using hchosenLay
    have hencode := ReferenceChoice.firstEncoding_sound f sk.parameter lay _ _ _
      encodingAttemptLimit 0 pair.1 pair.2 hpair
    have href' := href lay
    unfold ReferenceCertificate at href'
    rw [hcounter lay, ← hpairCounter] at href'
    have h := href'.symm.trans hencode
    rw [Option.some.injEq] at h
    rw [h]
    unfold chosenWord
    rw [ReferenceChoice.word_of_some _ _ _ _ _ _ pair.1 pair.2 hpair]
  rw [hword] at hhonest
  exact canonicalOpening_unique f _ sk.seed message signature honest counter _
    hcanonical hhonest hrandomness.symm

/-! ### The verifier queries the digest input -/

omit [ShakeTable] in
theorem digestInput_mem (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) :
    messageDigestInput pk.parameter pk.root message signature.randomness ∈
      trace f pk message signature := by
  unfold trace
  rw [Concrete.verify]
  apply queriedInputs_mono_bind_left
  unfold messageDigest
  apply queriedInputs_mono_bind_left
  apply queriedInputs_sequenceFin_component f _ firstCall
  unfold messageDigestCall
  simp only [oracleHash, HasQuery.query]
  rw [← bind_pure (liftM _), queriedInputs_query_bind]
  exact List.mem_cons_self

/-! ### Disclosed leaves are revealed by the transcript -/

/-- A disclosed leaf's honest secret is in a signature of the transcript. -/
theorem disclosed_secret (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (transcript : Transcript) (hreal : Realizable f sk transcript) {forsIndex : Index} {κ : FTree}
    {leaf : FLeaf} (h : leaf ∈ disclosed f ⟨sk.root, sk.parameter⟩ transcript forsIndex κ) :
    ∃ entry ∈ transcript, ∃ signature, entry.2 = some signature ∧
      (signature.fors κ).secret = Completeness.forsSecretValue f sk.parameter forsIndex κ sk.seed leaf := by
  obtain ⟨entry, hentry, signature, hsome, hindex, hleaf⟩ := (Finset.mem_filter.mp h).2
  refine ⟨entry, hentry, signature, hsome, ?_⟩
  have hsign := (hreal entry hentry).symm.trans hsome
  obtain ⟨-, hfors, -⟩ := Completeness.sign_spec f sk entry.1 hsign
  have hκ := congrFun hfors κ
  simp only [Seeded.forsOpen, Completeness.eval_sequenceFin, Completeness.eval_treeOpen] at hκ
  rw [hκ, ← hindex, ← hleaf]
  rfl

/-! ### The classification -/

/-- **Acceptance without replay gives the event, for a consistent honest structure.** Under a
secret key whose root is the honest root of its seed and whose stored kept nodes are correct, a
transcript that the signer realizes and an accepted forgery that replays no entry, the verifier's
trace of the forgery has a tree hit, a WOTS+C or FORS event, or the canonical opening of a fresh
message/randomizer pair whose digest is covered or which queries an unrevealed FORS secret. -/
theorem win_implies_event_of_key (f : QueryImpl HashSpec Id) (hb : 0 < keptHeight topLayer)
    (sk : Seeded.SecretKey)
    (hroot : sk.root = evalWithAnswerFn f
      (Seeded.treeRoot sk.parameter topLayer rootTree sk.seed : OracleComp HashSpec Digest))
    (hkept : Completeness.KeptCorrect f sk)
    (transcript : Transcript) (hreal : Realizable f sk transcript)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify ⟨sk.root, sk.parameter⟩ message signature :
      OracleComp HashSpec Bool) = true)
    (hfresh : ¬Replay transcript message signature) :
    Event f ⟨sk.root, sk.parameter⟩ sk.seed transcript message signature := by
  rcases accepted_full_classification f ⟨sk.root, sk.parameter⟩ sk.seed message signature hb hroot
    hverified with ⟨counter, hchosen, hcanonical⟩ | htree | ⟨hland, ⟨lay, hwots⟩ | hfors⟩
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
  · exact Or.inr (Or.inl ⟨hland, lay, wotsEvent_of_exception f _ sk.seed message signature lay hwots⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hland, hfors⟩))

/-- **Acceptance without replay gives the event.** The same under the key that key generation
returns from `seed`. -/
theorem win_implies_event (f : QueryImpl HashSpec Id) (hb : 0 < keptHeight topLayer)
    (seed : MasterSeed) (pk : PublicKey) (sk : Seeded.SecretKey)
    (hkey : evalWithAnswerFn f (Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × Seeded.SecretKey)) = (pk, sk))
    (transcript : Transcript) (hreal : Realizable f sk transcript)
    (message : Message) (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true)
    (hfresh : ¬Replay transcript message signature) :
    Event f pk seed transcript message signature := by
  generalize hkeys : evalWithAnswerFn f (deriveKeys seed : OracleComp HashSpec ShakeOutput) = keys
  generalize hrootval : evalWithAnswerFn f
    (Seeded.treeRoot (keyParameter keys) topLayer rootTree seed : OracleComp HashSpec Digest) = root
  rw [eval_keygenFromSeed_honestKey f seed keys hkeys root hrootval, Prod.mk.injEq] at hkey
  obtain ⟨rfl, rfl⟩ := hkey
  exact win_implies_event_of_key f hb _ hrootval.symm
    (keptCorrect_honestKey f seed (keyParameter keys) root (keyPrf keys)) transcript hreal message
    signature hverified hfresh

end leanSphincs.Security.QuantumClassification
