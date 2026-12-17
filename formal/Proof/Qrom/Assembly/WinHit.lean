module

public import Proof.Qrom.Assembly.WinHitWired
public import Proof.Qrom.Assembly.EventEnc
public import Proof.Scheme.Recovery
public import Proof.Quantum.Selection.Trials

@[expose] public section

/-! # A classified win, held in the register, is in `BadE` or hits a nondisclosure

The deterministic win-to-register step. Take a state `s` of runtime 2's register
(`RomReg Address DigestResponse (Finset Sr × (M × SelMem))`) whose union of hardwired and database
cells (`unionH`) holds the digest oracle's value at every input of the verifier's trace of the
forgery. Then each of the four classes of a win lands in the full QROM event `BadE` or is a precise
nondisclosure hit held in the register (`mem_badE_of_classes`):

* **struct**: the trace cell in its structural target is a cell of `s` in `structTgt`;
* **enc**: under a sound selection memory (`SelSound`: every recorded selection is the honest one at
  the key's canonical message) an encoding match is an `encTgt` hit, unless the key's honest
  selection exists but is not recorded (`UnrecordedMatch`, the remaining case);
* **covered fresh**: the verifier's digest cell `messageDigestInput P root m r` is a digest cell of
  the key, not exempt (the memory exempts only signed pairs), and its value is the verification
  digest (`verificationDigest_eq`), whose covered full view lands and is kept-covered by any kept
  disclosure set dominating the transcript's disclosures (`KeptDominates`,
  `covered_kept_of_dominates`), so it is in `covTgt`;
* **hidden predecessor / hidden FORS secret**: the register holds the chain input of a true hidden
  predecessor at a landed key (`HiddenPredHeld`), or the leaf input of an unrevealed honest FORS
  secret (`HiddenForsHeld`).

The kept disclosures of the transcript (`keptOf`) dominate its disclosures when every disclosed leaf
lands (`keptDominates_keptOf`), which holds for any realizable transcript
(`landed_of_mem_disclosed`). The exemption memory `Finset Address` with `ExemptSigned` (only digest
cells of signed pairs) never exempts a fresh pair (`not_mem_of_exemptSigned`).

At runtime 1 of the private game (`win_mem_badE_wired`): a win of `Private.detached` at the digest
oracle `wired p P T v H` whose verifier trace is held in `s` is in `BadE` at the canonical kept
disclosures of the log, or an unrecorded selection match, or a held hidden predecessor or FORS
secret. No hypothesis on the table, the forgery or the adversary; the hypotheses are on `s` only.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec leanSphincs.Quantum.Fibers
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

section generic

variable [Params]

/-! ### The verification digest is the digest cell's output -/

/-- **The verifier's digest is the cut of its one call.** -/
theorem verificationDigest_eq [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verificationDigest f pk message signature =
      outputDigest (f (messageDigestInput pk.parameter pk.root message signature.randomness)) := by
  unfold verificationDigest messageDigest messageDigestCall
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Completeness.eval_sequenceFin,
    Completeness.eval_oracleHash]
  unfold truncateMessageDigest outputDigest
  congr 1
  have h1 := digestValue_mod
    (fun _ : DigestCall ↦ f (messageDigestInput pk.parameter pk.root message signature.randomness))
  have h2 := digestValue_lt
    (fun _ : DigestCall ↦ f (messageDigestInput pk.parameter pk.root message signature.randomness))
  rw [Security.digestCalls_eq_one, Nat.mul_one] at h2
  rw [Nat.mod_eq_of_lt h2] at h1
  exact h1

/-! ### Kept coverage -/

/-- The kept index of an index: its position in the kept subtree. -/
def keptIndex (i : Index) : Fin (2 ^ subtreeHeight) :=
  ⟨i.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem Lifetime.localFullView_fst (view : FullDigestView) : (Lifetime.localFullView view).1 = keptIndex view.1 :=
  rfl

/-- Every disclosed leaf sits at a landed index and is a leaf of `S` at its kept index. -/
def KeptDominates (S : KeptDisclosures) (D : Disclosures) : Prop :=
  ∀ i κ l, l ∈ D i κ → Landed i ∧ l ∈ S (keptIndex i) κ

/-- **A covered full view lands and its kept view is covered** by a dominating kept set. -/
theorem covered_kept_of_dominates {S : KeptDisclosures} {D : Disclosures} (hS : KeptDominates S D)
    {view : FullDigestView} (h : Covered D view) :
    Landed view.1 ∧ KeptCovered S (Lifetime.localFullView view) :=
  ⟨(hS view.1 ⟨0, Params.forsTrees_pos⟩ _ (h ⟨0, Params.forsTrees_pos⟩)).1,
    fun κ ↦ (hS view.1 κ _ (h κ)).2⟩

open Classical in
/-- The kept disclosures of `D`: per kept index, the leaves disclosed at a landed index there. -/
noncomputable def keptOf (D : Disclosures) : KeptDisclosures := fun j κ ↦
  Finset.univ.filter fun l ↦ ∃ i, Landed i ∧ keptIndex i = j ∧ l ∈ D i κ

/-- **The kept disclosures dominate** when every disclosed leaf lands. -/
theorem keptDominates_keptOf {D : Disclosures} (hD : ∀ i κ l, l ∈ D i κ → Landed i) :
    KeptDominates (keptOf D) D := fun i κ l hl ↦
  ⟨hD i κ l hl, by
    classical
    simp only [keptOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hD i κ l hl, rfl, hl⟩⟩

/-- **The disclosures of a realizable transcript land**: the signer only returns landed
signatures. -/
theorem landed_of_mem_disclosed [ShakeTable] (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (transcript : Transcript) (hreal : Realizable f sk transcript) {i : Index} {κ : FTree}
    {l : FLeaf} (h : l ∈ disclosed f ⟨sk.root, sk.parameter⟩ transcript i κ) : Landed i := by
  classical
  obtain ⟨entry, hentry, signature, hsome, hindex, -⟩ := (Finset.mem_filter.mp h).2
  have hsign := (hreal entry hentry).symm.trans hsome
  have hl := (Completeness.sign_spec f sk entry.1 hsign).1
  rw [← hindex]
  exact hl

/-! ### The exemption memory -/

/-- The exemption memory holds only digest cells of pairs signed by the transcript. -/
def ExemptSigned (P : PublicParameter) (root : Digest) (transcript : Transcript)
    (ex : Finset Address) : Prop :=
  ∀ z ∈ ex, ∃ message randomness, PairSigned transcript message randomness ∧
    z = address (messageDigestInput P root message randomness)

/-- **A fresh pair is not exempt.** -/
theorem not_mem_of_exemptSigned {P : PublicParameter} {root : Digest} {transcript : Transcript}
    {ex : Finset Address} (hex : ExemptSigned P root transcript ex) {message : Message}
    {randomness : Randomness} (hfresh : ¬PairSigned transcript message randomness) :
    address (messageDigestInput P root message randomness) ∉ ex := fun hz ↦ by
  obtain ⟨message', randomness', hs, he⟩ := hex _ hz
  have hl := Security.messageDigestInput_length' P root message randomness
  have hl' := Security.messageDigestInput_length' P root message' randomness'
  have h18 := hashBytes_eq
  obtain ⟨-, -, rfl, rfl⟩ :=
    Security.messageDigestInput_injective (address_inj (by omega) (by omega) he)
  exact hfresh hs

/-! ### The selection memory and the nondisclosure hits -/

/-- **A sound selection memory**: every recorded selection is the honest selection of the key at
its canonical message. -/
def SelSound [ShakeTable] (f : QueryImpl HashSpec Id) (P : PublicParameter) (seed : MasterSeed)
    (sel : SelMem) : Prop :=
  ∀ K, sel K = none ∨ sel K = honestSel P f K (keyMessageValue f P seed K)

/-- The register holds the cell of the input `x`. -/
def HeldIn {M : Type} (s : RomReg Address DigestResponse M) (x : HashInput) : Prop :=
  (unionH s (address x)).isSome

variable [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
  (message : Message) (signature : Signature)

/-- **The remaining selection case**: an encoding match at a landed key of the forgery whose honest
selection exists but is not recorded in the memory. -/
def UnrecordedMatch (sel : SelMem) : Prop :=
  Landed (index f pk message signature) ∧ ∃ lay : Layer,
    sel (keyAt (index f pk message signature) lay) = none ∧
    (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay)
      (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome ∧
    ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay)
      (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
      (trace f pk message signature)

/-- **A held hidden predecessor**: at a landed key of the forgery the register holds the chain input
of an honest chain value strictly below the canonical word (never disclosed by the key's
signatures). -/
def HiddenPredHeld {M : Type} (s : RomReg Address DigestResponse M) : Prop :=
  Landed (index f pk message signature) ∧ ∃ (lay : Layer) (i : ChainIndex) (step : ChainStep),
    step.val < (chosenWord f pk.parameter seed (index f pk message signature) lay i).val ∧
    HeldIn s (tweakableHashInput pk.parameter
      (.chain lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay) i step)
      (bytesLE hashBytes (Chain.honestChain f pk.parameter lay
        (keyTree (index f pk message signature) lay) (keyLeaf (index f pk message signature) lay) i
        (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) seed i) step.val)))

/-- **A held hidden FORS secret**: the register holds the leaf input of an honest FORS secret that
the disclosures `D` do not reveal. -/
def HiddenForsHeld {M : Type} (D : Disclosures) (s : RomReg Address DigestResponse M) : Prop :=
  ∃ (i : Index) (κ : FTree) (l : FLeaf), l ∉ D i κ ∧
    HeldIn s (tweakableHashInput pk.parameter (.forsLeaf i κ l)
      (bytesLE hashBytes (Completeness.forsSecretValue f pk.parameter i κ seed l)))

/-- The selection memory of the signed keys: the honest selection of every key on the path of a
signature of the transcript, nothing elsewhere. -/
noncomputable def signedSel (transcript : Transcript) : SelMem := fun K ↦
  open Classical in
  if ∃ entry ∈ transcript, ∃ sig, entry.2 = some sig ∧ ∃ lay, keyAt (index f pk entry.1 sig) lay = K
  then honestSel pk.parameter f K (keyMessageValue f pk.parameter seed K) else none

theorem selSound_signedSel (transcript : Transcript) :
    SelSound f pk.parameter seed (signedSel f pk seed transcript) := fun K ↦ by
  unfold signedSel
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **Under the memory of the signed keys, the remaining selection case is at an unsigned key**: an
encoding match at a landed key of the forgery on the path of no signature of the transcript, whose
honest selection exists. -/
theorem unsigned_of_unrecorded (transcript : Transcript)
    (h : UnrecordedMatch f pk seed message signature (signedSel f pk seed transcript)) :
    Landed (index f pk message signature) ∧ ∃ lay : Layer,
      (¬∃ entry ∈ transcript, ∃ sig, entry.2 = some sig ∧
        ∃ lay', keyAt (index f pk entry.1 sig) lay' = keyAt (index f pk message signature) lay) ∧
      (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome ∧
      ReferenceChoice.EncodingMatch f pk.parameter lay (keyTree (index f pk message signature) lay)
        (keyLeaf (index f pk message signature) lay)
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay)
        (trace f pk message signature) := by
  obtain ⟨hland, lay, hnone, hsome, hmatch⟩ := h
  refine ⟨hland, lay, fun hs ↦ ?_, hsome, hmatch⟩
  unfold signedSel at hnone
  simp only [hs, ↓reduceIte, honestSel, Option.map_eq_none_iff] at hnone
  change (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
    (keyLeaf (index f pk message signature) lay)
    (canonicalMessage f pk.parameter seed (index f pk message signature) lay)) = none at hnone
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

/-! ### The register step -/

variable (transcript : Transcript) (H : Address → DigestResponse)
  (v : Act → DigestResponse) (S : KeptDisclosures) {M : Type} (ex : M → Address → Prop)
  (Sr : Type)

/-- **The win-to-register step.** The four classes of a win, with the verifier's trace held in the
register at the digest oracle `H` (which answers `f` on short inputs other than `112` bytes), give
`BadE` or a precise remaining case: an unrecorded selection match, a held hidden predecessor or a
held unrevealed FORS secret. -/
theorem mem_badE_of_classes
    (hf : ∀ x : HashInput, x.length ≤ 842 → x.length ≠ 112 → f x = out (H (address x)))
    (s : RomReg Address DigestResponse (Finset Sr × (M × SelMem)))
    (hheld : ∀ x ∈ trace f pk message signature, unionH s (address x) = some (H (address x)))
    (hsel : SelSound f pk.parameter seed s.2.2.2.2)
    (hex : ∀ m r, ¬PairSigned transcript m r →
      ¬ex s.2.2.2.1 (address (messageDigestInput pk.parameter pk.root m r)))
    (hdom : KeptDominates S (disclosed f pk transcript))
    (hcls :
      (∃ x ∈ trace f pk message signature, H (address x) ∈
        structTgt pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
          (surrogates pk.parameter seed) v (address x)) ∨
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
      FreshCanonical f pk seed transcript message signature) :
    s ∈ BadE pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) v pk.root S ex Sr ∨
      UnrecordedMatch f pk seed message signature s.2.2.2.2 ∨
      HiddenPredHeld f pk seed message signature s ∨
      HiddenForsHeld f pk seed (disclosed f pk transcript) s := by
  have held : ∀ x ∈ trace f pk message signature, HeldIn s x := fun x hx ↦ by
    rw [HeldIn, hheld x hx]
    rfl
  rcases hcls with ⟨x, hx, hmem⟩ | ⟨hland, lay, hmatch⟩ | ⟨hland, lay, i, step, hstep, hx⟩ | hfresh
  · exact Or.inl ⟨address x, H (address x), hheld x hx, Or.inl (Or.inl hmem)⟩
  · let K := keyAt (index f pk message signature) lay
    have hK : s.2.2.2.2 K = honestSel pk.parameter f K
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay) ∨
        UnrecordedMatch f pk seed message signature s.2.2.2.2 := by
      rcases hsel K with hn | hs
      · cases hsel' : ReferenceChoice.selection f pk.parameter lay
            (keyTree (index f pk message signature) lay) (keyLeaf (index f pk message signature) lay)
            (canonicalMessage f pk.parameter seed (index f pk message signature) lay) with
        | none =>
          refine Or.inl ?_
          rw [hn, honestSel]
          exact (congrArg (Option.map _) hsel').symm
        | some pair =>
          exact Or.inr ⟨hland, lay, hn, by rw [hsel']; rfl, hmatch⟩
      · exact Or.inl hs
    rcases hK with hK | hK
    · obtain ⟨x, hx, hmem⟩ := encTgt_of_match pk.parameter f H hf s.2.2.2.2 K _
        (Quantum.Selection.keyMessageValue_length f pk.parameter seed K) hK _ hmatch
      exact Or.inl ⟨address x, H (address x), hheld x hx, Or.inl (Or.inr hmem)⟩
    · exact Or.inr (Or.inl hK)
  · exact Or.inr (Or.inr (Or.inl ⟨hland, lay, i, step, hstep, held _ hx⟩))
  · obtain ⟨-, hsigned, hdig, hcov | ⟨i, κ, l, hl, hx⟩⟩ := hfresh
    · left
      let x := messageDigestInput pk.parameter pk.root message signature.randomness
      have hlen : x.length = 3 * hashBytes + 60 :=
        Security.messageDigestInput_length' pk.parameter pk.root message signature.randomness
      have h18 := hashBytes_eq
      have hout : out (H (address x)) = f x := (hf x (by omega) (by omega)).symm
      have hview : outputView (out (H (address x))) =
          fullDigestView (verificationDigest f pk message signature) := by
        rw [hout, verificationDigest_eq]
        rfl
      obtain ⟨hland, hkept⟩ := covered_kept_of_dominates hdom hcov
      refine ⟨address x, H (address x), hheld x hdig, Or.inr ⟨⟨message, signature.randomness, rfl⟩,
        hex _ _ hsigned, ?_, ?_⟩⟩
      · rw [hview]
        exact hland
      · rw [outputKept, hview]
        exact hkept
    · exact Or.inr (Or.inr (Or.inr ⟨i, κ, l, hl, held _ hx⟩))

end generic

/-! ### The private game at runtime 1 -/

section wired

variable (p : Profile)

/-- The typed log of the private game is realized by its signer. -/
theorem realizable_typedLog (f : QueryImpl HashSpec Id) (P : Private.Word) (T : Private.Table)
    (log : Log) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    Realizable f (keysOf p f (shakeFn p P T) Private.zeros).2
      (typedLog p f (shakeFn p P T) Private.zeros log) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨shakeFn p P T⟩
  intro entry hentry
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hentry
  exact (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨shakeFn p P T⟩)
    (Rpm.idHash f) (Rpm.idShake (shakeFn p P T)) (Rpm.tableEvalHom f (shakeFn p P T))
    (keysOf p f (shakeFn p P T) Private.zeros).2 (decMessage e.1)).symm

/-- **The digest cells are free at runtime 1**: `wired` is the digest oracle there. -/
theorem wired_digestCell (P : Private.Word) (T : Private.Table) (v : @Act p.params → DigestResponse)
    (H : Digests) (P' : @PublicParameter p.params) (root : @Digest p.params) (m : Message)
    (r : @Randomness p.params) :
    wired p P T v H (address (@messageDigestInput p.params P' root m r)) =
      H (address (@messageDigestInput p.params P' root m r)) :=
  free_wired p P T v H _ (by
    let _ : Params := p.params
    have hl := Security.messageDigestInput_length' P' root m r
    have h18 := hashBytes_eq
    exact posOf_address_eq_none (by omega) fun k ↦ by omega)

/-- **The win-to-register step of the private game at runtime 1.** A win of `Private.detached` at
the digest oracle `wired p P T v H`, with the verifier's trace held in the state `s`, a sound
selection memory and an exemption memory holding only signed pairs' digest cells, is in `BadE` at the
kept disclosures of the log, or an unrecorded selection match, a held hidden predecessor or a held
unrevealed FORS secret. -/
theorem win_mem_badE_wired (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (v : @Act p.params → DigestResponse) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH (wired p P T v H)) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH (wired p P T v H)) P T R) o) (Sr : Type) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let G := wired p P T v H
    let f := keccakFn G R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let tr := typedLog p f (shakeFn p P T) Private.zeros o.2
    ∀ s : RomReg Address DigestResponse (Finset Sr × (Finset Address × SelMem)),
    (∀ x ∈ trace f pk m σ, unionH s (address x) = some (G (address x))) →
    SelSound f pk.parameter seed s.2.2.2.2 →
    ExemptSigned pk.parameter pk.root tr s.2.2.2.1 →
    s ∈ BadE pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) v pk.root (keptOf (disclosed f pk tr))
        (fun ex z ↦ z ∈ ex) Sr ∨
      UnrecordedMatch f pk seed m σ s.2.2.2.2 ∨
      HiddenPredHeld f pk seed m σ s ∨
      HiddenForsHeld f pk seed (disclosed f pk tr) s := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨shakeFn p P T⟩
  intro G f pk seed m σ tr s hheld hsel hex
  have hdom : KeptDominates (keptOf (disclosed f pk tr)) (disclosed f pk tr) :=
    keptDominates_keptOf fun i κ l hl ↦
      landed_of_mem_disclosed f _ tr (realizable_typedLog p f P T o.2) hl
  exact mem_badE_of_classes f pk seed m σ tr G v _ (fun ex z ↦ z ∈ ex) Sr
    (fun x _ hx ↦ keccakFn_of_ne G R hx) s hheld hsel
    (fun _ _ hfresh ↦ not_mem_of_exemptSigned hex hfresh) hdom
    (win_classes_wired p H P T R v o hlog hw)

end wired

end leanSphincs.QuantumGame.Qrom.Assembly
