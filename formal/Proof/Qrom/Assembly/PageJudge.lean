module

public import Proof.Qrom.Assembly.PageSound
public import Proof.Qrom.Assembly.JudgeWin
public import Proof.Qrom.Assembly.WinHitWired
public import Proof.Qrom.Assembly.Deploy

@[expose] public section

/-!
# The judge's classical hypotheses from the journal

Under the hypotheses of `log_sign` (a journal fitting the log, `G` agreeing with `H` on the trial
addresses, reporting every scanned digest, the bases being the memo's words), a committed `H` and
the installed invariant `Deploy.Installed p P w j.batches`, the classical hypotheses of
`judge_mem_badH` hold at the registry's sets: the exempt cells are `visited p P w j`, the selection
memory is `selected p P w H`, the hard cells are `installed p P w j`, the static cells are
`staticAt p P w`, and the judge's event lies in `Staged.event p P w H j j.seen`.

* `hlog_page`: the successful log entries are the private signer's (`log_sign`);
* `fits_page`, `hard_page`: hardwired cells are honest cells with their table values, and the
  installed rows are hardwired (from `Deploy.Installed`);
* `chain_page`, `fleaf_page`: installed chain cells lie at or above the honest digit, installed
  FORS leaves are disclosed by the transcript;
* `sel_page`: the selection memory is the honest selection of every active key;
* `static_page`: no static trial cell read off the honest cells hits its encoding target;
* `exempt_page`: a visited digest cell of a landed pair is a signed pair (`Page.hit_of_mem`);
* `event_of_judge`: the judge's event at the transcript's kept disclosures lies in `Staged.event`
  at the journal's disclosed views `j.seen`;
* `judge_event`: **the judge's verdict lands in `Staged.event`**, from the register-level
  hypotheses of `judge_mem_badH` only (acceptance, held trace, reads off the honest cells).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Graph TargetAssignment
  leanSphincs.Quantum.Fibers leanSphincs.Quantum.Selection Security.PrunedGraph
  Security.GraphCorrectness Security.QuantumClassification SignatureWitness
  leanSphincs.Quantum.Codec
open OracleComp OracleSpec

/-! ## Generic facts -/

theorem truncate_eq_outputDigest [Params] (y : HashOutput) :
    truncateMessageDigest (fun _ ↦ y) = leanSphincs.Quantum.Fibers.outputDigest y := by
  unfold truncateMessageDigest leanSphincs.Quantum.Fibers.outputDigest
  congr 1
  have h1 := digestValue_mod (fun _ : DigestCall ↦ y)
  have h2 := digestValue_lt (fun _ : DigestCall ↦ y)
  rw [Security.digestCalls_eq_one, Nat.mul_one] at h2
  rw [Nat.mod_eq_of_lt h2] at h1
  exact h1

/-- The judge's event grows with its kept disclosures. -/
theorem badH_mono_kept [Params] {M : Type} {P : PublicParameter}
    {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest} {fts : ForsSecrets}
    {sur : Fin maxLayerHeight → Digest} {v : Qrom.Graph.Act → DigestResponse} {root : Digest}
    {ex : Address → Prop} {sel : SelMem} {hard static : Address → Prop} {S S' : KeptDisclosures}
    (h : ∀ i κ l, l ∈ S i κ → l ∈ S' i κ) :
    BadH (M := M) P ots fts sur v root S ex sel hard static ⊆
      BadH P ots fts sur v root S' ex sel hard static := by
  rintro x ⟨z, y, hr, hy⟩
  refine ⟨z, y, hr, ?_⟩
  rcases hy with (((hs | hc) | he) | hl)
  · exact .inl (.inl (.inl hs))
  · exact .inl (.inl (.inr ⟨hc.1, hc.2.1, hc.2.2.1, fun κ ↦ h _ _ _ (hc.2.2.2 κ)⟩))
  · exact .inl (.inr he)
  · exact .inr hl

/-! ## The wired oracle and its key -/

variable (p : Profile) (P : Word) (w : @World p.params) (H G : Digests) (R : Bases)

/-- Keccak-256 of the private game at the wired oracle. -/
noncomputable abbrev fW : QueryImpl HashSpec Id :=
  letI := p.params
  keccakFn (Qrom.Graph.wired p P (tab w) (rows w) G) R

/-- The public key of the private game at the wired oracle, under a SHAKE table. -/
noncomputable abbrev pkT (Tsh : HashInput → @ShakeOutput p.params) : @PublicKey p.params :=
  (keysOf p (fW p P w G R) Tsh Private.zeros).1

/-- The public key of the private game at the wired oracle. -/
noncomputable abbrev pkS : @PublicKey p.params :=
  letI := p.params
  pkT p P w G R (shakeFn p P (tab w))

/-- The typed transcript of a log at the wired oracle. -/
noncomputable abbrev trS (lg : Log) : @Transcript p.params :=
  letI := p.params
  typedLog p (fW p P w G R) (shakeFn p P (tab w)) Private.zeros (lg.filter fun e ↦ e.2.isSome)

theorem pkT_parameter (Tsh : HashInput → @ShakeOutput p.params)
    (hT : Tsh = @Qrom.Graph.shakeOf p.params P (@tab p.params w)) :
    letI := p.params
    (pkT p P w G R Tsh).parameter = parameter p P w := by
  let _ := p.params
  subst hT
  exact keyParameter_shakePrefix _

theorem labelsW :
    letI := p.params
    Qrom.Graph.labelsT (Wots.shakeTable P (tab w)) Wots.privSeed
      (Qrom.Graph.wired p P (tab w) (rows w) G) = Y p P (tab w) (rows w) := by
  let _ := p.params
  have htab : (Qrom.Graph.Tg p P (tab w)).tab (Qrom.Graph.wired p P (tab w) (rows w) G) =
      rows w := by
    rw [Qrom.Graph.wired, RankedTable.tab_fill]
  unfold Qrom.Graph.labelsT
  exact congrArg (Qrom.Graph.labels _) htab

/-- The graph data of the journal are correct at the wired oracle. -/
theorem dataW :
    letI := p.params
    letI : ShakeTable := ⟨Wots.shakeTable P (tab w)⟩
    DataCorrect (fW p P w G R) (parameter p P w) Wots.privSeed (trialData p P w) := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P (tab w)⟩
  have hfin := Qrom.Graph.keccakOf_input (Qrom.Graph.wired p P (tab w) (rows w) G) R
    (Qrom.Graph.parT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.otsT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.ftsT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.surT (Wots.shakeTable P (tab w)) Wots.privSeed)
  have hd := Qrom.Graph.dataCorrect_tab (Wots.shakeTable P (tab w)) Wots.privSeed _
    (Qrom.Graph.wired p P (tab w) (rows w) G) hfin
  rw [labelsW] at hd
  exact hd

theorem pkT_root (Tsh : HashInput → @ShakeOutput p.params)
    (hT : Tsh = @Qrom.Graph.shakeOf p.params P (@tab p.params w)) :
    letI := p.params
    (pkT p P w G R Tsh).root = rootHash p P w := by
  let _ := p.params
  have hp := pkT_parameter p P w G R Tsh hT
  subst hT
  let _ : ShakeTable := ⟨Qrom.Graph.shakeOf P (tab w)⟩
  have hk := keysOf_root p (fW p P w G R) (Qrom.Graph.shakeOf P (tab w)) Private.zeros
  change (pkT p P w G R _).root = _ at hk
  rw [hk]
  change evalWithAnswerFn (fW p P w G R) (Seeded.treeRoot (pkT p P w G R _).parameter topLayer
    rootTree (decSeed Private.zeros) : OracleComp HashSpec Digest) = _
  rw [hp]
  exact (dataW p P w G R).root.symm

section shake

variable (Tsh : HashInput → @ShakeOutput p.params)
  (hT : Tsh = @Qrom.Graph.shakeOf p.params P (@tab p.params w))
include hT

theorem otsT_eq :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    otsSecrets (fW p P w G R) (pkT p P w G R Tsh).parameter (decSeed Private.zeros) =
      chains p P w := by
  let _ := p.params
  rw [pkT_parameter p P w G R Tsh hT]
  subst hT
  exact Qrom.Graph.otsSecrets_eq (Qrom.Graph.shakeOf P (tab w)) (decSeed Private.zeros)
    (fW p P w G R)

theorem ftsT_eq :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    ftsSecrets (fW p P w G R) (pkT p P w G R Tsh).parameter (decSeed Private.zeros) =
      forest p P w := by
  let _ := p.params
  rw [pkT_parameter p P w G R Tsh hT]
  subst hT
  exact Qrom.Graph.ftsSecrets_eq (Qrom.Graph.shakeOf P (tab w)) (decSeed Private.zeros)
    (fW p P w G R)

theorem surT_eq :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    surrogates (pkT p P w G R Tsh).parameter (decSeed Private.zeros) = boundaryLabels p P w := by
  let _ := p.params
  rw [pkT_parameter p P w G R Tsh hT]
  subst hT
  rfl

/-- The message of an active key of the private key is the graph data's. -/
theorem keyT {lay : @Layer p.params} {tree : @TreeIndex p.params} {leaf : @LeafIndex p.params}
    (h : letI := p.params; KeyActive lay tree leaf) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    keyMessageValue (fW p P w G R) (pkT p P w G R Tsh).parameter (decSeed Private.zeros)
        (lay, tree, leaf) = (trialData p P w).keyMessage lay tree leaf := by
  let _ := p.params
  rw [pkT_parameter p P w G R Tsh hT]
  subst hT
  let _ : ShakeTable := ⟨Wots.shakeTable P (tab w)⟩
  exact ((dataW p P w G R).keyMessage lay tree leaf h).symm

/-- The digest of a pair at the private key. -/
theorem verifyT (m : Message) (σ : @Signature p.params) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    verificationDigest (fW p P w G R) (pkT p P w G R Tsh) m σ =
      evalWithAnswerFn (fW p P w G R) (messageDigest (parameter p P w) (trialData p P w).root m
        σ.randomness : OracleComp HashSpec MessageDigest) := by
  let _ := p.params
  unfold verificationDigest
  rw [pkT_parameter p P w G R Tsh hT, pkT_root p P w G R Tsh hT]

end shake

/-! ## Agreement on the trials -/

variable {H G R}

theorem agreeW (hG : ∀ z ∈ trialSet p P w, G z = H z) :
    letI := p.params
    Commit.AgreeTrials (parameter p P w) (trialData p P w) (xorTable H) (fW p P w G R) :=
  fun i hi l c hc ↦ (agreeTrials_wired p P w H G R hG i hi l c hc).symm

theorem committedW (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z) :
    letI := p.params
    Commit.Committed (parameter p P w) (trialData p P w) (fW p P w G R) :=
  by let _ := p.params; exact (Commit.committed_congr _ _ (agreeW p P w hG)).1 hc

/-- The honest selection of an active key of the private key is the journal's. -/
theorem selection_page (Tsh : HashInput → @ShakeOutput p.params)
    (hT : Tsh = @Qrom.Graph.shakeOf p.params P (@tab p.params w))
    (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z) {i : @Index p.params}
    (hi : letI := p.params; Landed i) (lay : @Layer p.params) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    ReferenceChoice.selection (fW p P w G R) (pkT p P w G R Tsh).parameter lay
        (treeIndexAt i lay) (leafIndexAt i lay)
        (keyMessageValue (fW p P w G R) (pkT p P w G R Tsh).parameter (decSeed Private.zeros)
          (lay, treeIndexAt i lay, leafIndexAt i lay)) =
      Commit.selection (parameter p P w) (trialData p P w) (xorTable H) i lay := by
  let _ := p.params
  rw [keyT p P w G R Tsh hT ⟨i, hi, rfl, rfl⟩, pkT_parameter p P w G R Tsh hT]
  unfold ReferenceChoice.selection
  rw [(committedW p P w hc hG).firstEncoding_limit hi lay]
  exact (Commit.selection_congr _ _ (agreeW p P w hG) hi lay).symm

/-- **The selection memory is the honest selection** of every active key. -/
theorem sel_page (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex), KeyActive lay tree leaf →
      selected p P w H (lay, tree, leaf) = honestSel (pkS p P w G R).parameter (fW p P w G R)
        (lay, tree, leaf) (keyMessageValue (fW p P w G R) (pkS p P w G R).parameter
          (decSeed Private.zeros) (lay, tree, leaf)) := by
  let _ := p.params
  intro lay tree leaf h
  rw [keyT p P w G R _ (shakeFn_eq_shakeOf p P (tab w)) h,
    pkT_parameter p P w G R _ (shakeFn_eq_shakeOf p P (tab w))]
  obtain ⟨i, hi, rfl, rfl⟩ := h
  exact (Commit.staticSel_congr hc (agreeW p P w hG) (keyAt_mem_activeKeys hi lay)).symm

/-- The cells of the private key are the cells of the journal's table. -/
theorem cellS (t : @Qrom.Graph.Act p.params) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    cell (pkS p P w G R).parameter
      (otsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (ftsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (surrogates (pkS p P w G R).parameter (decSeed Private.zeros)) t (rows w) = cellOf P w t := by
  let _ := p.params
  exact cell_keysOf p (fW p P w G R) P (tab w) t (rows w)

/-- **No static trial cell read off the honest cells hits its encoding target.** -/
theorem static_page (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z) (Gact : Digests) (xs : List HashInput)
    (hOff : letI := p.params; ∀ x ∈ xs, (∀ t : Qrom.Graph.Act, address x ≠ cellOf P w t) →
      Gact (address x) = Qrom.Graph.wired p P (tab w) (rows w) G (address x)) :
    letI := p.params
    ∀ x ∈ xs, staticAt p P w (address x) →
      Gact (address x) ∉ encTgt (pkS p P w G R).parameter (selected p P w H) (address x) := by
  let _ := p.params
  intro x hx hz
  have hpos := Commit.posOf_of_mem_trialAddrs (parameter p P w) (trialData p P w) hz
  have hne : ∀ t : Qrom.Graph.Act, address x ≠ cellOf P w t := fun t he ↦ by
    have h1 := posOf_cellOf P w t
    rw [← he, hpos] at h1
    cases h1
  rw [hOff x hx hne, pkT_parameter p P w G R _ (shakeFn_eq_shakeOf p P (tab w)),
    Commit.wired_trialAddrs p P (tab w) (rows w) G _ _ _ hz, hG _ hz]
  exact Commit.not_mem_encTgt hc (fun _ _ ↦ rfl) hz

/-! ## The pages in the transcript -/

/-- The digest call of a scanned cell of a reporting page. -/
theorem digest_page {r : @Page p.params} (hrep : reports p P w G r) {c : Cell}
    (hc : letI := p.params; c ∈ r.scan) :
    letI := p.params
    evalWithAnswerFn (fW p P w G R) (messageDigest (parameter p P w) (trialData p P w).root
      (decMessage r.msg) (toRand c.1) : OracleComp HashSpec MessageDigest) =
        truncateMessageDigest (fun _ ↦ c.2) := by
  let _ := p.params
  have hr : hashRead (Wots.keccakTable (withBases (publicH
      (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
        (digestAddr (parameter p P w) (trialData p P w).root (decMessage r.msg) c.1) = c.2 :=
    (keccak_wired_digest p P w G R r.msg c.1).trans (hrep c hc)
  change evalWithAnswerFn (Wots.keccakTable (withBases (publicH
      (Qrom.Graph.wired p P (tab w) (rows w) G)) R)) _ = _
  rw [← hr]
  simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind,
    Completeness.eval_sequenceFin, Completeness.eval_oracleHash, evalWithAnswerFn_pure,
    hashRead, digestAddr]

theorem landed_page {r : @Page p.params} (hv : pageValid p P w H r) {a : Cell}
    {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    Landed (ix a) := by
  let _ := p.params
  have hm := Page.hit_mem hv.1 hb
  change Landed (digestIndex (truncateMessageDigest fun _ ↦ a.2))
  rw [digestIndex_truncate]
  exact of_decide_eq_true hm.2

/-- The assembled signature of a page. -/
noncomputable abbrev sigOf (a : Cell) (fnd : @Found p.params) : @Signature p.params :=
  letI := p.params
  assemble (trialData p P w) (coords p P (tab w) (Y p P (tab w) (rows w))) a fnd

/-- The verification digest of a page's signature is its accepted cell's. -/
theorem verify_page {r : @Page p.params} (hv : pageValid p P w H r) (hrep : reports p P w G r)
    {a : Cell} {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    verificationDigest (fW p P w G R) (pkS p P w G R) (decMessage r.msg) (sigOf p P w a fnd) =
      truncateMessageDigest (fun _ ↦ a.2) := by
  let _ := p.params
  rw [verifyT p P w G R _ (shakeFn_eq_shakeOf p P (tab w))]
  exact digest_page p P w hrep (Page.hit_mem hv.1 hb).1

variable {j : @Journal p.params} {lg : Log} {t : Cut.Memo}

/-- The typed signer at the wired oracle answers a successful page with its signature. -/
theorem signOf_page
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) {r : @Page p.params} (hr : letI := p.params; r ∈ j.pages) {a : Cell}
    {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    signOf p (fW p P w G R) (shakeFn p P (tab w))
        (keysOf p (fW p P w G R) (shakeFn p P (tab w)) Private.zeros).2 (decMessage r.msg) =
      some (sigOf p P w a fnd) := by
  let _ := p.params
  have hpr : pageReply p P w r = some (encSignature (sigOf p P w a fnd)) := by
    unfold pageReply
    rw [hb]
    rfl
  have h1 := capped_sign_detached p (G := publicH (Qrom.Graph.wired p P (tab w) (rows w) G))
    (publicH_length _) P (tab w) R r.msg
    ((capped_sign_page p P w hG (hf.pages r hr) (hrep r hr) (hR _ _ (hf.word r hr)) hb).trans hpr)
  have h2 := honest_sign (hashesAgree_detached p (Qrom.Graph.wired p P (tab w) (rows w) G) P
    (tab w) R) Private.zeros r.msg
  change (detached p (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) P (tab w) R).sign r.msg =
    _ at h2
  rw [h2] at h1
  obtain ⟨σ, hσ, he⟩ := Option.map_eq_some_iff.mp h1
  rw [hσ, encSignature_injective p he]

theorem mem_trS
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) {r : @Page p.params} (hr : letI := p.params; r ∈ j.pages) {a : Cell}
    {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    (decMessage r.msg, some (sigOf p P w a fnd)) ∈ trS p P w G R lg := by
  let _ := p.params
  have hpr : pageReply p P w r = some (encSignature (sigOf p P w a fnd)) := by
    unfold pageReply
    rw [hb]
    rfl
  refine List.mem_map.2 ⟨(r.msg, pageReply p P w r),
    List.mem_filter.2 ⟨hf.listed r hr, by rw [hpr]; rfl⟩, ?_⟩
  change (decMessage r.msg, signOf p (fW p P w G R) (shakeFn p P (tab w))
    (keysOf p (fW p P w G R) (shakeFn p P (tab w)) Private.zeros).2 (decMessage r.msg)) = _
  rw [signOf_page p P w hf hG hrep hR hr hb]

theorem trS_inv
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) {e : Message × Option (@Signature p.params)}
    (he : e ∈ trS p P w G R lg) {σ : @Signature p.params} (hs : e.2 = some σ) :
    letI := p.params
    ∃ r ∈ j.pages, ∃ (a : Cell) (fnd : @Found p.params),
      (letI := p.params; r.batch = some (a, fnd)) ∧
      e.1 = decMessage r.msg ∧ σ = sigOf p P w a fnd := by
  let _ := p.params
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  obtain ⟨hl, hsome⟩ := List.mem_filter.1 he'
  obtain ⟨r, hr, rfl⟩ := hf.log e' hl
  cases hb : r.batch with
  | none =>
    exfalso
    change (pageReply p P w r).isSome = true at hsome
    unfold pageReply at hsome
    rw [hb] at hsome
    cases hsome
  | some af =>
    obtain ⟨a, fnd⟩ := af
    refine ⟨r, hr, a, fnd, hb, rfl, ?_⟩
    change signOf p (fW p P w G R) (shakeFn p P (tab w))
      (keysOf p (fW p P w G R) (shakeFn p P (tab w)) Private.zeros).2 (decMessage r.msg) =
        some σ at hs
    rw [signOf_page p P w hf hG hrep hR hr hb] at hs
    exact (Option.some.inj hs).symm

/-! ## The installed rows -/

/-- An installed honest cell is a row issued by a page's batch. -/
theorem installed_page (s : @Qrom.Graph.Act p.params)
    (hs : letI := p.params; ¬internal s.val)
    (h : letI := p.params; installed p P w j (cellOf P w s)) :
    letI := p.params
    ∃ r ∈ j.pages, ∃ (a : Cell) (fnd : @Found p.params),
      (letI := p.params; r.batch = some (a, fnd)) ∧
      (letI := p.params; issued (some (a, fnd)) s.val) := by
  let _ := p.params
  obtain ⟨g, hg, t', hiss, heq⟩ := h
  have ht : t' = s := by
    have h1 := posOf_cellOf P w t'
    rw [← heq, posOf_cellOf] at h1
    exact (Option.some.inj h1).symm
  subst ht
  rcases List.mem_append.1 hg with hg | hg
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    cases hb : r.batch with
    | none =>
      rw [hb] at hiss
      exact absurd hiss hs
    | some af =>
      obtain ⟨a, fnd⟩ := af
      rw [hb] at hiss
      exact ⟨r, hr, a, fnd, hb, hiss⟩
  · rw [List.mem_singleton] at hg
    subst hg
    exact absurd hiss hs

/-- **Installed chain cells lie at or above the honest digit.** -/
theorem chain_page
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hKA : KeyActive lay tree leaf)
      (i : ChainIndex) (jj : ChainStep),
      installed p P w j (cell (pkS p P w G R).parameter
        (otsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
        (ftsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
        (surrogates (pkS p P w G R).parameter (decSeed Private.zeros))
        ⟨.chain lay tree leaf i jj, hKA⟩ (rows w)) →
        ∃ pr, ReferenceChoice.selection (fW p P w G R) (pkS p P w G R).parameter lay tree leaf
          (keyMessageValue (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros)
            (lay, tree, leaf)) = some pr ∧ (pr.2 i).val ≤ jj.val := by
  let _ := p.params
  intro lay tree leaf hKA i jj hin
  rw [cellS] at hin
  obtain ⟨r, hr, a, fnd, hb, hiss⟩ := installed_page p P w _ (fun h ↦ by simp [internal] at h) hin
  obtain ⟨rfl, rfl, hle⟩ := hiss
  refine ⟨fnd lay, ?_, hle⟩
  rw [selection_page p P w _ (shakeFn_eq_shakeOf p P (tab w)) hc hG
    (landed_page p P w (hf.pages r hr) hb) lay]
  have he := (hf.pages r hr).2 a fnd hb
  unfold encodingsWith Completeness.allSome at he
  split at he
  · have he' := Option.some.inj he
    rw [← he']
    exact (Option.some_get _).symm
  · cases he

/-- **Installed FORS leaves are disclosed by the transcript.** -/
theorem fleaf_page
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ (idx : Index) (κ : FTree) (l : FLeaf),
      installed p P w j (cell (pkS p P w G R).parameter
        (otsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
        (ftsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
        (surrogates (pkS p P w G R).parameter (decSeed Private.zeros))
        ⟨.fleaf idx κ l, trivial⟩ (rows w)) →
        l ∈ disclosed (fW p P w G R) (pkS p P w G R) (trS p P w G R lg) idx κ := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  intro idx κ l hin
  rw [cellS] at hin
  obtain ⟨r, hr, a, fnd, hb, hiss⟩ := installed_page p P w _ (fun h ↦ by simp [internal] at h) hin
  obtain ⟨rfl, rfl⟩ := hiss
  have hd := verify_page p P w (R := R) (hf.pages r hr) (hrep r hr) hb
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, _, mem_trS p P w hf hG hrep hR hr hb,
    sigOf p P w a fnd, rfl, ?_, ?_⟩
  · change digestIndex (verificationDigest _ _ _ _) = _
    rw [hd]
    rfl
  · rw [hd]
    rfl

/-- The hardwired cells are honest cells holding their table values. -/
theorem fits_page {bs : List (@Batch p.params)} {s : @Store p.params}
    (hins : Deploy.Installed p P w bs s) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ z y, s.2.1.1 z = some y → ∃ t : Qrom.Graph.Act, z = cell (pkS p P w G R).parameter
      (otsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (ftsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (surrogates (pkS p P w G R).parameter (decSeed Private.zeros)) t (rows w) ∧ y = rows w t := by
  let _ := p.params
  intro z y hz
  have ht := hins.1 z y hz
  by_cases hex : ∃ t, cellOf P w t = z
  · obtain ⟨t, rfl⟩ := hex
    rw [Deploy.table_cell] at ht
    exact ⟨t, (cellS p P w (G := G) (R := R) t).symm, (Option.some.inj ht).symm⟩
  · have hn : Deploy.table p P w z = none :=
      (tableOf P w).toLazy.tableDb_of_forall_ne fun t h ↦ hex ⟨t, h⟩
    rw [hn] at ht
    cases ht

/-- **The installed rows are hardwired.** -/
theorem hard_page {s : @Store p.params} (hins : letI := p.params; Deploy.Installed p P w j.batches s) :
    ∀ z, installed p P w j z → s.2.1.1 z ≠ none := by
  let _ := p.params
  rintro z ⟨g, hg, t', hiss, rfl⟩
  rw [hins.2 g hg t' (mem_batchRows.2 hiss)]
  simp

/-- **A visited digest cell of a landed pair is a signed pair.** -/
theorem exempt_page
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ (m : Message) (σ : Signature),
      ¬PairSigned (trS p P w G R lg) m σ.randomness →
      Landed (SignatureWitness.index (fW p P w G R) (pkS p P w G R) m σ) →
      ¬visited p P w j (address (messageDigestInput (pkS p P w G R).parameter
        (pkS p P w G R).root m σ.randomness)) := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  intro m σ hns hl hv
  apply hns
  have hpar := pkT_parameter p P w G R _ (shakeFn_eq_shakeOf p P (tab w))
  have hroot := pkT_root p P w G R _ (shakeFn_eq_shakeOf p P (tab w))
  obtain ⟨r, hr, c, hc, hz⟩ := hv
  rw [hpar, hroot] at hz
  -- the two digest inputs coincide
  have hz' : messageDigestInput (parameter p P w) (trialData p P w).root m σ.randomness =
      digestAddr (parameter p P w) (trialData p P w).root (decMessage r.msg) c.1 := by
    have h1 := messageDigestInput_length' (parameter p P w) (trialData p P w).root m σ.randomness
    have h2 := messageDigestInput_length' (parameter p P w) (trialData p P w).root
      (decMessage r.msg) (toRand c.1)
    rw [hashBytes_eq] at h1 h2
    refine address_inj (by omega) (by rw [digestAddr]; omega) ?_
    refine hz.trans ?_
    show address (digestAddr (parameter p P w) (data p P w).root (decMessage r.msg) c.1) = _
    rw [root_trialData]
  have hz'' : digestAddr (parameter p P w) (trialData p P w).root m (ofRand σ.randomness) =
      digestAddr (parameter p P w) (trialData p P w).root (decMessage r.msg) c.1 := by
    rw [digestAddr, toRand_ofRand]
    exact hz'
  obtain ⟨-, -, hm, hb⟩ := digestAddr_injective hz''
  -- the scanned cell lands
  have hland : digestLands c.2 = true := by
    have hd := verificationDigest_eq (fW p P w G R) (pkS p P w G R) m σ
    change Landed (digestIndex (verificationDigest _ _ _ _)) at hl
    rw [hd, hpar, hroot, ← truncate_eq_outputDigest, digestIndex_truncate] at hl
    have hread := (keccak_wired_digest p P w G R r.msg c.1).trans (hrep r hr c hc)
    change fW p P w G R (digestAddr _ _ _ _) = c.2 at hread
    rw [hz', hread] at hl
    exact decide_eq_true hl
  obtain ⟨fnd, hbat⟩ := Page.hit_of_mem (hf.pages r hr).1 hc hland
  refine ⟨_, mem_trS p P w hf hG hrep hR hr hbat, sigOf p P w c fnd, rfl, hm.symm, ?_⟩
  show toRand c.1 = σ.randomness
  rw [← hb, toRand_ofRand]

/-- The kept disclosures of the transcript are disclosed views of the journal. -/
theorem kept_page
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    ∀ i κ l, l ∈ keptOf (disclosed (fW p P w G R) (pkS p P w G R) (trS p P w G R lg)) i κ →
      l ∈ keptLeaves j.seen i κ := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  classical
  intro jj κ l hl
  simp only [keptOf, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨i, -, hji, hld⟩ := hl
  obtain ⟨-, e, he, σ, hs, hidx, hleaf⟩ := Finset.mem_filter.1 hld
  obtain ⟨r, hr, a, fnd, hb, he1, rfl⟩ := trS_inv p P w hf hG hrep hR he hs
  have hd := verify_page p P w (R := R) (hf.pages r hr) (hrep r hr) hb
  rw [he1] at hidx hleaf
  change digestIndex (verificationDigest _ _ _ _) = i at hidx
  rw [hd] at hidx hleaf
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, outputKept a.2,
    Journal.mem_seen hr (Page.feed_mem (hf.pages r hr).1 hb), ?_, ?_⟩
  · rw [← hji, ← hidx, truncate_eq_outputDigest]
    rfl
  · rw [← hleaf, truncate_eq_outputDigest]
    rfl

/-- **The judge's event lies in the registry's event** at the journal's disclosed views. -/
theorem event_of_judge
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j lg t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) {s : @Store p.params} :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    s ∈ BadH (pkS p P w G R).parameter
      (otsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (ftsSecrets (fW p P w G R) (pkS p P w G R).parameter (decSeed Private.zeros))
      (surrogates (pkS p P w G R).parameter (decSeed Private.zeros)) (rows w)
      (pkS p P w G R).root
      (keptOf (disclosed (fW p P w G R) (pkS p P w G R) (trS p P w G R lg)))
      (visited p P w j) (selected p P w H) (installed p P w j) (staticAt p P w) →
    s ∈ event p P w H j j.seen := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  intro h
  have hT := shakeFn_eq_shakeOf p P (tab w)
  rw [otsT_eq p P w G R _ hT, ftsT_eq p P w G R _ hT, surT_eq p P w G R _ hT,
    pkT_root p P w G R _ hT, pkT_parameter p P w G R _ hT] at h
  exact badH_mono_kept (kept_page p P w hf hG hrep hR) h

/-- **The judge's verdict lands in the registry's event.** On a journal fitting the output's log,
under the hypotheses of `log_sign`, a committed `H` and the installed invariant, a register whose
values `Gact` on the verifier's trace are held, and which reads `wired` off the honest cells, is in
`Staged.event p P w H j j.seen` whenever the verifier accepts a fresh forgery at `Gact`. -/
theorem judge_event (o : Output)
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j o.2 t)
    (hc : letI := p.params;
      Commit.Committed (parameter p P w) (trialData p P w) (xorTable H))
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) {s : @Store p.params}
    (hins : letI := p.params; Deploy.Installed p P w j.batches s) (Gact : Digests) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P (tab w)⟩
    o.1.2.length = SIG → fresh o →
    evalWithAnswerFn (keccakFn Gact R) (Concrete.verify (pkS p P w G R) (decMessage o.1.1)
      (decSignature p o.1.2) : OracleComp HashSpec Bool) = true →
    (∀ x ∈ SignatureWitness.trace (keccakFn Gact R) (pkS p P w G R) (decMessage o.1.1)
      (decSignature p o.1.2), unionH s (address x) = some (Gact (address x))) →
    (∀ x ∈ SignatureWitness.trace (keccakFn Gact R) (pkS p P w G R) (decMessage o.1.1)
      (decSignature p o.1.2), (∀ t : Qrom.Graph.Act, address x ≠ cellOf P w t) →
        Gact (address x) = Qrom.Graph.wired p P (tab w) (rows w) G (address x)) →
    s ∈ event p P w H j j.seen := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P (tab w)⟩
  intro hlen hfresh hacc hheld hOff
  refine event_of_judge p P w hf hG hrep hR (judge_mem_badH p P (tab w) R (rows w) G Gact o s
    (visited p P w j) (selected p P w H) (installed p P w j) (staticAt p P w)
    ?_ hlen hfresh hacc hheld (fits_page p P w hins) (hard_page p P w hins) ?_
    (chain_page p P w hf hc hG) (fleaf_page p P w hf hG hrep hR) (sel_page p P w hc hG)
    (static_page p P w hc hG Gact _ fun x hx hne ↦ hOff x hx hne)
    (exempt_page p P w hf hG hrep hR _ _))
  · exact fun e he hs ↦ log_sign p P w hf hG hrep hR e he (Option.isSome_iff_ne_none.mp hs)
  · exact fun x hx hne ↦ hOff x hx fun t' h ↦ hne t' (h.trans (cellS p P w t').symm)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
