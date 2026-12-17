module

public import Proof.Quantum.StaticWave.SuccessCapped
public import Proof.Quantum.StaticWave.Journal
public import Proof.Qrpm.Assembly.FixedTrialStatic
public import Proof.Qrpm.Assembly.SkeletonStart
public import Proof.Qrpm.Assembly.GraphLabels
public import Proof.Qrpm.Assembly.ShadowEvent
public import Proof.Qrom.Assembly.PageSound

@[expose] public section

/-!
# The QRPM journal: valid pages, replies, reports, and their private signatures

The QRPM analogue of `Qrom.Assembly.Staged.pageValid`/`pageReply`/`reports` and of `PageSound`,
at the graph data `data p P T y = publicData (lab (material p P T) y)` of the actual material.

* `valid π p P T y t r`: the page is a sound stopped scan of `limit p` bases, and its batch is the
  stopped counter searches at the static table `keccakAt π k k' h` (`t = (h, k, k')`).
* `reply`: the encoded assembled signature of the page's batch, or a failure.
* `reports π p P T y t0 r`: every scanned digest is the actual Keccak-256 of the total table `t0`.
* `visited j m ρ`: the typed pair `(m, ρ)` is scanned by some page (accepted or rejected).
* `agree_static`: with `t0 = overwrite (frozen …) D₀.fill`, `D₀` over the static rows and
  `StaticOK`, the actual table agrees with `keccakAt π k k' h` on the honest trials.
* `capped_sign_page`, `log_sign`: **a successful reply is the private signature** of `detached` at
  `publicH (toKeccak (spongePerm t0 π))` under the bases `R` extending the memo.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit
open OracleComp OracleSpec

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)

/-- The graph data of the actual material. -/
noncomputable abbrev data : @PublicData p.params :=
  letI := p.params
  GraphView.publicData (lab (material p P T) y)

/-- The hidden coordinates of the actual material. -/
noncomputable abbrev coords : @HiddenGraph.Table p.params :=
  letI := p.params
  HiddenGraph.coordinates (Qrom.Graph.otsT (Wots.shakeTable P T) Wots.privSeed)
    (Qrom.Graph.ftsT (Wots.shakeTable P T) Wots.privSeed) (lab (material p P T) y)

/-- **A valid page**: a sound stopped scan, whose batch is the stopped counter searches at the
static table `keccakAt π k k' h` of `t = (h, k, k')`. -/
def valid (t : SpongeKeys X Z) (r : @Page p.params) : Prop :=
  letI := p.params
  r.Sound (limit p) ∧ ∀ a f, r.batch = some (a, f) →
    encodingsWith selectionCutoff (FixedTrial.keccakAt π t.2.1 t.2.2 t.1) (material p P T).P
      (data p P T y) (ix a) = some f

/-- **The reply of a page**: the encoded assembled signature of its batch, or a failure. -/
noncomputable def reply (r : @Page p.params) : Resp :=
  letI := p.params
  r.batch.map fun (a, f) ↦ encSignature (assemble (data p P T y) (coords p P T y) a f)

/-- The actual Keccak-256 of a total table. -/
noncomputable abbrev keccakT (t0 : SpongeKeys X Z) : QueryImpl HashSpec Id :=
  letI := p.params
  Spec.keccakOf (toKeccak (spongePerm t0 π))

/-- **A reporting page**: every scanned digest is the actual Keccak-256 of the total table `t0`. -/
def reports (t0 : SpongeKeys X Z) (r : @Page p.params) : Prop :=
  letI := p.params
  ∀ c ∈ r.scan, keccakT π p t0 (digestAddr (material p P T).P (data p P T y).root
    (decMessage r.msg) c.1) = c.2

/-- **A visited pair**: some page (accepted or rejected) scans the typed pair `(m, ρ)`. -/
def visited (j : @Journal p.params) (m : Message) (ρ : @Randomness p.params) : Prop :=
  letI := p.params
  ∃ r ∈ j.pages, ∃ c ∈ r.scan, decMessage r.msg = m ∧ toRand c.1 = ρ

/-- The total table of the frozen rows over the live databases `D₀`. -/
noncomputable abbrev total (f : JointKey) (D₀ : DbReg X Z) : SpongeKeys X Z :=
  letI := p.params
  overwrite (frozen (material p P T) π y f) (DbReg.toDbs D₀).fill

/-- The private game's byte hash at a total table. -/
noncomputable abbrev hashAt (t0 : SpongeKeys X Z) : Hash := publicH (toKeccak (spongePerm t0 π))


/-! ## The static table on the trials -/

variable {π p P T y}

/-- **The actual table agrees with the static one on the trials**: the frozen rows are off the
trial registry (`StaticOK`), and the live databases hold the static rows there. -/
theorem agree_static {f : JointKey} {k k' : X → Z} {h : Z → X} {D₀ : DbReg X Z}
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) :
    letI := p.params
    AgreeTrials (material p P T).P (data p P T y) (keccakT π p (total π p P T y f D₀))
      (FixedTrial.keccakAt π k k' h) := by
  let _ := p.params
  obtain ⟨h1, h2, h3, -, -, -, -, -⟩ := hok
  have hk : ∀ q ∈ FixedTrial.trials, (DbReg.toDbs D₀).fill.2.1
      (FixedTrial.trialRate (material p P T).P (data p P T y) q.1 q.2) =
        k (FixedTrial.trialRate (material p P T).P (data p P T y) q.1 q.2) := fun q hq ↦ by
    have hm : FixedTrial.trialRate (material p P T).P (data p P T y) q.1 q.2 ∈
        SkeletonMixed.trialRates (material p P T) y := Finset.mem_image_of_mem _ hq
    have hs : (SkeletonMixed.static (material p P T) y π k k' h).2.1
        (FixedTrial.trialRate (material p P T).P (data p P T y) q.1 q.2) =
        some (k (FixedTrial.trialRate (material p P T).P (data p P T y) q.1 q.2)) := by
      simp only [SkeletonMixed.static, hm, ↓reduceIte]
    exact Dbs.fill_k (hD.2.1 _ _ hs)
  have hk' : ∀ q ∈ FixedTrial.trials, (DbReg.toDbs D₀).fill.2.2
      (FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2) =
        k' (FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2) := fun q hq ↦ by
    have hm : FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2 ∈
        SkeletonMixed.trialXis (material p P T) y π k := Finset.mem_image_of_mem _ hq
    have hs : (SkeletonMixed.static (material p P T) y π k k' h).2.2
        (FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2) =
        some (k' (FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2)) := by
      simp only [SkeletonMixed.static, hm, ↓reduceIte]
    exact Dbs.fill_k' (hD.2.2 _ _ hs)
  have hh : ∀ q ∈ FixedTrial.trials, (DbReg.toDbs D₀).fill.1
      (FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2) =
        h (FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2) := fun q hq ↦ by
    have hm : FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2 ∈
        SkeletonMixed.trialCaps (material p P T) y π k k' := Finset.mem_image_of_mem _ hq
    have hs : (SkeletonMixed.static (material p P T) y π k k' h).1
        (FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2) =
        some (h (FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2)) := by
      simp only [SkeletonMixed.static, hm, ↓reduceIte]
    exact Dbs.fill_h (hD.1 _ _ hs)
  have hxi : ∀ q ∈ FixedTrial.trials,
      FixedTrial.trialXi (material p P T).P (data p P T y) π (DbReg.toDbs D₀).fill.2.1 q.1 q.2 =
        FixedTrial.trialXi (material p P T).P (data p P T y) π k q.1 q.2 :=
    fun q hq ↦ FixedTrial.trialXi_congr π (hk q hq)
  have hcap : ∀ q ∈ FixedTrial.trials,
      FixedTrial.trialCap (material p P T).P (data p P T y) π (DbReg.toDbs D₀).fill.2.1
        (DbReg.toDbs D₀).fill.2.2 q.1 q.2 =
        FixedTrial.trialCap (material p P T).P (data p P T y) π k k' q.1 q.2 :=
    fun q hq ↦ FixedTrial.trialCap_congr π (hk q hq) (hk' q hq)
  have h2' : ¬FixedTrial.K'Hit (material p P T) π y f (material p P T).P (data p P T y)
      (DbReg.toDbs D₀).fill.2.1 := fun ⟨q, hq, r, e⟩ ↦ h2 ⟨q, hq, r, (hxi q hq).symm.trans e⟩
  have h3' : ¬FixedTrial.HHit (material p P T) π y f (material p P T).P (data p P T y)
      (DbReg.toDbs D₀).fill.2.1 (DbReg.toDbs D₀).fill.2.2 :=
    fun ⟨q, hq, r, e⟩ ↦ h3 ⟨q, hq, r, (hcap q hq).symm.trans e⟩
  intro i hi l c hc
  have hq : (keyAt i l, c) ∈ FixedTrial.trials :=
    FixedTrial.mem_trials.2 ⟨keyAt_mem_activeKeys hi l, hc⟩
  refine (FixedTrial.agreeTrials_frozen (material p P T) π y f (material p P T).P (data p P T y)
    (DbReg.toDbs D₀).fill h1 h2' h3' i hi l c hc).trans ?_
  show FixedTrial.keccakAt π _ _ _ (keyTrial _ _ (keyAt i l) c) =
    FixedTrial.keccakAt π k k' h (keyTrial _ _ (keyAt i l) c)
  rw [FixedTrial.keccakAt_keyTrial, FixedTrial.keccakAt_keyTrial, hxi _ hq, hcap _ hq, hh _ hq]

/-- The private game's Keccak-256 at bases agrees with the static table on the trials. -/
theorem agree_withBases {f : JointKey} {k k' : X → Z} {h : Z → X} {D₀ : DbReg X Z}
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) (R : Bases) :
    letI := p.params
    AgreeTrials (material p P T).P (data p P T y)
      (Wots.keccakTable (withBases (hashAt π (total π p P T y f D₀)) R))
      (FixedTrial.keccakAt π k k' h) := by
  let _ := p.params
  intro i hi l c hc
  refine (keccakTable_withBases_eq _ R _ ?_).trans (agree_static hD hok i hi l c hc)
  show (keyTrial _ _ (keyAt i l) c).length ≠ 112
  rw [FixedTrial.keyTrial_length66]
  norm_num

/-! ## Successful replies are private signatures -/

/-- The digest reads of a reporting page at the private game's Keccak-256. -/
theorem read_page {f : JointKey} {D₀ : DbReg X Z} (R : Bases) {r : @Page p.params}
    (hrep : reports π p P T y (total π p P T y f D₀) r) {c : Cell}
    (hc : letI := p.params; c ∈ r.scan) :
    letI := p.params
    hashRead (Wots.keccakTable (withBases (hashAt π (total π p P T y f D₀)) R))
      (digestAddr (material p P T).P (data p P T y).root (decMessage r.msg) c.1) = c.2 := by
  let _ := p.params
  refine (keccakTable_withBases_eq _ R _ ?_).trans (hrep c hc)
  rw [digestAddr, messageDigestInput_length', hashBytes_eq]
  norm_num

theorem digest_page {f : JointKey} {D₀ : DbReg X Z} (R : Bases) {r : @Page p.params}
    (hrep : reports π p P T y (total π p P T y f D₀) r) {c : Cell}
    (hc : letI := p.params; c ∈ r.scan) :
    letI := p.params
    evalWithAnswerFn (Wots.keccakTable (withBases (hashAt π (total π p P T y f D₀)) R))
      (messageDigest (material p P T).P (data p P T y).root (decMessage r.msg) (toRand c.1) :
        OracleComp HashSpec MessageDigest) = truncateMessageDigest (fun _ ↦ c.2) := by
  let _ := p.params
  rw [← read_page R hrep hc]
  simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind,
    Completeness.eval_sequenceFin, Completeness.eval_oracleHash, evalWithAnswerFn_pure,
    hashRead, digestAddr]

theorem landed_page {t : SpongeKeys X Z} {r : @Page p.params} (hv : valid π p P T y t r)
    {a : Cell} {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    Landed (ix a) := by
  let _ := p.params
  have hm := Page.hit_mem hv.1 hb
  change Landed (digestIndex (truncateMessageDigest fun _ ↦ a.2))
  rw [digestIndex_truncate]
  exact of_decide_eq_true hm.2

/-- **A successful page is the capped private signature** at the actual Keccak-256. -/
theorem capped_sign_page {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) {k k' : X → Z}
    {h : Z → X} {D₀ : DbReg X Z}
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) {R : Bases} {r : @Page p.params}
    (hv : valid π p P T y (h, k, k') r) (hrep : reports π p P T y (total π p P T y f D₀) r)
    (hR : letI := p.params; R r.msg = r.word) {a : Cell} {fnd : @Found p.params}
    (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params
    (capped p (hashAt π (total π p P T y f D₀)) P T R).sign r.msg = reply p P T y r := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P T⟩
  have hd := dataCorrect_material p P T π y hf (DbReg.toDbs D₀).fill R
  have hco := coordinatesCorrect_material p P T π y hf (DbReg.toDbs D₀).fill R
  rw [capped_sign_eq_graphSign p _ P T R (data p P T y) (coords p P T y) hd hco r.msg, hR]
  obtain ⟨⟨g, hg⟩, hacc⟩ := hv.1
  have hscan : scanTranscript (Wots.keccakTable (withBases (hashAt π (total π p P T y f D₀)) R))
      (material p P T).P (data p P T y).root (decMessage r.msg) (base r.word)
        (leanSphincs.Quantum.Truncation.scanCutoff p) = r.scan := by
    have hL : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by cases p <;> rfl
    rw [scanTranscript, hL, hg]
    exact Qrom.Assembly.Staged.grindR_congr _ _ fun c hc ↦ read_page R hrep (hg ▸ hc)
  have hm := Page.hit_mem hv.1 hb
  have hdig := digest_page R hrep hm.1
  have henc := encodingsWith_congr (material p P T).P (data p P T y)
    (agree_withBases hD hok R) (landed_page hv hb)
  rw [hv.2 a fnd hb] at henc
  unfold graphSign
  erw [hscan]
  rw [hacc, hb]
  change Option.map encSignature (assembledWith selectionCutoff _ (material p P T).P
    (data p P T y) (coords p P T y) (decMessage r.msg) (toRand a.1)) = _
  unfold assembledWith
  dsimp only
  erw [hdig]
  change Option.map encSignature (Option.map _ (encodingsWith selectionCutoff _
    (material p P T).P (data p P T y) (ix a))) = _
  erw [henc]
  unfold reply
  rw [hb]
  rfl

/-- **The successful replies of a journal are private signatures** of `detached` at the actual
Keccak-256, under bases extending the memo. -/
theorem log_sign {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) {k k' : X → Z}
    {h : Z → X} {D₀ : DbReg X Z}
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) {R : Bases} {j : @Journal p.params}
    {l : Log} {mo : Cut.Memo}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y (h, k, k')) (reply p P T y) j l mo)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports π p P T y (total π p P T y f D₀) r)
    (hR : ∀ m u, mo m = some u → R m = u) :
    ∀ e ∈ l, e.2 ≠ none →
      e.2 = (detached p (hashAt π (total π p P T y f D₀)) P T R).sign e.1 := by
  let _ := p.params
  intro e he hn
  obtain ⟨r, hr, rfl⟩ := hfit.log e he
  change reply p P T y r ≠ none at hn
  change reply p P T y r = _
  cases hb : r.batch with
  | none =>
    exfalso
    apply hn
    unfold reply
    rw [hb]
    rfl
  | some af =>
    obtain ⟨a, fnd⟩ := af
    have hc := capped_sign_page hf hD hok (hfit.pages r hr) (hrep r hr)
      (hR _ _ (hfit.word r hr)) hb
    cases hs : reply p P T y r with
    | none => exact absurd hs hn
    | some s =>
      rw [hs] at hc
      exact (capped_sign_detached p (G := hashAt π (total π p P T y f D₀)) (publicH_length _) P T
        R r.msg hc).symm

/-- The same as `LogFits` on the successful entries. -/
theorem logFits {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) {k k' : X → Z}
    {h : Z → X} {D₀ : DbReg X Z}
    (hD : letI := p.params; Shadow.Sub (SkeletonMixed.static (material p P T) y π k k' h) D₀)
    (hok : FixedTrial.StaticOK π p P T y f k k' h) {R : Bases} {j : @Journal p.params}
    {l : Log} {mo : Cut.Memo}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y (h, k, k')) (reply p P T y) j l mo)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports π p P T y (total π p P T y f D₀) r)
    (hR : ∀ m u, mo m = some u → R m = u) :
    LogFits (detached p (hashAt π (total π p P T y f D₀)) P T R).sign
      (l.filter fun e ↦ e.2.isSome) := fun e he ↦ by
  obtain ⟨he, hs⟩ := List.mem_filter.1 he
  exact (log_sign hf hD hok hfit hrep hR e he (Option.isSome_iff_ne_none.mp (by simpa using hs))).symm

end leanSphincs.QuantumGame.Qrpm.Book
