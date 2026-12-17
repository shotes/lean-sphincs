module

public import Proof.Qrom.Assembly.PageData
public import Proof.Quantum.StaticWave.SuccessCapped

@[expose] public section

/-!
# The successful replies of a journal are private signatures

A journal fitting a log (`Journal.Fits (pageValid p P w H) (pageReply p P w) j l t`) replies to
every request with its page: the assembled signature at the page's accepted cell, or a failure.
When the digest oracle `G` agrees with `H` on the trial addresses, reports every scanned digest
of every page, and the private bases `R` are the words of the memo, every successful reply of the
log is the reply of the private signer at the wired oracle (`log_sign`):

* the capped private signer at the wired oracle is the graph signer on the trial data
  (`GraphSigner.capped_sign_eq_graphSign`, the graph invariants from `Graph.dataCorrect_tab`);
* its scan is the page's scan (`grindR_congr`, `reports`), and its counters are the page's
  (`Commit.encodingsWith_congr`), so it returns the page's reply (`capped_sign_page`);
* a capped signature is the private signature (`GraphSigner.capped_sign_detached`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum.Qrom leanSphincs.Quantum.Selection
open OracleComp OracleSpec

/-- A stopped scan reads only its transcript: a read agreeing with the transcript's values on its
cells gives the same transcript. -/
theorem grindR_congr {D Y : Type} (hit : Y → Bool) {read g : D → Y} :
    ∀ ds : List D, (∀ c ∈ grindR hit g ds, read c.1 = c.2) →
      grindR hit read ds = grindR hit g ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : read d = g d := h (d, g d) (by simp [grindR])
    by_cases hh : hit (g d) = true
    · simp [grindR, hd, hh]
    · have ih := grindR_congr hit (read := read) (g := g) ds fun c hc ↦
        h c (by simp only [grindR, hh, List.mem_cons]; exact Or.inr hc)
      simp [grindR, hd, hh, ih]

variable (p : Profile) (P : Word) (w : @World p.params) (H G : Digests) (R : Bases)

/-- Keccak at the wired oracle reads `G` at an unaddressed input other than the randomizer's. -/
theorem keccak_wired {x : HashInput} (hx : x.length ≠ 112)
    (hz : @Qrom.Graph.posOf p.params (address x) = none) :
    letI := p.params
    Wots.keccakTable (withBases (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) R) x =
      Qrom.Graph.out (G (address x)) := by
  let _ := p.params
  exact (Qrom.Graph.keccakOf_publicH _ R hx).trans
    (congrArg Qrom.Graph.out (Qrom.Graph.free_wired p P (tab w) (rows w) G _ hz))

/-- A digest call at the wired oracle reads `G` at its location. -/
theorem keccak_wired_digest (m : Req) (b : Base) :
    letI := p.params
    hashRead (Wots.keccakTable (withBases (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
        (digestAddr (parameter p P w) (trialData p P w).root (decMessage m) b) =
      Qrom.Graph.out (G (location (parameter p P w) (data p P w) m b)) := by
  let _ := p.params
  have hl := messageDigestInput_length' (parameter p P w) (trialData p P w).root (decMessage m)
    (toRand b)
  rw [hashBytes_eq] at hl
  have hloc : location (parameter p P w) (data p P w) m b =
      address (digestAddr (parameter p P w) (trialData p P w).root (decMessage m) b) := by
    show address (digestAddr (parameter p P w) (data p P w).root (decMessage m) b) = _
    rw [root_trialData]
  rw [hloc]
  exact keccak_wired p P w G R (x := messageDigestInput _ _ _ _) (by omega)
    (Qrom.Graph.posOf_address_eq_none (by omega) fun k ↦ by omega)

/-- The wired oracle and `H` agree on the honest trials when `G` agrees with `H` there. -/
theorem agreeTrials_wired (hG : ∀ z ∈ trialSet p P w, G z = H z) :
    letI := p.params
    Commit.AgreeTrials (parameter p P w) (trialData p P w)
      (Wots.keccakTable (withBases (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
      (xorTable H) := by
  let _ := p.params
  intro i hi l c hc
  have hm : address (trialInput (parameter p P w) (trialData p P w) i l c).val ∈
      trialSet p P w :=
    (Commit.mem_trialCells (parameter p P w) (trialData p P w) address).2 ⟨i, hi, l, c, hc, rfl⟩
  have hlen : (trialInput (parameter p P w) (trialData p P w) i l c).val.length ≠ 112 := by
    rcases (trialInput (parameter p P w) (trialData p P w) i l c).property with h | h <;>
      omega
  rw [keccak_wired p P w G R hlen
    (Commit.posOf_of_mem_trialAddrs (parameter p P w) (trialData p P w) hm), hG _ hm]
  rfl

variable {H G R}

/-- **A successful page is the capped private signature** at the wired oracle. -/
theorem capped_sign_page (hG : ∀ z ∈ trialSet p P w, G z = H z) {r : @Page p.params}
    (hv : pageValid p P w H r) (hrep : reports p P w G r)
    (hR : letI := p.params; R r.msg = r.word)
    {a : Cell} {fnd : @Found p.params} (hb : letI := p.params; r.batch = some (a, fnd)) :
    letI := p.params;
    (capped p (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) P (tab w) R).sign r.msg =
      pageReply p P w r := by
  let _ := p.params
  let _ : ShakeTable := ⟨Wots.shakeTable P (tab w)⟩
  have hfin := Qrom.Graph.keccakOf_input (Qrom.Graph.wired p P (tab w) (rows w) G) R
    (Qrom.Graph.parT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.otsT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.ftsT (Wots.shakeTable P (tab w)) Wots.privSeed)
    (Qrom.Graph.surT (Wots.shakeTable P (tab w)) Wots.privSeed)
  have hd := Qrom.Graph.dataCorrect_tab (Wots.shakeTable P (tab w)) Wots.privSeed _
    (Qrom.Graph.wired p P (tab w) (rows w) G) hfin
  have hco := Qrom.Graph.coordinatesCorrect_tab (Wots.shakeTable P (tab w)) Wots.privSeed _
    (Qrom.Graph.wired p P (tab w) (rows w) G) hfin
  have htab : (Qrom.Graph.Tg p P (tab w)).tab (Qrom.Graph.wired p P (tab w) (rows w) G) =
      rows w := by
    rw [Qrom.Graph.wired, RankedTable.tab_fill]
  have hl : Qrom.Graph.labelsT (Wots.shakeTable P (tab w)) Wots.privSeed
      (Qrom.Graph.wired p P (tab w) (rows w) G) = Y p P (tab w) (rows w) := by
    unfold Qrom.Graph.labelsT
    exact congrArg (Qrom.Graph.labels _) htab
  rw [hl] at hd hco
  rw [capped_sign_eq_graphSign p _ P (tab w) R (trialData p P w)
    (coords p P (tab w) (Y p P (tab w) (rows w))) hd hco r.msg, hR]
  -- the reads of the scan are the page's cells
  obtain ⟨⟨g, hg⟩, hacc⟩ := hv.1
  have hread : ∀ c ∈ r.scan, hashRead (Wots.keccakTable (withBases (publicH
      (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
        (digestAddr (parameter p P w) (trialData p P w).root (decMessage r.msg) c.1) = c.2 :=
    fun c hc ↦ (keccak_wired_digest p P w G R r.msg c.1).trans (hrep c hc)
  have hscan : scanTranscript (Wots.keccakTable (withBases (publicH
      (Qrom.Graph.wired p P (tab w) (rows w) G)) R)) (parameter p P w) (trialData p P w).root
        (decMessage r.msg) (base r.word) (leanSphincs.Quantum.Truncation.scanCutoff p) =
      r.scan := by
    have hL : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by cases p <;> rfl
    rw [scanTranscript, hL, hg]
    exact grindR_congr _ _ fun c hc ↦ hread c (hg ▸ hc)
  have hm := Page.hit_mem hv.1 hb
  have hdig : evalWithAnswerFn (Wots.keccakTable (withBases (publicH
      (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
        (messageDigest (parameter p P w) (trialData p P w).root (decMessage r.msg) (toRand a.1) :
          OracleComp HashSpec MessageDigest) = truncateMessageDigest (fun _ ↦ a.2) := by
    rw [← hread a hm.1]
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind,
      Completeness.eval_sequenceFin, Completeness.eval_oracleHash, evalWithAnswerFn_pure,
      hashRead, digestAddr]
  have hland : Landed (ix a) := by
    have h := Commit.landed_of_digestLands (P := parameter p P w) (data := trialData p P w)
      (Wots.keccakTable (withBases (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) R))
      (decMessage r.msg) a.1 (by rw [hread a hm.1]; exact hm.2)
    rw [hdig] at h
    exact h
  have henc := Commit.encodingsWith_congr (parameter p P w) (trialData p P w)
    (agreeTrials_wired p P w H G R hG) hland
  rw [hv.2 a fnd hb] at henc
  unfold graphSign
  rw [hscan, hacc, hb]
  change Option.map encSignature (assembledWith selectionCutoff _ (parameter p P w)
    (trialData p P w) (coords p P (tab w) (Y p P (tab w) (rows w))) (decMessage r.msg)
      (toRand a.1)) = _
  unfold assembledWith
  dsimp only
  rw [hdig]
  change Option.map encSignature (Option.map _ (encodingsWith selectionCutoff _ (parameter p P w)
    (trialData p P w) (ix a))) = _
  rw [henc]
  unfold pageReply
  rw [hb]
  rfl

/-- **The successful replies of a journal are private signatures.** -/
theorem log_sign {j : @Journal p.params} {l : Log} {t : Cut.Memo}
    (hf : letI := p.params; Journal.Fits (pageValid p P w H) (pageReply p P w) j l t)
    (hG : ∀ z ∈ trialSet p P w, G z = H z)
    (hrep : letI := p.params; ∀ r ∈ j.pages, reports p P w G r)
    (hR : ∀ m u, t m = some u → R m = u) :
    letI := p.params;
    ∀ e ∈ l, e.2 ≠ none →
      e.2 = (detached p (publicH (Qrom.Graph.wired p P (tab w) (rows w) G)) P (tab w) R).sign
        e.1 := by
  let _ := p.params
  intro e he hn
  obtain ⟨r, hr, rfl⟩ := hf.log e he
  change pageReply p P w r ≠ none at hn
  change pageReply p P w r = _
  cases hb : r.batch with
  | none =>
    exfalso
    apply hn
    unfold pageReply
    rw [hb]
    rfl
  | some af =>
    obtain ⟨a, fnd⟩ := af
    have hc := capped_sign_page p P w hG (hf.pages r hr) (hrep r hr) (hR _ _ (hf.word r hr)) hb
    cases hs : pageReply p P w r with
    | none => exact absurd hs hn
    | some s =>
      rw [hs] at hc
      have hd := capped_sign_detached p (G := publicH (Qrom.Graph.wired p P (tab w) (rows w) G))
        (publicH_length _) P (tab w) R r.msg hc
      exact hd.symm

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
