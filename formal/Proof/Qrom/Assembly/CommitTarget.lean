module

public import Proof.Qrom.Assembly.CommitTrials
public import Proof.Qrom.Assembly.EventEnc
public import Proof.Qrom.Assembly.Ranked

@[expose] public section

/-!
# The static selection memory of a committed table

For fixed graph data the honest selection memory is static: `staticSel P data f K` records, for
every key `K`, the honest selection (`honestSel`) on the message the graph labels fix. On a committed
table `f = xorTable H`:

* the memory of a valid key is the stopped selection: the cell of the first accepted trial and its
  digest (`staticSel_keyAt`);
* it reads `H` only at the honest trial addresses (`staticSel_congr`), so it is the same for every
  table agreeing with `H` there, in particular every wired table `Graph.wired p P T v H`
  (`wired_trialAddrs`, `staticSel_wired`);
* **no honest trial address hits its Enc target** (`not_mem_encTgt`, `not_mem_encTgt_of_agree`)
  under any memory agreeing with the static one on the active keys;
* every honest trial address is an encoding cell of an active key (`encCell_of_mem_trialAddrs`)
  whose bytes are `66` long (`unaddr_length_of_mem_trialAddrs`).

The graph signer's counters on a committed table: the layer searches of a valid index all succeed
with the stopped selections (`Committed.encodingsWith_spec`), and the graph signer with the real
counter limit is the one stopped at `2^19` (`Committed.graphSign_limit`).
-/

open Finset OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly.Commit

open Security Security.GraphView Concrete Completeness TargetSum leanSphincs.Quantum.Selection
  QuantumBridge StaticWave.GraphSigner Stopped

section static

variable [Params] (P : PublicParameter) (data : PublicData)

attribute [local irreducible] Prefix.firstEncoding

/-! ### The trial addresses as encoding cells -/

theorem encCell_trial (i : Index) (l : Layer) (c : ℕ) :
    EncCell P (keyAt i l) (address (trialInput P data i l c).val) :=
  ⟨data.keyMessage l (treeIndexAt i l) (leafIndexAt i l), BitVec.ofNat counterBits c,
    (Qrom.Graph.keyMessage_length data l _ _).trans hashBytes_eq.symm, rfl⟩

/-- **Every honest trial address is an encoding cell of an active key.** -/
theorem encCell_of_mem_trialAddrs {z : Address} (hz : z ∈ trialAddrs P data) :
    ∃ K ∈ activeKeys, EncCell P K z := by
  obtain ⟨i, hi, l, c, -, rfl⟩ := (mem_trialCells P data address).1 hz
  exact ⟨keyAt i l, keyAt_mem_activeKeys hi l, encCell_trial P data i l c⟩

/-- **The bytes of an honest trial address are `66` long.** -/
theorem unaddr_length_of_mem_trialAddrs {z : Address} (hz : z ∈ trialAddrs P data) :
    (Qrom.Graph.unaddr z).length = 66 := by
  obtain ⟨i, hi, l, c, -, rfl⟩ := (mem_trialCells P data address).1 hz
  rw [trialInput_val, Qrom.Graph.unaddr_address, keyTrial_length, encLength_eq]
  rw [keyTrial_length, encLength_eq]
  norm_num

/-- Honest trial addresses address no structural position. -/
theorem posOf_of_mem_trialAddrs {z : Address} (hz : z ∈ trialAddrs P data) :
    Qrom.Graph.posOf z = none := by
  obtain ⟨i, hi, l, c, -, rfl⟩ := (mem_trialCells P data address).1 hz
  have hl := keyTrial_length P data (keyAt i l) c
  rw [encLength_eq] at hl
  rw [trialInput_val]
  exact Qrom.Graph.posOf_address_eq_none (by omega) fun k => by omega

/-! ### The static selection memory -/

/-- **The static selection memory**: the honest selection of every key on the message the graph
labels fix. -/
noncomputable def staticSel (f : QueryImpl HashSpec Id) : SelMem :=
  fun K => honestSel P f K (data.keyMessage K.1 K.2.1 K.2.2)

variable {P data}

/-- On a committed table the memory of a valid key is the stopped selection. -/
theorem staticSel_keyAt {f : QueryImpl HashSpec Id} (hc : Committed P data f) {i : Index}
    (hi : Landed i) (l : Layer) :
    staticSel P data f (keyAt i l) = (selection P data f i l).map fun pair =>
      (address (Wots.encodingInput P l (treeIndexAt i l) (leafIndexAt i l)
        (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l)) pair.1), pack pair.2) := by
  show (ReferenceChoice.selection f P l (treeIndexAt i l) (leafIndexAt i l)
    (data.keyMessage l (treeIndexAt i l) (leafIndexAt i l))).map _ = _
  unfold ReferenceChoice.selection
  rw [hc.firstEncoding_limit hi l]
  rfl

/-- **On a committed table the memory of a valid key is the cell and the digest of its first
accepted trial**, whose digest no other trial below the cutoff carries. -/
theorem staticSel_spec {f : QueryImpl HashSpec Id} (hc : Committed P data f) {i : Index}
    (hi : Landed i) (l : Layer) :
    ∃ c < selectionCutoff, ∃ w,
      staticSel P data f (keyAt i l) = some (address (trialInput P data i l c).val, pack w) ∧
      decodeOutput (f (trialInput P data i l c).val) = some w ∧
      ∀ c' < selectionCutoff, c' ≠ c →
        truncateHash (f (trialInput P data i l c').val) ≠ pack w := by
  obtain ⟨c, hcL, w, hs, hw, -, hother⟩ := hc.selection_spec hi l
  refine ⟨c, hcL, w, ?_, hw, hother⟩
  rw [staticSel_keyAt hc hi l, hs]
  rfl

/-- **The static memory reads the table only at the honest trials** (on committed tables). -/
theorem staticSel_congr {f f' : QueryImpl HashSpec Id} (hc : Committed P data f)
    (h : AgreeTrials P data f f') {K : OtsKey} (hK : K ∈ activeKeys) :
    staticSel P data f' K = staticSel P data f K := by
  obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hK
  have hc' := (committed_congr P data h).1 hc
  rw [← hik, staticSel_keyAt hc hi, staticSel_keyAt hc' hi, selection_congr P data h hi]

/-- For digest tables agreeing on the honest trial addresses. -/
theorem staticSel_congr_xor {H G : Digests} (hc : Committed P data (xorTable H))
    (h : ∀ z ∈ trialAddrs P data, G z = H z) {K : OtsKey} (hK : K ∈ activeKeys) :
    staticSel P data (xorTable G) K = staticSel P data (xorTable H) K :=
  staticSel_congr hc (agreeTrials_tableOf P data address fun z hz =>
    congrArg Graph.out (h z hz).symm) hK

/-! ### No honest trial hits its Enc target -/

/-- **No honest trial address hits its Enc target** on a committed table, under any memory that
agrees with the static one on the active keys. -/
theorem not_mem_encTgt {H : Digests} (hc : Committed P data (xorTable H)) {sel : SelMem}
    (hsel : ∀ K ∈ activeKeys, sel K = staticSel P data (xorTable H) K) {z : Address}
    (hz : z ∈ trialAddrs P data) : H z ∉ encTgt P sel z := by
  obtain ⟨i, hi, l, c, hcL, rfl⟩ := (mem_trialCells P data address).1 hz
  rintro ⟨K', hK', hd⟩
  obtain rfl := encCell_unique hK' (encCell_trial P data i l c)
  obtain ⟨c₀, -, w, hs, -, hother⟩ := staticSel_spec hc hi l
  unfold encDigest at hd
  rw [hsel _ (keyAt_mem_activeKeys hi l), hs] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i heq
    have hne : c ≠ c₀ := fun h => heq (by rw [h])
    exact hother c hcL hne (Option.some.inj hd).symm

/-- **The same for any table `G` agreeing with a committed `H` on the honest trial addresses**, under
any memory agreeing on the active keys with the static memory of `G` (equivalently of `H`). -/
theorem not_mem_encTgt_of_agree {H G : Digests} (hc : Committed P data (xorTable H))
    (h : ∀ z ∈ trialAddrs P data, G z = H z) {sel : SelMem}
    (hsel : ∀ K ∈ activeKeys, sel K = staticSel P data (xorTable G) K) {z : Address}
    (hz : z ∈ trialAddrs P data) : G z ∉ encTgt P sel z := by
  rw [h z hz]
  exact not_mem_encTgt hc (fun K hK => (hsel K hK).trans (staticSel_congr_xor hc h hK)) hz

/-! ### The graph signer's counters -/

/-- On a committed table the layer searches of a valid index all succeed, with the stopped
selections. -/
theorem Committed.encodingsWith_spec {f : QueryImpl HashSpec Id} (hc : Committed P data f)
    {i : Index} (hi : Landed i) :
    ∃ found : Layer → Counter × Encoding,
      encodingsWith selectionCutoff f P data i = some found ∧
      ∀ l, selection P data f i l = some (found l) := by
  have h : ∀ l, (selection P data f i l).isSome := fun l => hc.keyGood hi l
  refine ⟨fun l => (selection P data f i l).get (h l), ?_, fun l => (Option.some_get _).symm⟩
  show allSome (fun l => selection P data f i l) = _
  unfold allSome
  rw [dite_eq_left h]

/-- The landing digest call at a base gives a valid index. -/
theorem landed_of_digestLands (f : QueryImpl HashSpec Id) (m : Message) (b : Base)
    (h : digestLands (hashRead f (digestAddr P data.root m b)) = true) :
    Landed (digestIndex (evalWithAnswerFn f
      (messageDigest P data.root m (toRand b) : OracleComp HashSpec MessageDigest))) := by
  have he : evalWithAnswerFn f (messageDigest P data.root m (toRand b) :
      OracleComp HashSpec MessageDigest) =
      truncateMessageDigest (fun _ ↦ hashRead f (digestAddr P data.root m b)) := by
    simp only [messageDigest, messageDigestCall, evalWithAnswerFn_bind, eval_sequenceFin,
      eval_oracleHash, evalWithAnswerFn_pure, hashRead, digestAddr]
  rw [he, digestIndex_truncate]
  exact of_decide_eq_true h

/-- **On a committed table the graph signer with the real counter limit (`2^32`) is the graph
signer stopped at `2^19`**: the accepted digest lands, and the counters chosen at its index are the
stopped selections. -/
theorem Committed.graphSign_limit {f : QueryImpl HashSpec Id} (hc : Committed P data f)
    (L : ℕ) (table : HiddenGraph.Table) (b : Base) (m : Message) :
    graphSign encodingAttemptLimit L f P data table b m =
      graphSign selectionCutoff L f P data table b m := by
  unfold graphSign
  cases hacc : accepted digestLands (scanTranscript f P data.root m b L) with
  | none => rw [Option.bind_none, Option.bind_none]
  | some cell =>
    obtain ⟨-, -, -, -, hhit, -⟩ := (accepted_grindR_eq_some_iff _ _ _ _).mp hacc
    have hl := landed_of_digestLands (P := P) (data := data) f m cell.1 hhit
    simp only [Option.bind_some, assembledWith, hc.encodingsWith_limit hl]

end static

/-! ### Wired tables -/

/-- **A wired table agrees with its free table at the honest trial addresses.** -/
theorem wired_trialAddrs (p : Spec.Profile) (W : _root_.leanSphincs.QuantumGame.Private.Word) (T : _root_.leanSphincs.QuantumGame.Private.Table)
    (v : @Graph.Act p.params → _root_.Quantum.Qrom.DigestResponse) (H : Digests) :
    letI := p.params
    ∀ (P : PublicParameter) (data : PublicData), ∀ z ∈ trialAddrs P data,
      Graph.wired p W T v H z = H z :=
  letI := p.params
  fun P data _ hz => Graph.free_wired p W T v H _ (posOf_of_mem_trialAddrs P data hz)

/-- On a committed free table, the wired table is committed with the same static memory on the
active keys. -/
theorem staticSel_wired (p : Spec.Profile) (W : _root_.leanSphincs.QuantumGame.Private.Word) (T : _root_.leanSphincs.QuantumGame.Private.Table)
    (v : @Graph.Act p.params → _root_.Quantum.Qrom.DigestResponse) (H : Digests) :
    letI := p.params
    ∀ (P : PublicParameter) (data : PublicData), Committed P data (xorTable H) →
      Committed P data (xorTable (Graph.wired p W T v H)) ∧
      ∀ K ∈ activeKeys, staticSel P data (xorTable (Graph.wired p W T v H)) K =
        staticSel P data (xorTable H) K :=
  letI := p.params
  fun P data hc =>
    ⟨(committed_congr_xor P data fun z hz => (wired_trialAddrs p W T v H P data z hz).symm).1 hc,
      fun _ hK => staticSel_congr_xor hc (wired_trialAddrs p W T v H P data) hK⟩

end leanSphincs.QuantumGame.Qrom.Assembly.Commit

end
