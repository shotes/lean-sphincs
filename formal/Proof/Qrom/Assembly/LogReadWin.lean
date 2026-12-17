module

public import Proof.Qrom.Assembly.LogRead
public import Proof.Qrom.Assembly.EventTrace
public import Proof.Qrom.Assembly.EventWinTable
public import Proof.Quantum.Stopped.EventsRead

@[expose] public section

/-! # The final reads of the private game are the typed verifier's trace

For the detached honest party of Q1 (`Private.detached p (publicH H) P T R`) and a forgery of `SIG`
bytes, the read log of the final verifier `verifyOC`, run against the digest oracle `H`
(`Quantum.Sponge.logRun`), is exactly the typed trace `trace (keccakFn H R) pk m σ` of the decoded
forgery, each input `x` logged as the read `⟨address x, H (address x)⟩`, in order
(`verifyOC_log_detached`). The typed Keccak-256 `keccakFn H R` differs from the digest register only
on 112-byte inputs, which the trace never holds (`fit_of_mem_trace`), so the trace is that of
`readFn H` (`trace_keccakFn`); the byte verifier makes the typed verifier's calls one for one
(`LogRead.reads_verify`). The same holds for every transcript of `verifyOC` whose answers are `H`
(`transcript_log_detached`), which is what the classical reads of `withReads` record at a database
holding `H`.

Hence every property of a win's trace and the digest oracle's answers on it is a property of the
read log (`exists_trace_iff_log`): C1's structural class of `win_classes_agree` is a read
`⟨z, y⟩` of the final verification with `y ∈ structTgt … z` (`win_classes_log`), an event of the
recorded log of the kind that `Stopped.qrom_endRead_heldUp` bounds by its upward closure `HeldUp`.
-/

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge leanSphincs.Quantum.Codec leanSphincs.Security
  leanSphincs.Security.QuantumClassification SignatureWitness GraphCorrectness TargetAssignment
  HiddenBridge Graph _root_.Quantum.Qrom _root_.Quantum.Sponge

/-! ### Traces and logs depend only on the answers read -/

section Congr

variable [Params]

/-- The queried inputs under `g` are those under `f` when the two agree on them. -/
theorem queriedInputs_congr {α : Type} {f g : QueryImpl HashSpec Id} (oa : OracleComp HashSpec α)
    (h : ∀ x ∈ queriedInputs f oa, f x = g x) : queriedInputs g oa = queriedInputs f oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [queriedInputs_query_bind] at h
    rw [queriedInputs_query_bind, queriedInputs_query_bind, ← h t List.mem_cons_self,
      ih (f t) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- The trace under the private Keccak-256 is the trace under the digest register: the trace never
holds a 112-byte input. -/
theorem trace_keccakFn (H : Digests) (R : Private.Bases) (pk : PublicKey) (m : Message)
    (σ : Signature) : trace (keccakFn H R) pk m σ = trace (readFn H) pk m σ := by
  let : ShakeTable := ⟨fun _ ↦ 0⟩
  exact (queriedInputs_congr _ fun x hx ↦
    keccakFn_of_ne H R (fit_of_mem_trace (keccakFn H R) pk m σ hx).2).symm

omit [Params] in
/-- The log of a run with the answers `H` holds the answer `H a` at each read address `a`. -/
theorem logRun_eq_map (H : Digests) {β : Type} (Y : OracleComp RSpec β) :
    (logRun H Y).2 = ((logRun H Y).2.map Sigma.fst).map fun a ↦ ⟨a, H a⟩ := by
  rw [List.map_map]
  refine (List.map_id _).symm.trans (List.map_congr_left fun e he ↦ ?_)
  obtain ⟨a, b⟩ := e
  have := logRun_consistent H Y _ he
  dsimp only at this
  subst this
  rfl

end Congr

/-! ### The final verifier -/

section Final

variable (p : Profile)

/-- **The read log of `verifyOC`**, for the encoding of a typed public key and a forgery of `SIG`
bytes: the typed trace of the decoded forgery under `readFn H`, each input read at its address. -/
theorem verifyOC_log (H : Digests) (pk : @PublicKey p.params) (F : QuantumGame.F)
    (hF : F.2.length = SIG) :
    (logRun H (verifyOC (@encPublicKey p.params pk) F)).2 =
      (@trace p.params (readFn H) pk (decMessage F.1) (decSignature p F.2)).map
        fun x ↦ ⟨address x, H (address x)⟩ := by
  let := p.params
  have h := reads_verify (H := H) p.shape pk (decMessage F.1) (decSignature p F.2)
  rw [encMessage_decMessage, encSignature_decSignature p _ hF] at h
  rw [logRun_eq_map H, show (logRun H (verifyOC (encPublicKey pk) F)).2.map Sigma.fst = _ from h,
    List.map_map]
  rfl

/-- The public key of the detached honest party is the encoding of the typed key. -/
theorem detached_pk_encoding (H : Digests) (P : Private.Word) (T : Private.Table) (R : Private.Bases) :
    (Private.detached p (publicH H) P T R).pk =
      @encPublicKey p.params (keysOf p (keccakFn H R) (shakeFn p P T) Private.zeros).1 :=
  honest_pk (hashesAgree_detached p H P T R) Private.zeros

/-- **The read log of the private game's final verification is the typed trace.** -/
theorem verifyOC_log_detached (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (F : QuantumGame.F) (hF : F.2.length = SIG) :
    (logRun H (verifyOC (Private.detached p (publicH H) P T R).pk F)).2 =
      (@trace p.params (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T) Private.zeros).1
        (decMessage F.1) (decSignature p F.2)).map fun x ↦ ⟨address x, H (address x)⟩ := by
  let := p.params
  rw [detached_pk_encoding, verifyOC_log p H _ F hF, trace_keccakFn]

/-- The same for every transcript of the final verification whose answers are those of `H`, as
the classical reads of `withReads` record them. -/
theorem transcript_log_detached (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (F : QuantumGame.F) (hF : F.2.length = SIG)
    {r : Bool × QueryLog RSpec}
    (hr : IsTranscript (verifyOC (Private.detached p (publicH H) P T R).pk F) r)
    (hc : ∀ e ∈ r.2, H e.1 = e.2) :
    r.2 = (@trace p.params (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T)
      Private.zeros).1 (decMessage F.1) (decSignature p F.2)).map
        fun x ↦ ⟨address x, H (address x)⟩ := by
  rw [eq_logRun_of_isTranscript H hr hc]
  exact verifyOC_log_detached p H P T R F hF

/-- **Every input of the trace is read**, at its address and with the answer `H (address x)`. -/
theorem mem_log_of_mem_trace (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (F : QuantumGame.F) (hF : F.2.length = SIG) {x : Bytes}
    (hx : x ∈ @trace p.params (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T)
      Private.zeros).1 (decMessage F.1) (decSignature p F.2)) :
    (⟨address x, H (address x)⟩ : (_ : Address) × DigestResponse) ∈
      (logRun H (verifyOC (Private.detached p (publicH H) P T R).pk F)).2 := by
  rw [verifyOC_log_detached p H P T R F hF]
  exact List.mem_map_of_mem hx

/-- **A property of the trace's answers is a property of the read log**, and back. -/
theorem exists_trace_iff_log (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (F : QuantumGame.F) (hF : F.2.length = SIG)
    (Q : Address → DigestResponse → Prop) :
    (∃ x ∈ @trace p.params (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T)
      Private.zeros).1 (decMessage F.1) (decSignature p F.2), Q (address x) (H (address x))) ↔
      ∃ e ∈ Stopped.logPairs (logRun H (verifyOC (Private.detached p (publicH H) P T R).pk F)).2,
        Q e.1 e.2 := by
  rw [Stopped.logPairs, verifyOC_log_detached p H P T R F hF, List.map_map]
  constructor
  · rintro ⟨x, hx, hQ⟩
    exact ⟨_, List.mem_map_of_mem hx, hQ⟩
  · rintro ⟨e, he, hQ⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact ⟨x, hx, hQ⟩

/-- **The four classes of a win, the structural one read by the final verification**:
`win_classes_agree` with its tree hit stated on the read log of `verifyOC`, a read `⟨z, y⟩` with
`y ∈ structTgt … z`. -/
theorem win_classes_log (H : Digests) (P : Private.Word) (T : Private.Table)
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
    (∃ e ∈ Stopped.logPairs (logRun H (verifyOC (Private.detached p (publicH H) P T R).pk o.1)).2,
      e.2 ∈ structTgt pk.parameter ots fts sur v e.1) ∨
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
  have hF : o.1.2.length = SIG := by
    by_contra hl
    exact not_wins_of_length (hashesAgree_detached p H P T R) Private.zeros o hl hw
  rcases win_classes_agree p H P T R o hlog hw v hagree with h | h
  · exact Or.inl ((exists_trace_iff_log p H P T R o.1 hF
      fun z y ↦ y ∈ structTgt pk.parameter ots fts sur v z).mp h)
  · exact Or.inr h

end Final

end leanSphincs.QuantumGame.Qrom.Assembly
