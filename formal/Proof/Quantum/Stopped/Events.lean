module

public import Proof.Quantum.Classification.Fixed
public import Proof.Quantum.Stopped.Runtime
public import Proof.Quantum.Stopped.Scan

@[expose] public section

/-! # The stopped runtime's signing log and C1's event

The runtime (`Runtime.lean`) logs only signing requests and their replies. A first request runs the
stopped scan of its window from the private base and caches the ticket; a repeat replays the cached
answer, charged as a request, with no new scan. A failed request is a logged `none`.

* **Agreement on visited cells.** A ticket is determined by the runtime at the cells its scan visits,
  rejected cells included (`Engine.scan_eq_of_agree`, from Scan's `grindR_eq_of_agree`).
* **Lifting.** Every request keeps the history `Sound` for a deterministic signer, both the log and
  the cache (`Engine.sound_repeatLog`, `Engine.sound_insert`, `Engine.sound_step`,
  `Engine.sound_step_of_agree`): repeats, cached failures and
  adaptive choices included.
* **Replays.** On a consistent log a replay is exactly a requested message whose deterministic reply
  is the submitted signature (`logReplay_iff`); a failed request, or any signature other than the
  one returned for a previously signed message, is never a replay (`not_logReplay_of_none`,
  `not_logReplay_of_ne`).
* **C1.** For a consistent log of the real signer at fixed hashes (`event_of_consistent`), or of the
  byte-level signer over a permutation (`event_bytes_of_consistent`, `event_of_sound`), every
  accepted non-replayed forgery has C1's `Event`: in particular a different signature on a signed
  message (`event_of_changed`, `event_of_sound_changed`) and any accepted signature on a message
  whose requests failed (`event_of_failed`).
-/

namespace leanSphincs.QuantumGame.Stopped

/-! ### Memoized signing logs -/

section log

variable {Msg Sig : Type}

/-- The classical signing log: requests in order with their replies, `none` for a failure. -/
abbrev SignLog (Msg Sig : Type) := List (Msg × Option Sig)

/-- Every reply of the log is the deterministic signer's reply to its request. -/
def Consistent (sign : Msg → Option Sig) (log : SignLog Msg Sig) : Prop :=
  ∀ e ∈ log, e.2 = sign e.1

/-- The submitted signature was returned for that message. -/
def LogReplay (log : SignLog Msg Sig) (m : Msg) (s : Sig) : Prop :=
  ∃ e ∈ log, e.1 = m ∧ e.2 = some s

/-- **Replays on a consistent log**: a requested message whose deterministic reply is the
signature. -/
theorem logReplay_iff {sign : Msg → Option Sig} {log : SignLog Msg Sig} (hlog : Consistent sign log)
    (m : Msg) (s : Sig) : LogReplay log m s ↔ m ∈ log.map Prod.fst ∧ sign m = some s := by
  constructor
  · rintro ⟨e, he, rfl, hs⟩
    exact ⟨List.mem_map_of_mem he, (hlog e he).symm.trans hs⟩
  · rintro ⟨hm, hs⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact ⟨e, he, rfl, (hlog e he).trans hs⟩

/-- An unrequested message is never a replay. -/
theorem not_logReplay_of_not_mem {log : SignLog Msg Sig} {m : Msg} (h : m ∉ log.map Prod.fst)
    (s : Sig) : ¬LogReplay log m s := by
  rintro ⟨e, he, rfl, -⟩
  exact h (List.mem_map_of_mem he)

/-- A message whose request failed is never a replay. -/
theorem not_logReplay_of_none {sign : Msg → Option Sig} {log : SignLog Msg Sig}
    (hlog : Consistent sign log) {m : Msg} (hm : sign m = none) (s : Sig) : ¬LogReplay log m s := by
  rw [logReplay_iff hlog, hm]
  simp

/-- **A changed signature on a signed message is never a replay.** -/
theorem not_logReplay_of_ne {sign : Msg → Option Sig} {log : SignLog Msg Sig}
    (hlog : Consistent sign log) {m : Msg} {s₀ s : Sig} (hm : sign m = some s₀) (hs : s ≠ s₀) :
    ¬LogReplay log m s := by
  rw [logReplay_iff hlog, hm]
  exact fun h ↦ hs (Option.some.inj h.2).symm

end log

/-! ### The runtime's history stays consistent -/

section engine

variable {D Y V : Type}

/-- The classical history is sound for a deterministic signer: every logged reply and every cached
ticket's answer is the signer's reply to its request. -/
def Sound (sign : Req → Resp) (s : History D Y V) : Prop :=
  Consistent sign s.log ∧ ∀ m t, s.cache m = some t → t.answer = sign m

theorem sound_start (sign : Req → Resp) (f : D → Y) : Sound sign (start (V := V) f).toHistory :=
  ⟨fun _ h ↦ by simp [start] at h, fun _ _ h ↦ by simp [start] at h⟩

namespace Engine

variable (e : Engine D Y V)

/-- A scan is determined by the runtime at the cells it visits, the rejected ones included. -/
theorem scan_eq_of_agree {f read : D → Y} {m : Req} {b : Base}
    (h : ∀ d ∈ (grindR e.hit f (e.cells m b)).map Prod.fst, read d = f d) :
    e.scan m b read = e.scan m b f := by
  simp only [scan, grindR_eq_of_agree e.hit f h]

/-- A repeat replays a cached ticket. -/
theorem sound_repeatLog {sign : Req → Resp} {s : History D Y V} (hs : Sound sign s) {m : Req}
    {t : Ticket D Y} (ht : s.cache m = some t) : Sound sign (repeatLog s m t) := by
  refine ⟨fun x hx ↦ ?_, hs.2⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hs.1 x hx
  · rw [List.mem_singleton.mp hx]
    exact hs.2 m t ht

/-- A first request caches and logs a ticket answering as the signer does. -/
theorem sound_insert {sign : Req → Resp} {s : History D Y V} (hs : Sound sign s) (m : Req)
    (t : Ticket D Y) (ht : t.answer = sign m) : Sound sign (e.insert s m t) := by
  refine ⟨fun x hx ↦ ?_, fun k u hk ↦ ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hs.1 x hx
    · rw [List.mem_singleton.mp hx]
      exact ht
  · change Function.update s.cache m (some t) k = some u at hk
    by_cases hkm : k = m
    · subst hkm
      rw [Function.update_self, Option.some.injEq] at hk
      rw [← hk]
      exact ht
    · rw [Function.update_of_ne hkm] at hk
      exact hs.2 k u hk

variable [DecidableEq D]

/-- **Lifting through one request.** A sound history stays sound when a first request's scan
answers as the signer does; a repeat replays its cached ticket with no new scan. -/
theorem sound_step {sign : Req → Resp} {s : State D Y V} (hs : Sound sign s.toHistory) (m : Req)
    (b : Base) (read : D → Y) (hnew : s.cache m = none → (e.scan m b read).answer = sign m) :
    Sound sign (e.step s m b read).toHistory := by
  cases hc : s.cache m with
  | some t =>
    rw [e.step_cached _ _ _ _ hc]
    exact sound_repeatLog hs hc
  | none =>
    rw [e.step_new _ _ _ _ hc]
    exact e.sound_insert hs m _ (hnew hc)

/-- **Lifting with the honest table.** If the signer's reply is the scan of the honest table `f`
from the request's base, a first request whose runtime agrees with `f` at the visited cells keeps
the history sound. -/
theorem sound_step_of_agree {sign : Req → Resp} {s : State D Y V} (hs : Sound sign s.toHistory)
    (m : Req) (b : Base) (f read : D → Y) (hsign : s.cache m = none → sign m = (e.scan m b f).answer)
    (hread : s.cache m = none → ∀ d ∈ (grindR e.hit f (e.cells m b)).map Prod.fst, read d = f d) :
    Sound sign (e.step s m b read).toHistory :=
  e.sound_step hs m b read fun hc ↦ by rw [e.scan_eq_of_agree (hread hc), hsign hc]

end Engine

end engine

/-! ### C1's event on consistent logs -/

section classification

open leanSphincs.Security.QuantumClassification

variable [Params] (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)

/-- C1's replay is the log's. -/
theorem replay_iff_logReplay (log : Transcript) (m : Message) (s : Signature) :
    Replay log m s ↔ LogReplay log m s :=
  Iff.rfl

/-- **Lifting to C1.** For a log consistent with the real signer at fixed hashes, through any
repeats and failures, an accepted forgery that is not a logged replay has the event. -/
theorem event_of_consistent (hb : 0 < keptHeight topLayer) (seed : MasterSeed) (log : Transcript)
    (hlog : Consistent (fixedSign f T (fixedKeys f T seed).2) log) (m : Message) (s : Signature)
    (hverified : fixedVerify f (fixedKeys f T seed).1 m s = true) (hfresh : ¬LogReplay log m s) :
    letI : ShakeTable := ⟨T⟩
    Event f (fixedKeys f T seed).1 seed log m s :=
  win_implies_event_fixed f T hb seed log hlog m s hverified hfresh

/-- **A changed signature on a signed message** has the event. -/
theorem event_of_changed (hb : 0 < keptHeight topLayer) (seed : MasterSeed) (log : Transcript)
    (hlog : Consistent (fixedSign f T (fixedKeys f T seed).2) log) {m : Message} {s₀ s : Signature}
    (hsigned : fixedSign f T (fixedKeys f T seed).2 m = some s₀) (hs : s ≠ s₀)
    (hverified : fixedVerify f (fixedKeys f T seed).1 m s = true) :
    letI : ShakeTable := ⟨T⟩
    Event f (fixedKeys f T seed).1 seed log m s :=
  event_of_consistent f T hb seed log hlog m s hverified (not_logReplay_of_ne hlog hsigned hs)

/-- An accepted signature on a message whose (possibly repeated) requests failed has the event. -/
theorem event_of_failed (hb : 0 < keptHeight topLayer) (seed : MasterSeed) (log : Transcript)
    (hlog : Consistent (fixedSign f T (fixedKeys f T seed).2) log) {m : Message} (s : Signature)
    (hfailed : fixedSign f T (fixedKeys f T seed).2 m = none)
    (hverified : fixedVerify f (fixedKeys f T seed).1 m s = true) :
    letI : ShakeTable := ⟨T⟩
    Event f (fixedKeys f T seed).1 seed log m s :=
  event_of_consistent f T hb seed log hlog m s hverified (not_logReplay_of_none hlog hfailed s)

end classification

section bytes

open leanSphincs.Security.QuantumClassification leanSphincs.Spec leanSphincs.Model

/-- The byte-level signer over a permutation, under the key of a seed. -/
def byteSign (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) : Option Bytes :=
  Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList)

/-- **Lifting to C1 for the byte-level scheme.** For a byte log consistent with the byte signer,
an accepted forgery that is not a logged replay has the event of the decoded forgery. -/
theorem event_bytes_of_consistent (p : Profile) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (log : SignLog (Vector UInt8 MSG_LEN) Bytes) (hlog : Consistent (byteSign p σ s) log)
    (m : Vector UInt8 MSG_LEN) (sig : Bytes)
    (hverified : Id.run (Gen.verify (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1
      m.toList sig) = true)
    (hfresh : ¬LogReplay log m sig) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf σ⟩
    Event (keccakOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).1 (decSeed s)
      (log.map fun entry ↦ (decMessage entry.1,
        fixedSign (keccakOf σ) (shakeOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2
          (decMessage entry.1)))
      (decMessage m) (decSignature p sig) :=
  win_implies_event_bytes p σ s log hlog m sig hverified hfresh

/-- **C1 for the runtime.** For a history sound for the byte signer, every accepted forgery that
is not a replay of the history's log has the event. -/
theorem event_of_sound {D Y V : Type} (p : Profile) (σ : Equiv.Perm KeccakState)
    (s : Vector UInt8 32) (h : History D Y V) (hs : Sound (byteSign p σ s) h)
    (m : Vector UInt8 MSG_LEN) (sig : Bytes)
    (hverified : Id.run (Gen.verify (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1
      m.toList sig) = true)
    (hfresh : ¬LogReplay h.log m sig) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf σ⟩
    Event (keccakOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).1 (decSeed s)
      (h.log.map fun entry ↦ (decMessage entry.1,
        fixedSign (keccakOf σ) (shakeOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2
          (decMessage entry.1)))
      (decMessage m) (decSignature p sig) :=
  event_bytes_of_consistent p σ s h.log hs.1 m sig hverified hfresh

/-- **A changed signature on a previously signed message** has the event, whatever the history. -/
theorem event_of_sound_changed {D Y V : Type} (p : Profile) (σ : Equiv.Perm KeccakState)
    (s : Vector UInt8 32) (h : History D Y V) (hs : Sound (byteSign p σ s) h)
    {m : Vector UInt8 MSG_LEN} {sig₀ sig : Bytes} (hsigned : byteSign p σ s m = some sig₀)
    (hne : sig ≠ sig₀)
    (hverified : Id.run (Gen.verify (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1
      m.toList sig) = true) :
    letI := p.params
    letI : ShakeTable := ⟨shakeOf σ⟩
    Event (keccakOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).1 (decSeed s)
      (h.log.map fun entry ↦ (decMessage entry.1,
        fixedSign (keccakOf σ) (shakeOf σ) (fixedKeys (keccakOf σ) (shakeOf σ) (decSeed s)).2
          (decMessage entry.1)))
      (decMessage m) (decSignature p sig) :=
  event_of_sound p σ s h hs m sig hverified (not_logReplay_of_ne hs.1 hsigned hne)

end bytes

end leanSphincs.QuantumGame.Stopped
