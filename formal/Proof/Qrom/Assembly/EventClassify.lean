module

public import Proof.Qrom.Simulate
public import Proof.Quantum.Codec.Honest
public import Proof.Quantum.Classification.Fixed

@[expose] public section

/-! # C1 for the private QROM honest party

The honest party of Q1's private game is `Private.detached p (publicH H) P T R`: the byte scheme
with Keccak-256 the public digest oracle `publicH H` except at 112-byte inputs (`PRF_msg`, answered by
the private bases `R`), SHAKE256 the private expansion of `P, T` and the zero seed. Its two hashes
agree (`Spec.HashesAgree`) with the typed functions `keccakFn H R` and `shakeFn p P T`
(`hashesAgree_detached`); off 112-byte inputs `keccakFn H R` is the digest register read as a
256-bit output (`keccakFn_of_ne`).

* **C1 for any agreeing byte hashes** (`event_of_wins`): a winning output of `honest p s G` whose
  log is the signer's has C1's `Event` for the typed key of `s`, the typed transcript of the log and
  the decoded forgery. Freshness is the game's: no `(message, some signature)` entry; failed requests,
  repeats and a changed signature on a signed message are included.
* **The private game** (`event_of_wins_detached`): the same for `Private.detached`, both profiles.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec
  leanSphincs.Security.QuantumClassification

/-! ### C1 for byte hashes agreeing with fixed functions -/

section General

variable (p : Profile) {G : Hashes Id} {f : QueryImpl HashSpec Id}
  {Tsh : HashInput → @ShakeOutput p.params}

/-- The typed transcript of a byte log: the typed signer's answer to each decoded request. -/
def typedLog (f : QueryImpl HashSpec Id) (Tsh : HashInput → @ShakeOutput p.params) (s : Seed)
    (log : Log) : @Transcript p.params :=
  log.map fun e ↦ (decMessage e.1, signOf p f Tsh (keysOf p f Tsh s).2 (decMessage e.1))

/-- **C1 for the byte game at agreeing hashes.** A winning output whose log entries are the
signer's answers has C1's event: a tree hit, a WOTS+C or FORS event at a landed index, or the
canonical opening of a fresh message/randomizer pair whose digest input is queried and whose FORS
leaves are covered by the transcript or which queries an unrevealed FORS secret. -/
theorem event_of_wins (hG : @HashesAgree p.params G f Tsh) (s : Seed) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (honest p s G).sign e.1) (hw : wins (honest p s G) o) :
    letI := p.params
    letI : ShakeTable := ⟨Tsh⟩
    Event f (keysOf p f Tsh s).1 (decSeed s) (typedLog p f Tsh s o.2) (decMessage o.1.1)
      (decSignature p o.1.2) := by
  let := p.params
  obtain ⟨hv, hfresh⟩ := hw
  rw [honest_verify hG, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hlen, hv⟩ := hv
  refine win_implies_event_fixed f Tsh (keptHeight_top_pos p)
    (decSeed s) _ (fun e he ↦ ?_) _ _ hv ?_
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

end General

/-! ### The private honest party -/

section Detached

variable (p : Profile)

/-- Keccak-256 of the private game as a typed function. -/
def keccakFn (H : Digests) (R : Private.Bases) : QueryImpl HashSpec Id := fun x ↦
  ofBytesLE 32 (Private.withBases (publicH H) R x)

/-- SHAKE256 of the private game as a typed function: the full private expansion read. -/
def shakeFn (P : Private.Word) (T : Private.Table) : HashInput → @ShakeOutput p.params := fun x ↦
  (ofBytesLE 20480 (Private.expansion P Private.zeros T x 20480)).cast (shakeOutputBits_eq p).symm

/-- Off 112-byte inputs the typed Keccak-256 is the digest register. -/
theorem keccakFn_of_ne (H : Digests) (R : Private.Bases) {x : Bytes} (hx : x.length ≠ 112) :
    keccakFn H R x = (bitsEquiv 256).symm (H (address x)) := by
  unfold keccakFn Private.withBases
  rw [dite_eq_right hx]
  exact ofBytesLE_bytesLE _

theorem take_resize (x : Bytes) {l n : ℕ} (h : l ≤ n) :
    (Private.resize x n).take l = Private.resize x l := by
  simp only [Private.resize, List.take_append, List.take_take, List.length_take,
    List.take_replicate]
  congr 2
  · exact Nat.min_eq_left h
  · omega

/-- **The private hashes agree with the typed functions.** -/
theorem hashesAgree_detached (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) :
    @HashesAgree p.params (Private.hashes (Private.withBases (publicH H) R) P Private.zeros T)
      (keccakFn H R) (shakeFn p P T) := by
  refine ⟨fun x ↦ ?_, fun x l hl ↦ ?_⟩
  · exact (bytesLE_ofBytesLE (Private.length_withBases (publicH_length H) R x)).symm
  · show Private.expansion P Private.zeros T x l = _
    have hl' : l ≤ 20480 := (shakeBytes_eq p) ▸ hl
    have hb : bytesLE (@shakeBytes p.params) (shakeFn p P T x) =
        Private.expansion P Private.zeros T x 20480 :=
      (bytesLE_cast (shakeBytes_eq p).symm _).trans
        (bytesLE_ofBytesLE (Private.length_resize _ _))
    rw [hb]
    unfold Private.expansion
    exact (take_resize _ hl').symm

/-- **C1 for the private QROM game**: every winning output of `Private.detached` whose log is the
signer's has C1's event, at the typed functions of the private hashes. -/
theorem event_of_wins_detached (H : Digests) (P : Private.Word) (T : Private.Table)
    (R : Private.Bases) (o : Output)
    (hlog : ∀ e ∈ o.2, e.2 = (Private.detached p (publicH H) P T R).sign e.1)
    (hw : wins (Private.detached p (publicH H) P T R) o) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    Event (keccakFn H R) (keysOf p (keccakFn H R) (shakeFn p P T) Private.zeros).1
      (decSeed Private.zeros) (typedLog p (keccakFn H R) (shakeFn p P T) Private.zeros o.2)
      (decMessage o.1.1) (decSignature p o.1.2) :=
  event_of_wins p (hashesAgree_detached p H P T R) Private.zeros o hlog hw

end Detached

end leanSphincs.QuantumGame.Qrom.Assembly
