module

public import Proof.Qrom.Assembly.UnsignedRegister
public import Proof.Qrom.Assembly.LogReadWin
public import Proof.Qrom.Assembly.Verified

@[expose] public section

open OracleComp OracleSpec

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom _root_.Quantum.Sponge leanSphincs.Quantum.Codec
  leanSphincs.Quantum.Fibers leanSphincs.Security leanSphincs.Security.QuantumClassification
  Concrete Completeness SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

section signed

variable [Params]

/-- Exempt exactly the returned digest pairs, not rejected trials or failed requests. -/
noncomputable def returned (P : PublicParameter) (root : Digest) (tr : Transcript) : Finset Address :=
  (tr.filterMap fun e ↦ e.2.map fun σ ↦
    address (messageDigestInput P root e.1 σ.randomness)).toFinset

theorem returned_sound (P : PublicParameter) (root : Digest) (tr : Transcript) :
    ExemptSigned P root tr (returned P root tr) := by
  intro z hz
  rw [returned, List.mem_toFinset, List.mem_filterMap] at hz
  obtain ⟨e, he, h⟩ := hz
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨e.1, s.randomness, ⟨e, he, s, hs, rfl, rfl⟩, rfl⟩

theorem returned_iff (P : PublicParameter) (root : Digest) (tr : Transcript)
    (m : Message) (r : Randomness) :
    address (messageDigestInput P root m r) ∈ returned P root tr ↔ PairSigned tr m r := by
  constructor
  · intro h
    by_contra hn
    exact not_mem_of_exemptSigned (returned_sound P root tr) hn h
  · rintro ⟨e, he, s, hs, rfl, rfl⟩
    rw [returned, List.mem_toFinset, List.mem_filterMap]
    exact ⟨e, he, by rw [hs]; rfl⟩

end signed

variable (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
  (R : Private.Bases) (v : @Act p.params → DigestResponse) (o : Output)

theorem log_held {M : Type} (s : RomReg Address DigestResponse M)
    (r : Bool × QueryLog RSpec) (hw : wins (Private.detached p (publicH H) P T R) o)
    (hr : IsTranscript (verifyOC (Private.detached p (publicH H) P T R).pk o.1) r)
    (hc : ∀ e ∈ r.2, H e.1 = e.2) (hh : ∀ e ∈ r.2, unionH s e.1 = some e.2) :
    ∀ x ∈ @trace p.params (keccakFn H R) (keysOf p (keccakFn H R)
      (shakeFn p P T) Private.zeros).1 (decMessage o.1.1) (decSignature p o.1.2),
      unionH s (address x) = some (H (address x)) := by
  have hlen : o.1.2.length = SIG := by
    by_contra hl
    exact not_wins_of_length (hashesAgree_detached p H P T R) Private.zeros o hl hw
  intro x hx
  have hem : (⟨address x, H (address x)⟩ : (_ : Address) × DigestResponse) ∈ r.2 := by
    rw [transcript_log_detached p H P T R o.1 hlen hr hc]
    exact List.mem_map_of_mem hx
  exact hh _ hem

/-- The postcondition on the *raw, ordered* `withReads` transcript of the byte verifier.
No existential encoding match at an unreached leaf, including for a replayed message. -/
theorem verified_log_hit (Sr : Type) (r : Bool × QueryLog RSpec) :
    letI := p.params
    letI : ShakeTable := ⟨shakeFn p P T⟩
    let G := wired p P T v H
    let honest := StaticWave.capped p (publicH G) P T R
    let f := keccakFn G R
    let pk := (keysOf p f (shakeFn p P T) Private.zeros).1
    let seed := decSeed Private.zeros
    let m := decMessage o.1.1
    let σ := decSignature p o.1.2
    let tr := typedLog p f (shakeFn p P T) Private.zeros o.2
    StaticWave.Good p (publicH G) P T → ¬StaticWave.Wots.Bad p (publicH G) P T →
    (∀ e ∈ o.2, e.2 = honest.sign e.1) → wins (Surrogates.reveal p T honest) o →
    IsTranscript (verifyOC honest.pk o.1) r → (∀ e ∈ r.2, G e.1 = e.2) →
    ∀ s : RomReg Address DigestResponse (Finset Sr × (Finset Address × SelMem)),
    (∀ e ∈ r.2, unionH s e.1 = some e.2) →
    s.2.2.2 = (returned pk.parameter pk.root tr, signedSel f pk seed tr) →
    s ∈ BadE pk.parameter (otsSecrets f pk.parameter seed) (ftsSecrets f pk.parameter seed)
        (surrogates pk.parameter seed) v pk.root (keptOf (disclosed f pk tr))
        (fun ex z ↦ z ∈ ex) Sr ∨
      HiddenTopHeld f pk seed m σ s.2.2.2.2 s ∨
      HiddenPredHeld f pk seed m σ s ∨
      HiddenForsHeld f pk seed (disclosed f pk tr) s := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeFn p P T⟩
  intro G a f pk seed m σ tr hg hb hlog hw hr hc s hh hmem
  have he : a = Private.detached p (publicH G) P T R :=
    StaticWave.capped_eq_detached p P T R (publicH_length G) hg hb
  have hwin : wins a o := hw
  rw [he] at hwin hlog hr
  have hs : SelSound f pk.parameter seed s.2.2.2.2 := by
    rw [hmem]
    exact selSound_signedSel f pk seed tr
  have hx : ExemptSigned pk.parameter pk.root tr s.2.2.2.1 := by
    rw [hmem]
    exact returned_sound pk.parameter pk.root tr
  exact win_mem_badE_reach_wired p H P T R v o hlog hwin Sr s
    (log_held p G P T R o s r hwin hr hc hh) hs hx

end leanSphincs.QuantumGame.Qrom.Assembly
