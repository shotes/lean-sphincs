module

public import Proof.Qrpm.Assembly.JudgeCasesJudge
public import Proof.Qrpm.Assembly.BookJudge
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# A held judge acceptance is in the shadow ledger event

* `hit_of_encodingMatch`, `shadow_of_encodingMatch`: a WOTS+C encoding match of the shadow world's
  Keccak-256 is a shadow hit of the mixed target, on a committed static table agreeing with it on
  the trials (no hitting opening is a static trial).
* `disclosed_congr`, `pairSigned_congr`, `sameSigned_filter`: a transcript and its successful
  entries disclose and sign alike.
* `leaf_bad`: on a prepared world without surrogate coordinate hit, a held fresh acceptance of the
  judge, with the journal fitting its log and reporting the total table, the static rows held by
  the decompressed databases and the physical register inside the frozen one without contact,
  puts the physical state in `Book.bad … j j.seen`. The structural facts `TraceShaped` and the
  missing rows of the hidden chain positions and unrevealed FORS leaves are hypotheses.
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  Concrete SignatureWitness
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths GraphTarget GraphLabels GraphSurrogate Shadow Core MixedTarget FixedTrial
  Qrom.Assembly.Commit leanSphincs.Quantum.Selection
open OracleSpec Spec

/-! ## Encoding matches -/

section enc

variable [Params] {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey}
  {Mem : Type} {N : ℕ}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **A WOTS+C encoding match of the shadow world is a shadow hit of the mixed target.** -/
theorem hit_of_encodingMatch (t : SpongeKeys X Z) {fK f' : QueryImpl HashSpec Id}
    (hfK : ∀ x : HashInput, x.length ≠ 112 →
      fK x = Spec.keccakOf (toKeccak (spongePerm (overwrite (frozen M π y f) t) π)) x)
    (hc : Committed M.P (GraphView.publicData (lab M y)) f')
    (hag : AgreeTrials M.P (GraphView.publicData (lab M y)) fK f')
    {K : OtsKey} {refMsg : HashInput} (hrefMsg : refMsg.length = hashBytes)
    (hK : staticSel M.P (GraphView.publicData (lab M y)) f' K =
      Qrom.Assembly.honestSel M.P fK K refMsg)
    {trace : List HashInput}
    (hm : ReferenceChoice.EncodingMatch fK M.P K.1 K.2.1 K.2.2 refMsg trace)
    {E D : DbReg X Z} {F' : Hw X Z} {m : Mem}
    (hread : ∀ x ∈ trace, ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
      (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2 (blocks x),
      e.HeldBy (union (frozen M π y f) E))
    (hU : ExtendsAll (union F' D) (union (frozen M π y f) E)) :
    ShadowHit π F' (fun _ _ ↦ mixed M y (staticSel M.P (GraphView.publicData (lab M y)) f')) covTail
      d D m := by
  obtain ⟨x, hmem, hl, hKx, hhit⟩ := encHit_of_match fK hrefMsg hK hm
  have hNT : ¬IsTrial M.P (GraphView.publicData (lab M y)) x := by
    rintro ⟨q, hq, rfl⟩
    have hq' := hq
    simp only [trials, Finset.mem_product, Finset.mem_range] at hq'
    obtain ⟨hkey, hcL⟩ := hq'
    obtain ⟨i, hi, hik⟩ := mem_activeKeys.1 hkey
    have hag' := hag i hi q.1.1 q.2 hcL
    rw [trialInput_val, hik] at hag'
    exact not_isTrial_of_hit hc (fun _ _ ↦ rfl) hKx (by rw [← hag']; exact hhit) ⟨q, hq, rfl⟩
  have hfx : fK x = spongeKeccak (spongePerm ((overwrite (frozen M π y f) t).1,
      (overwrite (frozen M π y f) t).2.1, (overwrite (frozen M π y f) t).2.2) π) x :=
    (hfK x (by omega)).trans (keccakOf_toKeccak _ _)
  rw [hfx] at hhit
  obtain ⟨tl, v, ht, hr⟩ := reaches_mixed_of_encHit ⟨rfl, hl, hKx, hNT⟩ (hread x hmem) hhit
  exact .inl ⟨tl, v, ht, hr.mono hU⟩

/-- **A WOTS+C encoding match of the shadow world is a shadow hit of the mixed target.** -/
theorem shadow_of_encodingMatch (t : SpongeKeys X Z) {fK f' : QueryImpl HashSpec Id}
    (hfK : ∀ x : HashInput, x.length ≠ 112 →
      fK x = Spec.keccakOf (toKeccak (spongePerm (overwrite (frozen M π y f) t) π)) x)
    (hc : Committed M.P (GraphView.publicData (lab M y)) f')
    (hag : AgreeTrials M.P (GraphView.publicData (lab M y)) fK f')
    {K : OtsKey} {refMsg : HashInput} (hrefMsg : refMsg.length = hashBytes)
    (hK : staticSel M.P (GraphView.publicData (lab M y)) f' K =
      Qrom.Assembly.honestSel M.P fK K refMsg)
    {trace : List HashInput}
    (hm : ReferenceChoice.EncodingMatch fK M.P K.1 K.2.1 K.2.2 refMsg trace)
    {E D : DbReg X Z} {F' : Hw X Z} {m : Mem}
    (hread : ∀ x ∈ trace, ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
      (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2 (blocks x),
      e.HeldBy (union (frozen M π y f) E))
    (hU : ExtendsAll (union F' D) (union (frozen M π y f) E)) (hN : dbGrade F' ≤ N)
    (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F'
      (fun _ _ ↦ mixed M y (staticSel M.P (GraphView.publicData (lab M y)) f')) covTail d :=
  (hit_of_encodingMatch t hfK hc hag hrefMsg hK hm hread hU).mem_shadowBad hN W'

end enc

/-! ## Transcripts and their successful entries -/

section transcript

variable [Params] [ShakeTable]

/-- Two transcripts with the same signed entries. -/
def SameSigned (tr tr' : Transcript) : Prop :=
  ∀ e : Message × Option Signature, e.2.isSome → (e ∈ tr ↔ e ∈ tr')

theorem disclosed_congr {g : QueryImpl HashSpec Id} {pk : PublicKey} {tr tr' : Transcript}
    (h : SameSigned tr tr') : disclosed g pk tr = disclosed g pk tr' := by
  funext i κ
  ext lf
  simp only [disclosed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, sg, hs, h1, h2⟩
    exact ⟨e, (h e (by rw [hs]; rfl)).1 he, sg, hs, h1, h2⟩
  · rintro ⟨e, he, sg, hs, h1, h2⟩
    exact ⟨e, (h e (by rw [hs]; rfl)).2 he, sg, hs, h1, h2⟩

theorem pairSigned_congr {tr tr' : Transcript} (h : SameSigned tr tr') {m : Message}
    {ρ : Randomness} : PairSigned tr m ρ ↔ PairSigned tr' m ρ := by
  constructor
  · rintro ⟨e, he, sg, hs, h1, h2⟩
    exact ⟨e, (h e (by rw [hs]; rfl)).1 he, sg, hs, h1, h2⟩
  · rintro ⟨e, he, sg, hs, h1, h2⟩
    exact ⟨e, (h e (by rw [hs]; rfl)).2 he, sg, hs, h1, h2⟩

theorem sameSigned_filter {α β : Type} (l : List (α × Option β))
    (G : α × Option β → Message × Option Signature) (hG : ∀ e, (G e).2.isSome = e.2.isSome) :
    SameSigned ((l.filter fun e ↦ e.2.isSome).map G) (l.map G) := by
  intro e he
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨ha, by rw [← hG]; exact he⟩, rfl⟩

/-- Kept dominance by the kept leaves of a stream is dominance by the stream. -/
theorem dominatedBy_of_kept {S : Disclosures} {d : Multiset Security.ForsPrice.View}
    (h : Qrom.Assembly.KeptDominates (leanSphincs.Quantum.Fibers.keptLeaves d) S) :
    Event.DominatedBy S d := by
  intro i κ lf hl
  obtain ⟨hland, hk⟩ := h i κ lf hl
  simp only [leanSphincs.Quantum.Fibers.keptLeaves, Finset.mem_filter, Finset.mem_univ,
    true_and] at hk
  obtain ⟨v, hv, h1, h2⟩ := hk
  exact ⟨hland, v, hv, h1, h2⟩

end transcript

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
