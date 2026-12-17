module

public import Proof.Qrom.Assembly.UnsignedEvent
public import Proof.Qrom.Assembly.WinHit

@[expose] public section

/-! # The win-to-register step with no unrecorded selection match

`WinHit.mem_badE_of_classes` left one non-target case, `UnrecordedMatch`: an encoding match at a
landed key whose honest selection exists but is not recorded. With the selection-free classes
(`win_classesR`) that case is replaced by a precise nondisclosure hit that never mentions the honest
selection (`mem_badE_of_classesR`):

* **`HiddenTopHeld`**: at a landed key of the forgery whose selection memory is empty, the register
  holds the chain input of an honest chain value strictly below the top `w - 1`: one of the values
  at steps `0, …, 14`, the secret chain start included.

Under the memory of the signed keys (`signedSel`) such a key is on the path of no signature of the
transcript (`unsigned_of_topHeld`), so none of these values was ever disclosed.

`win_mem_badE_reach_wired`: every win of the private game at runtime 1 whose verifier trace is held in
the register is in `BadE`, or a held hidden chain value below the top at an unrecorded landed key, a
held hidden predecessor below the chosen word, or a held unrevealed FORS secret.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open Spec QuantumBridge _root_.Quantum.Qrom leanSphincs.Quantum.Codec leanSphincs.Quantum.Fibers
  leanSphincs.Security leanSphincs.Security.QuantumClassification Concrete Completeness
  SignatureWitness GraphCorrectness TargetAssignment HiddenBridge Graph

section generic

variable [Params] [ShakeTable] (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
  (message : Message) (signature : Signature)

/-- **A held hidden chain value below the top at an unrecorded key**: at a landed key of the
forgery whose selection memory is empty, the register holds the chain input of an honest chain
value at a step below `w - 1`. -/
def HiddenTopHeld (sel : SelMem) {M : Type} (s : RomReg Address DigestResponse M) : Prop :=
  Landed (index f pk message signature) ∧ ∃ lay : Layer,
    sel (keyAt (index f pk message signature) lay) = none ∧
    (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
      (keyLeaf (index f pk message signature) lay)
      (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome ∧
    ∃ (i : ChainIndex) (step : ChainStep), step.val < chainLength - 1 ∧
      HeldIn s (tweakableHashInput pk.parameter
        (.chain lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) i step)
        (bytesLE hashBytes (Chain.honestChain f pk.parameter lay
          (keyTree (index f pk message signature) lay) (keyLeaf (index f pk message signature) lay) i
          (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
            (keyLeaf (index f pk message signature) lay) seed i) step.val)))

/-- **Under the memory of the signed keys the key is unsigned**: no signature of the transcript has
it on its path. -/
theorem unsigned_of_topHeld (transcript : Transcript) {M : Type}
    {s : RomReg Address DigestResponse M}
    (h : HiddenTopHeld f pk seed message signature (signedSel f pk seed transcript) s) :
    ∃ lay : Layer, ¬∃ entry ∈ transcript, ∃ sig, entry.2 = some sig ∧
        ∃ lay', keyAt (index f pk entry.1 sig) lay' = keyAt (index f pk message signature) lay := by
  obtain ⟨-, lay, hnone, hsome, -⟩ := h
  refine ⟨lay, fun hs ↦ ?_⟩
  unfold signedSel at hnone
  simp only [hs, ↓reduceIte, honestSel, Option.map_eq_none_iff] at hnone
  change (ReferenceChoice.selection f pk.parameter lay (keyTree (index f pk message signature) lay)
    (keyLeaf (index f pk message signature) lay)
    (canonicalMessage f pk.parameter seed (index f pk message signature) lay)) = none at hnone
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

variable (transcript : Transcript) (H : Address → DigestResponse)
  (v : Act → DigestResponse) (S : KeptDisclosures) {M : Type} (ex : M → Address → Prop)
  (Sr : Type)

/-- **The win-to-register step with the selection-free classes.** -/
theorem mem_badE_of_classesR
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
          (trace f pk message signature) ∧
        Wots.HiddenPredecessor f pk.parameter lay (keyTree (index f pk message signature) lay)
          (keyLeaf (index f pk message signature) lay) topWord
          (Completeness.otsSecret f pk.parameter lay (keyTree (index f pk message signature) lay)
            (keyLeaf (index f pk message signature) lay) seed)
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
      HiddenTopHeld f pk seed message signature s.2.2.2.2 s ∨
      HiddenPredHeld f pk seed message signature s ∨
      HiddenForsHeld f pk seed (disclosed f pk transcript) s := by
  have held : ∀ x ∈ trace f pk message signature, HeldIn s x := fun x hx ↦ by
    rw [HeldIn, hheld x hx]
    rfl
  rcases hcls with ⟨x, hx, hmem⟩ | ⟨hland, lay, hmatch, i, step, hstep, hx⟩ |
      ⟨hland, lay, i, step, hstep, hx⟩ | hfresh
  · exact Or.inl ⟨address x, H (address x), hheld x hx, Or.inl (Or.inl hmem)⟩
  · let K := keyAt (index f pk message signature) lay
    have hK : s.2.2.2.2 K = honestSel pk.parameter f K
        (canonicalMessage f pk.parameter seed (index f pk message signature) lay) ∨
        (s.2.2.2.2 K = none ∧ (ReferenceChoice.selection f pk.parameter lay
          (keyTree (index f pk message signature) lay) (keyLeaf (index f pk message signature) lay)
          (canonicalMessage f pk.parameter seed (index f pk message signature) lay)).isSome) := by
      rcases hsel K with hn | hs
      · cases hsel' : ReferenceChoice.selection f pk.parameter lay
            (keyTree (index f pk message signature) lay) (keyLeaf (index f pk message signature) lay)
            (canonicalMessage f pk.parameter seed (index f pk message signature) lay) with
        | none =>
          refine Or.inl ?_
          rw [hn, honestSel]
          exact (congrArg (Option.map _) hsel').symm
        | some pair => exact Or.inr ⟨hn, rfl⟩
      · exact Or.inl hs
    rcases hK with hK | ⟨hnone, hsome⟩
    · obtain ⟨x, hx, hmem⟩ := encTgt_of_match pk.parameter f H hf s.2.2.2.2 K _
        (Quantum.Selection.keyMessageValue_length f pk.parameter seed K) hK _ hmatch
      exact Or.inl ⟨address x, H (address x), hheld x hx, Or.inl (Or.inr hmem)⟩
    · exact Or.inr (Or.inl ⟨hland, lay, hnone, hsome, i, step, hstep, held _ hx⟩)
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

/-- **The win-to-register step of the private game at runtime 1, with no unrecorded selection
match.** A win of `Private.detached` at `wired p P T v H` whose verifier trace is held in `s`, under a
sound selection memory and an exemption memory of signed pairs, is in `BadE` at the kept disclosures
of the log, or a held hidden chain value below the top at an unrecorded landed key, a held hidden
predecessor below the chosen word, or a held unrevealed FORS secret. -/
theorem win_mem_badE_reach_wired (p : Profile) (H : Digests) (P : Private.Word) (T : Private.Table)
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
      HiddenTopHeld f pk seed m σ s.2.2.2.2 s ∨
      HiddenPredHeld f pk seed m σ s ∨
      HiddenForsHeld f pk seed (disclosed f pk tr) s := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨shakeFn p P T⟩
  intro G f pk seed m σ tr s hheld hsel hex
  have hdom : KeptDominates (keptOf (disclosed f pk tr)) (disclosed f pk tr) :=
    keptDominates_keptOf fun i κ l hl ↦
      landed_of_mem_disclosed f _ tr (realizable_typedLog p f P T o.2) hl
  exact mem_badE_of_classesR f pk seed m σ tr G v _ (fun ex z ↦ z ∈ ex) Sr
    (fun x _ hx ↦ keccakFn_of_ne G R hx) s hheld hsel
    (fun _ _ hfresh ↦ not_mem_of_exemptSigned hex hfresh) hdom
    (win_classesR_wired p H P T R v o hlog hw)

end leanSphincs.QuantumGame.Qrom.Assembly
