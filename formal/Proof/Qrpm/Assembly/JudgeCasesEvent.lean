module

public import Proof.Qrpm.Assembly.JudgeCases
public import Proof.Qrpm.Assembly.EventVerify
public import Proof.Qrom.Assembly.EventBridge
public import Proof.Qrom.Assembly.WinHit

@[expose] public section

/-!
# C1's four classes in the shadow world

At the functions `overwrite (frozen M π y f) t` of the shadow world, C1's `Event` of the private
Keccak-256 `shadowFn` (any bases `R`) splits into four classes (`Qrom.Assembly.event_classes`) at
the coordinates' labels `lab M y`. With the reads of every input of the verifier's trace held in
the shadow union `union (frozen M π y f) E` (extended by the shadow event's register over the live
databases) and in a physical union `union W Ep` (`W ⊆ frozen`, no contact):

* **structural** (`TraceShaped`: the trace's tweaked inputs carry their position's payload length):
  a shadow hit, or `SurrogateHit` at a boundary address;
* **hidden chain predecessor**: impossible when `W` misses a frozen row of each hidden chain
  position (`RowsMissing`);
* **fresh canonical**: a coverage shadow hit (the pair outside the visited pairs, the disclosures
  dominated by `d`), or an unrevealed FORS secret query, impossible when `W` misses a row of each
  unrevealed FORS leaf;
* **encoding match**: returned as is.

`event_hit` is the deterministic case analysis, with a positive shadow hit (`ShadowHit`);
`event_shadow` puts the hit in the shadow event.
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  leanSphincs.Security.Graph Concrete Completeness SignatureWitness GraphCorrectness
  TargetAssignment HiddenBridge
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths GraphTarget GraphLabels GraphSurrogate Shadow Core

variable [Params]

/-- Every tweaked input of the trace carries its position's payload length. -/
def TraceShaped (P : PublicParameter) (trace : List HashInput) : Prop :=
  ∀ x ∈ trace, ∀ (s : Position) (pl : HashInput), pl.length ≠ 2 * hashBytes + 38 →
    x = tweakableHashInput P s.domain pl → pl.length = 20 * slotCount s

/-- **A structural target of the reference table** is the label of an active position at a
non-canonical input, or a boundary value. -/
theorem decode_targets {P : PublicParameter}
    {ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest} {fts : ForsSecrets}
    {act : Position → Prop} {bd : Position → Option Digest} {labels : CanonicalGraphLabels}
    {x : HashInput} {v : Digest}
    (h : v ∈ targets P (referenceTable P ots fts act bd labels) x) :
    ∃ s pl, pl.length ≠ 2 * hashBytes + 38 ∧ x = tweakableHashInput P s.domain pl ∧
      ((act s ∧ x ≠ canonicalGraphInput P ots fts s labels ∧ v = truncateHash (labels s)) ∨
        (¬act s ∧ bd s = some v)) := by
  classical
  unfold targets at h
  rcases hp : parseFields P x with _ | fields
  · rw [hp] at h
    exact absurd h (Finset.notMem_empty _)
  obtain ⟨pl, hlen, hx⟩ := (parseFields_some_iff _ _ _).1 hp
  rw [hp] at h
  dsimp only at h
  rcases hpos : positionAt fields with _ | s
  · simp only [referenceTable, hpos] at h
    exact absurd h (Finset.notMem_empty _)
  obtain rfl := (positionAt_some_iff _ _).1 hpos
  have hx' : x = tweakableHashInput P s.domain pl := hx
  refine ⟨s, pl, hlen, hx', ?_⟩
  by_cases ha : act s
  · rw [referenceTable_active P ots fts act bd labels s ha] at h
    dsimp only at h
    split_ifs at h with hc
    · exact absurd h (Finset.notMem_empty _)
    · exact .inl ⟨ha, fun e ↦ hc (congrArg some e.symm), Finset.mem_singleton.1 h⟩
  · right
    refine ⟨ha, ?_⟩
    rcases hb : bd s with _ | w
    · simp only [referenceTable, hpos, ha, hb, ite_false, Option.map_none] at h
      exact absurd h (Finset.notMem_empty _)
    · rw [referenceTable_boundary P ots fts act bd labels s ha w hb] at h
      simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at h
      rw [h]

/-- The private Keccak-256 of the shadow world at bases `R`. -/
noncomputable abbrev shadowFn (M : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)
    (t : SpongeKeys X Z) (R : Private.Bases) : QueryImpl HashSpec Id :=
  StaticWave.Wots.keccakTable
    (Private.withBases (publicH (toKeccak (spongePerm (overwrite (frozen M π y f) t) π))) R)

variable [ShakeTable] {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey}
  {Mem : Type} {N : ℕ}
  {structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **C1's event in the shadow world, case by case**, with a positive shadow hit. -/
theorem event_hit (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    (R : Private.Bases) (seed : MasterSeed) (hP : M.P = Qrom.Graph.parT ShakeTable.fn seed)
    (hots : M.ots = Qrom.Graph.otsT ShakeTable.fn seed)
    (hfts : M.fts = Qrom.Graph.ftsT ShakeTable.fn seed) {pk : PublicKey}
    (hpk : pk.parameter = Qrom.Graph.parT ShakeTable.fn seed)
    (hcons : Consistent (shadowFn M π y f t R) pk.parameter seed (lab M y))
    (hbound : BoundaryCorrect pk.parameter seed (lab M y))
    {transcript : Transcript} {msg : Message} {sg : Signature}
    (hev : QuantumClassification.Event (shadowFn M π y f t R) pk seed transcript msg sg)
    {W Ep E D : DbReg X Z} {F' : Hw X Z} {m : Mem} (hs : Sub W (frozen M π y f))
    (hc : NoContact (frozen M π y f) W Ep) (hU : ExtendsAll (union F' D) (union (frozen M π y f) E))
    (hst : ∀ t v, graphTgt M y t = some v → structTgt F' m t = some v)
    {visited : Message → Randomness → Prop}
    (hcov : ∀ tl, Event.pairTail pk.parameter pk.root visited tl = true →
      covTail F' m tl = true)
    (hshape : TraceShaped pk.parameter (trace (shadowFn M π y f t R) pk msg sg))
    (hreadF : ∀ x ∈ trace (shadowFn M π y f t R) pk msg sg,
      ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1 (overwrite (frozen M π y f) t).2.1
        (overwrite (frozen M π y f) t).2.2 (blocks x),
        e.HeldBy (union (frozen M π y f) E))
    (hreadW : ∀ x ∈ trace (shadowFn M π y f t R) pk msg sg,
      ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1 (overwrite (frozen M π y f) t).2.1
        (overwrite (frozen M π y f) t).2.2 (blocks x), e.HeldBy (union W Ep))
    (hdom : Event.DominatedBy (disclosed (shadowFn M π y f t R) pk transcript) d)
    (hexempt : visited msg sg.randomness →
      Landed (blockIndex (shadowFn M π y f t R
        (messageDigestInput pk.parameter pk.root msg sg.randomness))) →
      PairSigned transcript msg sg.randomness)
    (hmissC : Landed (index (shadowFn M π y f t R) pk msg sg) → ∀ (lay : Layer) (chain : ChainIndex)
      (step : ChainStep),
      step.val < (chosenWord (shadowFn M π y f t R) pk.parameter seed
        (index (shadowFn M π y f t R) pk msg sg) lay chain).val →
      RowsMissing M π y f W (.chain lay (keyTree (index (shadowFn M π y f t R) pk msg sg) lay)
        (keyLeaf (index (shadowFn M π y f t R) pk msg sg) lay) chain step))
    (hmissF : ∀ i κ l, l ∉ disclosed (shadowFn M π y f t R) pk transcript i κ →
      RowsMissing M π y f W (.fleaf i κ l)) :
    ShadowHit π F' structTgt covTail d D m ∨
      SurrogateHit M (Qrom.Graph.surT ShakeTable.fn seed) y ∨
      (Landed (index (shadowFn M π y f t R) pk msg sg) ∧ ∃ lay : Layer,
        ReferenceChoice.EncodingMatch (shadowFn M π y f t R) pk.parameter lay
          (keyTree (index (shadowFn M π y f t R) pk msg sg) lay)
          (keyLeaf (index (shadowFn M π y f t R) pk msg sg) lay)
          (canonicalMessage (shadowFn M π y f t R) pk.parameter seed
            (index (shadowFn M π y f t R) pk msg sg) lay)
          (trace (shadowFn M π y f t R) pk msg sg)) := by
  set fK := shadowFn M π y f t R with hfK
  have hcan : ∀ s, canonicalGraphInput pk.parameter (otsSecrets fK pk.parameter seed)
      (ftsSecrets fK pk.parameter seed) s (lab M y) =
        canonicalGraphInput M.P M.ots M.fts s (lab M y) := fun s ↦ by
    rw [hpk, Qrom.Graph.otsSecrets_eq, Qrom.Graph.ftsSecrets_eq, hP, hots, hfts]
  rcases Qrom.Assembly.event_classes fK pk seed (lab M y) hcons hbound transcript msg sg hev with
    ⟨x, hx, hmem⟩ | henc | ⟨hland, lay, hhid⟩ | hfresh
  · -- structural
    obtain ⟨s, pl, hlen, rfl, hcase⟩ := decode_targets hmem
    have hfit := Qrom.Assembly.fit_of_mem_trace fK pk msg sg hx
    have hpl := hshape _ hx s pl hlen rfl
    have hk : fK (tweakableHashInput pk.parameter s.domain pl) =
        Spec.keccakOf (toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
          (tweakableHashInput pk.parameter s.domain pl) :=
      keccakTable_withBases_eq _ R _ hfit.2
    rcases hcase with ⟨-, hne, hv⟩ | ⟨-, hb⟩
    · rw [hk] at hv
      rcases hit_of_graphHit (covTail := covTail) (d := d) hf t hU hst hpl (hreadF _ hx) hv
        with h | ⟨e, -⟩
      · exact .inl h
      · exact absurd (e.trans (hcan s).symm) hne
    · have hv := hbound s _ hb
      rw [hk] at hv
      rcases hit_of_graphHit (covTail := covTail) (d := d) hf t hU hst hpl (hreadF _ hx) hv.symm
        with h | ⟨-, e⟩
      · exact .inl h
      · refine .inr (.inl ⟨s, fun hn ↦ ?_, e⟩)
        have hb' : PrunedGraph.boundary (Qrom.Graph.surT ShakeTable.fn seed) s =
            some (truncateHash (fK (tweakableHashInput pk.parameter s.domain pl))) := by
          unfold Qrom.Graph.surT
          rw [← hpk]
          exact hb
        rw [hn] at hb'
        cases hb'
  · exact .inr (.inr henc)
  · -- hidden chain predecessor
    obtain ⟨chain, step, hstep, hmem⟩ := hhid
    have hactive : PrunedGraph.KeyActive lay (keyTree (index fK pk msg sg) lay)
        (keyLeaf (index fK pk msg sg) lay) := ⟨_, hland, rfl, rfl⟩
    have e := chain_input fK pk.parameter seed (lab M y) hcons lay _ _ hactive chain step
    have hmem' : canonicalGraphInput M.P M.ots M.fts
        (.chain lay (keyTree (index fK pk msg sg) lay) (keyLeaf (index fK pk msg sg) lay) chain step)
        (lab M y) ∈ trace fK pk msg sg := by
      rw [← hcan, e]
      exact hmem
    exact (false_of_rowsMissing hf t hs hc (hmissC hland lay chain step hstep)
      (hreadW _ hmem')).elim
  · obtain ⟨-, hsigned, hdig, hcov' | ⟨i, κ, l, hl, hxl⟩⟩ := hfresh
    · -- covered fresh pair
      set x := messageDigestInput pk.parameter pk.root msg sg.randomness with hxdef
      have hlen : x.length = 3 * hashBytes + 60 :=
        Security.messageDigestInput_length' pk.parameter pk.root msg sg.randomness
      have h20 := hashBytes_eq
      have hk : fK x = Spec.keccakOf (toKeccak (spongePerm (overwrite (frozen M π y f) t) π)) x :=
        keccakTable_withBases_eq _ R _ (by omega)
      have hv1 : leanSphincs.Quantum.Fibers.rateView
          (spongeHash (spongePerm (overwrite (frozen M π y f) t) π) (blocks x)) =
          leanSphincs.Quantum.Fibers.outputView (fK x) := by
        rw [hk, keccakOf_toKeccak]
        rfl
      have hv2 : leanSphincs.Quantum.Fibers.outputView (fK x) =
          fullDigestView (verificationDigest fK pk msg sg) := by
        rw [Qrom.Assembly.verificationDigest_eq]
        rfl
      have hland := Event.landed_coverAll_of_covered hdom (hv2 ▸ hcov')
      rw [← hv1] at hland
      have hkept : ∀ r, leanSphincs.Quantum.Fibers.rateKept r =
          leanSphincs.Lifetime.localFullView (leanSphincs.Quantum.Fibers.rateView r) := fun _ ↦ rfl
      rw [← hkept] at hland
      have hnv : ¬visited msg sg.randomness := fun hv ↦
        hsigned (hexempt hv (by rw [← leanSphincs.Quantum.Fibers.outputView_fst, ← hv1]; exact hland.1))
      exact .inl (hit_of_cover (structTgt := structTgt) (overwrite (frozen M π y f) t) hU
        (length_blocks_hmsg _ _ _ _) (hcov _ (Event.pairTail_of_not_signed hnv)) (hreadF x hdig)
        hland)
    · -- unrevealed FORS secret
      have e := fleaf_input fK pk.parameter seed (lab M y) i κ l
      have hmem' : canonicalGraphInput M.P M.ots M.fts (.fleaf i κ l) (lab M y) ∈
          trace fK pk msg sg := by
        rw [← hcan, e]
        exact hxl
      exact (false_of_rowsMissing hf t hs hc (hmissF i κ l hl) (hreadW _ hmem')).elim

/-- **C1's event in the shadow world, case by case.** -/
theorem event_shadow (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    (R : Private.Bases) (seed : MasterSeed) (hP : M.P = Qrom.Graph.parT ShakeTable.fn seed)
    (hots : M.ots = Qrom.Graph.otsT ShakeTable.fn seed)
    (hfts : M.fts = Qrom.Graph.ftsT ShakeTable.fn seed) {pk : PublicKey}
    (hpk : pk.parameter = Qrom.Graph.parT ShakeTable.fn seed)
    (hcons : Consistent (shadowFn M π y f t R) pk.parameter seed (lab M y))
    (hbound : BoundaryCorrect pk.parameter seed (lab M y))
    {transcript : Transcript} {msg : Message} {sg : Signature}
    (hev : QuantumClassification.Event (shadowFn M π y f t R) pk seed transcript msg sg)
    {W Ep E D : DbReg X Z} {F' : Hw X Z} {m : Mem} (hs : Sub W (frozen M π y f))
    (hc : NoContact (frozen M π y f) W Ep) (hU : ExtendsAll (union F' D) (union (frozen M π y f) E))
    (hN : dbGrade F' ≤ N)
    (hst : ∀ t v, graphTgt M y t = some v → structTgt F' m t = some v)
    {visited : Message → Randomness → Prop}
    (hcov : ∀ tl, Event.pairTail pk.parameter pk.root visited tl = true →
      covTail F' m tl = true)
    (hshape : TraceShaped pk.parameter (trace (shadowFn M π y f t R) pk msg sg))
    (hreadF : ∀ x ∈ trace (shadowFn M π y f t R) pk msg sg,
      ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1 (overwrite (frozen M π y f) t).2.1
        (overwrite (frozen M π y f) t).2.2 (blocks x),
        e.HeldBy (union (frozen M π y f) E))
    (hreadW : ∀ x ∈ trace (shadowFn M π y f t R) pk msg sg,
      ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1 (overwrite (frozen M π y f) t).2.1
        (overwrite (frozen M π y f) t).2.2 (blocks x), e.HeldBy (union W Ep))
    (hdom : Event.DominatedBy (disclosed (shadowFn M π y f t R) pk transcript) d)
    (hexempt : visited msg sg.randomness →
      Landed (blockIndex (shadowFn M π y f t R
        (messageDigestInput pk.parameter pk.root msg sg.randomness))) →
      PairSigned transcript msg sg.randomness)
    (hmissC : Landed (index (shadowFn M π y f t R) pk msg sg) → ∀ (lay : Layer) (chain : ChainIndex)
      (step : ChainStep),
      step.val < (chosenWord (shadowFn M π y f t R) pk.parameter seed
        (index (shadowFn M π y f t R) pk msg sg) lay chain).val →
      RowsMissing M π y f W (.chain lay (keyTree (index (shadowFn M π y f t R) pk msg sg) lay)
        (keyLeaf (index (shadowFn M π y f t R) pk msg sg) lay) chain step))
    (hmissF : ∀ i κ l, l ∉ disclosed (shadowFn M π y f t R) pk transcript i κ →
      RowsMissing M π y f W (.fleaf i κ l))
    (W' : Hw X Z) :
    (D, W', m) ∈ shadowBad π N F' structTgt covTail d ∨
      SurrogateHit M (Qrom.Graph.surT ShakeTable.fn seed) y ∨
      (Landed (index (shadowFn M π y f t R) pk msg sg) ∧ ∃ lay : Layer,
        ReferenceChoice.EncodingMatch (shadowFn M π y f t R) pk.parameter lay
          (keyTree (index (shadowFn M π y f t R) pk msg sg) lay)
          (keyLeaf (index (shadowFn M π y f t R) pk msg sg) lay)
          (canonicalMessage (shadowFn M π y f t R) pk.parameter seed
            (index (shadowFn M π y f t R) pk msg sg) lay)
          (trace (shadowFn M π y f t R) pk msg sg)) :=
  (event_hit hf t R seed hP hots hfts hpk hcons hbound hev hs hc hU hst hcov hshape hreadF hreadW
    hdom hexempt hmissC hmissF).imp_left fun h ↦ h.mem_shadowBad hN W'

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
