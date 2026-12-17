module

public import Proof.Qrpm.Multi.Owner

@[expose] public section

/-!
# Owned hits of the selected user's verifier

The scalar case analysis of a held judge acceptance (`JudgeCases.event_hit`, `judge_hit`,
`hit_of_encodingMatch`) produces a positive shadow hit whose tail is hidden behind an
existential. In the joint event of `n` users a structural target counts only at a tail **owned**
by the user's actual parameter (`ownMixed`, `strAt`): a slot alone identifies a position, not a
key. Here the same deterministic classification is rerun at the hit construction, attaching the
verified public field to each constructed tweakable input and encoding opening:

* `reaches_graphTgt_own`: the tail of a structural verifier hit under the parameter `P` is owned
  by `P` (its first block opens the tweakable input);
* `hit_of_graphHit_own`, `event_hit_own`, `judge_hit_own`: the scalar results with the structural
  target required to contain the graph targets **only at tails owned by the verified parameter**;
* `reaches_ownMixed_of_encHit`, `hit_of_encodingMatch_own`: an encoding hit is a hit of the
  owner-filtered mixed target (`ownMixed`), the opening owned by its parameter.

The surrogate case, the hidden chain predecessors, the unrevealed FORS leaves and the coverage case
are those of the scalar proof.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  leanSphincs.Security.Graph Concrete Completeness SignatureWitness GraphCorrectness
  TargetAssignment HiddenBridge
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Paths
  leanSphincs.QuantumGame.Qrpm.GraphTarget leanSphincs.QuantumGame.Qrpm.GraphLabels
  leanSphincs.QuantumGame.Qrpm.GraphSurrogate leanSphincs.QuantumGame.Qrpm.Shadow
  leanSphincs.QuantumGame.Qrpm.Core leanSphincs.QuantumGame.Qrpm.MixedTarget
  leanSphincs.QuantumGame.Qrpm.FixedTrial leanSphincs.QuantumGame.Qrpm.JudgeCases
  Qrom.Assembly.Commit leanSphincs.Quantum.Selection
open OracleSpec Spec

section graph

variable [Params] {M : Mat}

/-- **The absorbed tail of a tweakable input is owned by its parameter.** -/
theorem owns_absorbTail_tweak (φ : Equiv.Perm (X × Z)) (P : PublicParameter) (dom : HashDomain)
    (pl : HashInput) : Owns P (absorbTail φ (blocks (tweakableHashInput P dom pl))) :=
  (owns_blocks_tweak P dom pl).of_head (head?_absorbTail _ _)

/-- **A structural verifier hit is an owned tail reaching its target**: `reaches_graphTgt`, the
tail owned by the parameter of the input. -/
theorem reaches_graphTgt_own {π : Equiv.Perm (X × Z)} {h : Z → X} {k k' : X → Z} {y : Round → X}
    (hT : (table M π k k').tab h = y) {U : Dbs X Z} {P : PublicParameter} {s : Position}
    {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hne : blocks (tweakableHashInput P s.domain pl) ≠ bl M y s)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks (tweakableHashInput P s.domain pl)), e.HeldBy U)
    (hhit : truncateHash (spongeKeccak (spongePerm (h, k, k') π)
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    ∃ t v, Owns P t ∧ graphTgt M y t = some v ∧ Reaches π U truncate160 t v := by
  set x := tweakableHashInput P s.domain pl
  have hlen : (blocks x).length = nBlk s := by
    rw [length_blocks, length_tweak, hpl]
    rfl
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [hlen]; exact nBlk_pos s)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil hnil
  refine ⟨absorbTail (spongePerm (h, k, k') π) (blocks x), tgt160 (lab M y s),
    owns_absorbTail_tweak _ P s.domain pl, graphTgt_eq_some_iff.2 ⟨s, ?_, ?_, ?_, rfl⟩, ?_⟩
  · refine slotOf_eq_some (b := c) ?_ ⟨P, pl, hpl, by rw [hcl]; rfl⟩
    rw [head?_absorbTail, hcl]
    rfl
  · rw [length_absorbTail, hlen]
  · rw [← absorbTail_bl M hT s]
    exact fun e ↦ hne (absorbTail_injective _ e)
  · have r := reaches_of_agrees π h k k' (out := truncate160) hnil hag (hh hnil)
    rwa [truncate160_eq_tgt160 (x := spongeHash (spongePerm (h, k, k') π) (blocks x)) hhit] at r

variable {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey} {Mem : Type}
  {structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **A structural hit read in the shadow union is an owned shadow hit** of the overlay, or the
canonical input meeting its label at the last coordinate: `hit_of_graphHit` with the structural
target containing the graph targets only at tails owned by the input's parameter `P`. -/
theorem hit_of_graphHit_own (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
    {F' : Hw X Z} {E D : DbReg X Z} (hU : ExtendsAll (union F' D) (union (frozen M π y f) E))
    {m : Mem} {P : PublicParameter}
    (hst : ∀ t v, Owns P t → graphTgt M y t = some v → structTgt F' m t = some v)
    {s : Position} {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)),
      e.HeldBy (union (frozen M π y f) E))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    ShadowHit π F' structTgt covTail d D m ∨
      (tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y) ∧
        truncate160 (y (lastR s)) = tgt160 (lab M y s)) := by
  rw [keccakOf_toKeccak] at hhit
  by_cases hc : tweakableHashInput P s.domain pl = canonicalGraphInput M.P M.ots M.fts s (lab M y)
  · refine .inr ⟨hc, ?_⟩
    rw [hc] at hhit
    have e := spongeHash_bl M π (overwrite (frozen M π y f) t).2.1
      (overwrite (frozen M π y f) t).2.2 (overwrite (frozen M π y f) t).1 s
    rw [GraphLabels.tab_overwrite M π y hf t] at e
    exact truncate160_eq_tgt160 (x := y (lastR s)) (by rw [← e]; exact hhit)
  · left
    obtain ⟨tl, v, ho, ht, hr⟩ := reaches_graphTgt_own (GraphLabels.tab_overwrite M π y hf t) hpl
      (blocks_ne_bl hpl hc) hread hhit
    exact .inl ⟨tl, v, hst _ _ ho ht, hr.mono hU⟩

end graph

section event

variable [Params] [ShakeTable] {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey}
  {Mem : Type}
  {structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **C1's event in the shadow world, case by case**, with a positive shadow hit whose structural
tail is owned by the verified parameter: the structural target need only contain the graph targets
of the tails `pk.parameter` owns. -/
theorem event_hit_own (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z)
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
    (hst : ∀ t v, Owns pk.parameter t → graphTgt M y t = some v → structTgt F' m t = some v)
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
      rcases hit_of_graphHit_own (covTail := covTail) (d := d) hf t hU hst hpl (hreadF _ hx) hv
        with h | ⟨e, -⟩
      · exact .inl h
      · exact absurd (e.trans (hcan s).symm) hne
    · have hv := hbound s _ hb
      rw [hk] at hv
      rcases hit_of_graphHit_own (covTail := covTail) (d := d) hf t hU hst hpl (hreadF _ hx) hv.symm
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

end event

section judge

/-- **A held judge acceptance in the shadow world**, case by case: the trace's reads are held in
the shadow union, and there is a positive shadow hit (`ShadowHit`) on a tail owned by the key's parameter, the surrogate coordinate event,
or a WOTS+C encoding match. -/
theorem judge_hit_own (π : Equiv.Perm (X × Z)) (p : Profile) (P : Private.Word)
    (T : Private.Table) (y : @Round p.params → X) {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p P T) π y f))
    {W₀ W A D D₀ : DbReg X Z} {L : QueryLog (spongeOSpec X Z)} (R : Private.Bases) {o : Output} :
    letI := p.params
    letI : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
    let M := material p P T
    let Fz := frozen M π y f
    let t := (DbReg.toDbs D₀).fill
    let fK := shadowFn M π y f t R
    let pk := (fixedKeys fK (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed).1
    let msg := decMessage o.1.1
    let sg := decSignature p o.1.2
    let tr := o.2.map fun e ↦ (decMessage e.1, e.2.map (decSignature p))
    let idx := index fK pk msg sg
    ∀ {Mem : Type}
      {structTgt : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Option (Bits 160)}
      {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
      {d : Multiset Security.ForsPrice.View} {F' : Hw X Z} {m : Mem}
      {visited : Message → Randomness → Prop} {Wp Ep : DbReg X Z},
    Sub W Fz → Sub W₀ Fz → NoContact Fz W D → Sub A D₀ →
    DbReg.Agrees L (hwView W₀ D₀) → DbReg.Agrees L (hwView W D) →
    (∀ V : DbReg X Z, DbReg.Agrees L V →
      Judge.heldEval π V (verifyProg P T (GraphRuntime.Staged.Pruning.judgeKey p P y) o.1) =
        some true) →
    fresh o →
    Private.LogFits
      (Private.detached p (publicH (toKeccak (spongePerm (overwrite Fz t) π))) P T R).sign o.2 →
    ExtendsAll (union F' D) (union Fz (hwView A D)) →
    (∀ t v, Owns M.P t → graphTgt M y t = some v → structTgt F' m t = some v) →
    (∀ tl, Event.pairTail pk.parameter pk.root visited tl = true → covTail F' m tl = true) →
    TraceShaped pk.parameter (trace fK pk msg sg) →
    Event.DominatedBy (disclosed fK pk tr) d →
    (visited msg sg.randomness →
      Landed (blockIndex (fK (messageDigestInput pk.parameter pk.root msg sg.randomness))) →
      PairSigned tr msg sg.randomness) →
    Sub Wp Fz → NoContact Fz Wp Ep → ExtendsAll (union Wp Ep) (union W (hwView A D)) →
    (Landed idx → ∀ (lay : Layer) (chain : ChainIndex) (step : ChainStep),
      step.val < (chosenWord fK pk.parameter StaticWave.Wots.privSeed idx lay chain).val →
      RowsMissing M π y f Wp (.chain lay (keyTree idx lay) (keyLeaf idx lay) chain step)) →
    (∀ i κ l, l ∉ disclosed fK pk tr i κ → RowsMissing M π y f Wp (.fleaf i κ l)) →
    (∀ x ∈ trace fK pk msg sg, ∀ e ∈ spongeReads π (overwrite Fz t).1 (overwrite Fz t).2.1
      (overwrite Fz t).2.2 (blocks x), e.HeldBy (union Fz (hwView A D))) ∧
    (ShadowHit π F' structTgt covTail d D m ∨
      SurrogateHit M (Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed) y ∨
      (Landed idx ∧ ∃ lay : Layer,
        ReferenceChoice.EncodingMatch fK pk.parameter lay (keyTree idx lay) (keyLeaf idx lay)
          (canonicalMessage fK pk.parameter StaticWave.Wots.privSeed idx lay)
          (trace fK pk msg sg))) := by
  let _ : Params := p.params
  let _ : ShakeTable := ⟨StaticWave.Wots.shakeTable P T⟩
  intro M Fz t fK pk msg sg tr idx Mem structTgt covTail d F' m visited Wp Ep hs hs₀ hc hA h₀ h hrun
    hfresh hlog hU hst hcov hshape hdom hexempt hsP hcP hUP hmissC hmissF
  set σ := toKeccak (spongePerm (overwrite Fz t) π) with hσ
  obtain ⟨hver, hreads⟩ := witness_verify₂ hs hs₀ hc hA h₀ h P T _ o.1 hrun
  -- the signature has `SIG` bytes
  have hlen : o.1.2.length = SIG := by
    by_contra hne
    have hv := hver
    unfold Gen.verify at hv
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr (Or.inr hne)))] at hv
    exact Bool.false_ne_true hv
  -- the key
  have hdpk : (Private.detached p (publicH σ) P T R).pk =
      GraphRuntime.Staged.Pruning.judgeKey p P y := by
    rw [Qrom.Graph.pk_eq p P T (publicH_length _) R, root_material p P T π y hf t]
    rfl
  have hpk : @encPublicKey p.params pk = GraphRuntime.Staged.Pruning.judgeKey p P y :=
    (leanSphincs.Quantum.Codec.honest_pk (@StaticWave.Wots.hashesAgree p.params _
      (Private.length_withBases (publicH_length σ) R) P T) Private.zeros).symm.trans hdpk
  -- the forgery wins in the shadow world at bases `R`
  have hwin : wins (Private.detached p (publicH σ) P T R) o := by
    refine ⟨?_, hfresh⟩
    have hdpk' := hdpk
    unfold Private.detached Private.middle honest at hdpk' ⊢
    dsimp only at hdpk' ⊢
    rw [hdpk']
    refine (Private.verify_eq (H' := Private.hashes (Private.withBases (publicH σ) Stopped.zeroBases)
      P Private.zeros T) (fun x ↦ Private.length_withBases (publicH_length σ) _ x)
      (fun x hx ↦ ?_) _ _ _).trans hver
    show Private.withBases (publicH σ) R x = Private.withBases (publicH σ) Stopped.zeroBases x
    simp [Private.withBases, hx]
  have hcl := StaticWave.detached_classified p P T R (publicH_length σ) hlog hwin
  -- every input of the trace is a byte call, read in both unions
  have hread : ∀ x ∈ trace fK pk msg sg, ∀ e ∈ spongeReads π (overwrite Fz t).1
      (overwrite Fz t).2.1 (overwrite Fz t).2.2 (blocks x),
      e.HeldBy (union W (hwView A D)) ∧ e.HeldBy (union Fz (hwView A D)) := fun x hx e he ↦ by
    have hb := Judge.byteCalls_of_mem_trace_perm p σ R pk o.1 hlen hx
    rw [hpk] at hb
    exact ⟨(hreads x hb e he).1, (hreads x hb e he).2.1⟩
  have hpar : pk.parameter = Qrom.Graph.parT (StaticWave.Wots.shakeTable P T)
      StaticWave.Wots.privSeed := keyParameter_shakePrefix _
  have hcons : GraphCorrectness.Consistent fK pk.parameter StaticWave.Wots.privSeed (lab M y) := by
    rw [hpar]
    exact consistent_material p P T π y hf t R
  have hbound : GraphCorrectness.BoundaryCorrect pk.parameter StaticWave.Wots.privSeed
      (lab M y) := by
    rw [hpar]
    exact boundary_material p P T y
  exact ⟨fun x hx e he ↦ (hread x hx e he).2,
    event_hit_own hf t R StaticWave.Wots.privSeed rfl rfl rfl hpar hcons hbound hcl hsP hcP hU
      (fun t v ho ↦ hst t v (by rw [hpar] at ho; exact ho)) hcov
      hshape (fun x hx e he ↦ (hread x hx e he).2)
      (fun x hx e he ↦ heldBy_of_extendsAll hUP (hread x hx e he).1) hdom hexempt hmissC hmissF⟩

end judge

section enc

variable [Params] {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey}
  {Mem : Type} {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View} {sel : Qrom.Assembly.SelMem} {x : HashInput} {K : OtsKey}

/-- **An encoding hit is a hit of the owner-filtered mixed target**: `reaches_mixed_of_encHit`,
the tail being the opening itself, owned by its parameter. -/
theorem reaches_ownMixed_of_encHit {h : Z → X} {k k' : X → Z} {U : Dbs X Z}
    (hx : EncOpen M.P (GraphView.publicData (lab M y)) (blocks x) K x)
    (hread : ∀ e ∈ spongeReads π h k k' (blocks x), e.HeldBy U)
    (hhit : Qrom.Assembly.encDigest sel K (address x) =
      some (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x))) :
    ∃ t v, ownMixed M y sel t = some v ∧ Reaches π U truncate160 t v := by
  have hl := hx.length
  have hnil : blocks x ≠ [] := List.ne_nil_of_length_pos (by rw [hl]; exact Nat.one_pos)
  obtain ⟨hag, hh⟩ := agreesRounds_of_heldBy π h k k' hread
  refine ⟨blocks x, dig160 (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x)), ?_, ?_⟩
  · rw [ownMixed_of_encOpen hx, mixed_of_encOpen hx, hhit, Option.map_some]
  · have r := reaches_of_agrees π h k k' (out := truncate160) hnil hag (hh hnil)
    have e : truncate160 (spongeHash (spongePerm (h, k, k') π) (blocks x)) =
        dig160 (truncateHash (spongeKeccak (spongePerm (h, k, k') π) x)) :=
      truncate160_eq_dig160 rfl
    rwa [absorbTail_of_length_one _ hl, e] at r

/-- **A WOTS+C encoding match of the shadow world is a shadow hit of the owner-filtered mixed
target** (`hit_of_encodingMatch`, the opening owned by `M.P`). -/
theorem hit_of_encodingMatch_own (t : SpongeKeys X Z) {fK f' : QueryImpl HashSpec Id}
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
    ShadowHit π F' (fun _ _ ↦ ownMixed M y (staticSel M.P (GraphView.publicData (lab M y)) f'))
      covTail d D m := by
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
  obtain ⟨tl, v, ht, hr⟩ := reaches_ownMixed_of_encHit ⟨rfl, hl, hKx, hNT⟩ (hread x hmem) hhit
  exact .inl ⟨tl, v, ht, hr.mono hU⟩

end enc


end leanSphincs.QuantumGame.Multi.Qrpm

end
