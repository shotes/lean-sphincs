module

public import Proof.Qrpm.Assembly.JudgeCasesEvent
public import Proof.Qrpm.Assembly.JudgeLink
public import Proof.Qrpm.Assembly.JudgeWitness

@[expose] public section

/-!
# A held judge acceptance is a shadow hit, case by case

A held log `L` of the judge's verifier (`DbReg.Agrees`) by a decompressed view `hwView W₀ D₀`
(`Sub A D₀`, `W₀ ⊆ frozen`) and by the physical view `hwView W D` (`W ⊆ frozen`, no contact) has a
total witness `t = D₀.toDbs.fill` of the shadow world (`witness_verify₂`, `Judge.witness_verify`
for other installed rows of the decompressed register): the shadow verifier accepts, and
every byte call's reads are held in the shadow union `union frozen (hwView A D)` and the static
physical union `union W (hwView A D)`. Every input of the typed trace is a byte call
(`Judge.byteCalls_of_mem_trace_perm`). With the signing log fitting the private party at bases `R`
(the verifier does not read the bases, `Private.verify_eq`), the forgery wins in the shadow world,
is C1-classified (`StaticWave.detached_classified`), and `event_shadow` splits it
(`judge_hit`, with a positive shadow hit; `judge_shadow` in the shadow event).
-/

namespace leanSphincs.QuantumGame.Qrpm.JudgeCases

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.QuantumClassification
  Concrete SignatureWitness
open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Paths GraphTarget GraphLabels GraphSurrogate Shadow Core
open OracleSpec Spec

/-! ## A witness from a decompressed register with other installed rows -/

section witness

open Judge

variable {Y : Type} {w w₀ f d d₀ s : Option Y} {a : Y}

theorem or_frozen_of_held₂ (hs : ∀ v, w = some v → f = some v)
    (hs₀ : ∀ v, w₀ = some v → f = some v) (hc : w = none → f ≠ none → d = none)
    (h₀ : w₀.or d₀ = some a) (h : w.or d = some a) : f.or d₀ = some a := by
  cases w with
  | some v => rw [hs v rfl]; exact h
  | none =>
    cases f with
    | none =>
      cases w₀ with
      | none => exact h₀
      | some u => exact absurd (hs₀ u rfl) (Option.some_ne_none u).symm
    | some v =>
      rw [hc rfl (Option.some_ne_none v)] at h
      cases h

theorem or_static_of_held₂ (hs₀ : ∀ v, w₀ = some v → f = some v)
    (hc : w = none → f ≠ none → d = none) (hA : ∀ v, s = some v → d₀ = some v)
    (h₀ : w₀.or d₀ = some a) (h : w.or d = some a) : w.or (s.or d) = some a := by
  cases w with
  | some v => exact h
  | none =>
    cases s with
    | none => exact h
    | some v =>
      cases w₀ with
      | none => exact (hA v rfl).symm.trans h₀
      | some u =>
        rw [hc rfl (by rw [hs₀ u rfl]; exact Option.some_ne_none u)] at h
        cases h

variable {F W₀ W A D D₀ : DbReg X Z} {L : QueryLog (spongeOSpec X Z)}

/-- The log is held by the frozen register over the decompressed databases, the decompressed
register's installed rows `W₀ ⊆ F` arbitrary. -/
theorem agrees_overlay₂ (hs : Sub W F) (hs₀ : Sub W₀ F) (hc : NoContact F W D)
    (h₀ : DbReg.Agrees L (hwView W₀ D₀)) (h : DbReg.Agrees L (hwView W D)) :
    DbReg.Agrees L (hwView F D₀) := by
  rintro ⟨q, a⟩ he
  have e₀ := h₀ _ he
  have e := h _ he
  cases q with
  | h z => exact or_frozen_of_held₂ (hs.1 z) (hs₀.1 z) (hc.1 z) e₀ e
  | k x => exact or_frozen_of_held₂ (hs.2.1 x) (hs₀.2.1 x) (hc.2.1 x) e₀ e
  | k' x => exact or_frozen_of_held₂ (hs.2.2 x) (hs₀.2.2 x) (hc.2.2 x) e₀ e

/-- The log is held by the physical rows over the static cells over the live databases. -/
theorem agrees_static₂ (hs₀ : Sub W₀ F) (hc : NoContact F W D) (hA : Sub A D₀)
    (h₀ : DbReg.Agrees L (hwView W₀ D₀)) (h : DbReg.Agrees L (hwView W D)) :
    DbReg.Agrees L (hwView W (hwView A D)) := by
  rintro ⟨q, a⟩ he
  have e₀ := h₀ _ he
  have e := h _ he
  cases q with
  | h z => exact or_static_of_held₂ (hs₀.1 z) (hc.1 z) (hA.1 z) e₀ e
  | k x => exact or_static_of_held₂ (hs₀.2.1 x) (hc.2.1 x) (hA.2.1 x) e₀ e
  | k' x => exact or_static_of_held₂ (hs₀.2.2 x) (hc.2.2 x) (hA.2.2 x) e₀ e

/-- **`Judge.witness_verify` with a decompressed register of other installed rows** `W₀ ⊆ F`. -/
theorem witness_verify₂ {π : Equiv.Perm (X × Z)} (hs : Sub W F) (hs₀ : Sub W₀ F)
    (hc : NoContact F W D) (hA : Sub A D₀) (h₀ : DbReg.Agrees L (hwView W₀ D₀))
    (h : DbReg.Agrees L (hwView W D)) (P : Private.Word) (T : Private.Table) (pk : Bytes)
    (f : QuantumGame.F) {a : Bool}
    (hrun : ∀ V : DbReg X Z, DbReg.Agrees L V → heldEval π V (verifyProg P T pk f) = some a) :
    Id.run (Gen.verify (Private.hashes (Private.withBases (publicH (toKeccak (spongePerm
      (shadowKeys F D₀) π))) Stopped.zeroBases) P Private.zeros T) pk f.1.toList f.2) = a ∧
    ∀ x, ByteCalls (fun x ↦ (keccakProg x).eval (toKeccak (spongePerm (shadowKeys F D₀) π)))
        (Gen.verify byteHashes pk f.1.toList f.2) x →
      ∀ e ∈ spongeReads π (shadowKeys F D₀).1 (shadowKeys F D₀).2.1 (shadowKeys F D₀).2.2
          (blocks x),
        e.HeldBy (union W (hwView A D)) ∧ e.HeldBy (union F (hwView A D)) ∧
          e.HeldBy (union F D₀) := by
  have hV := hrun _ (agrees_meet (agrees_static₂ hs₀ hc hA h₀ h)
    (agrees_overlay₂ hs hs₀ hc h₀ h) : DbReg.Agrees L (witnessView F W A D D₀))
  refine ⟨(Gen.lifts_verify (hashLifts (toKeccak (spongePerm (shadowKeys F D₀) π))
    Stopped.zeroBases P T) _ _ _).symm.trans (heldEval_eval fills_witnessView _ hV),
    fun x hx e he ↦ ?_⟩
  have he := heldBy_verify_calls fills_witnessView P T pk f hV x hx e he
  exact ⟨heldBy_toDbs_of_sub sub_witnessView_static he,
    heldBy_toDbs_of_sub (sub_witnessView_frozen_static hs) he,
    heldBy_toDbs_of_sub sub_witnessView_overlay he⟩

end witness

/-- **A held judge acceptance in the shadow world**, case by case: the trace's reads are held in
the shadow union, and there is a positive shadow hit (`ShadowHit`), the surrogate coordinate event,
or a WOTS+C encoding match. -/
theorem judge_hit (π : Equiv.Perm (X × Z)) (p : Profile) (P : Private.Word)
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
    (∀ t v, graphTgt M y t = some v → structTgt F' m t = some v) →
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
    event_hit hf t R StaticWave.Wots.privSeed rfl rfl rfl hpar hcons hbound hcl hsP hcP hU hst hcov
      hshape (fun x hx e he ↦ (hread x hx e he).2)
      (fun x hx e he ↦ heldBy_of_extendsAll hUP (hread x hx e he).1) hdom hexempt hmissC hmissF⟩

/-- **A held judge acceptance in the shadow world**, case by case: the trace's reads are held in
the shadow union, and the state is a shadow hit, the surrogate coordinate event, or a WOTS+C
encoding match. -/
theorem judge_shadow (π : Equiv.Perm (X × Z)) (p : Profile) (P : Private.Word)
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
    ∀ {Mem : Type} {N : ℕ}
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
    ExtendsAll (union F' D) (union Fz (hwView A D)) → dbGrade F' ≤ N →
    (∀ t v, graphTgt M y t = some v → structTgt F' m t = some v) →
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
    ∀ W' : Hw X Z,
    (D, W', m) ∈ shadowBad π N F' structTgt covTail d ∨
      SurrogateHit M (Qrom.Graph.surT (StaticWave.Wots.shakeTable P T) StaticWave.Wots.privSeed) y ∨
      (Landed idx ∧ ∃ lay : Layer,
        ReferenceChoice.EncodingMatch fK pk.parameter lay (keyTree idx lay) (keyLeaf idx lay)
          (canonicalMessage fK pk.parameter StaticWave.Wots.privSeed idx lay)
          (trace fK pk msg sg)) := by
  let _ : Params := p.params
  intro M Fz t fK pk msg sg tr idx Mem N structTgt covTail d F' m visited Wp Ep hs hs₀ hc hA h₀ h hrun
    hfresh hlog hU hN hst hcov hshape hdom hexempt hsP hcP hUP hmissC hmissF
  obtain ⟨hread, hcases⟩ := judge_hit π p P T y hf R hs hs₀ hc hA h₀ h hrun hfresh hlog hU hst hcov
    hshape hdom hexempt hsP hcP hUP hmissC hmissF
  exact ⟨hread, fun W' ↦ hcases.imp_left fun hh ↦ hh.mem_shadowBad hN W'⟩

end leanSphincs.QuantumGame.Qrpm.JudgeCases

end
