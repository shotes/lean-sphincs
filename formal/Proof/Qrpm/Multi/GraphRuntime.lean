module

public import Proof.Qrpm.Multi.GraphRead
public import Proof.Qrpm.Multi.Simulate

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly QuantumBridge Spec
  Private StaticWave Stopped Security Security.Graph Security.PrunedGraph
  QuantumGame.Qrpm Paths Core GraphLabels GraphRuntime Ranked
open scoped ENNReal

/-- Overwriting the whole forest also installs the selected key's path equations. -/
theorem overwrite_of_programs {W V : Hw X Z} (h : ∀ c, ProgOf V c → ProgOf W c)
    (t : SpongeKeys X Z) : overwrite V (overwrite W t) = overwrite W t := by
  refine Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
  · cases hv : V.1 z with
    | none => simp only [overwrite, hv, Option.getD_none]
    | some v =>
      have hw : W.1 z = some v := h (.programH z v) hv
      simp only [overwrite, hv, hw, Option.getD_some]
  · cases hv : V.2.1 x with
    | none => simp only [overwrite, hv, Option.getD_none]
    | some v =>
      have hw : W.2.1 x = some v := h (.programK x v) hv
      simp only [overwrite, hv, hw, Option.getD_some]
  · cases hv : V.2.2 x with
    | none => simp only [overwrite, hv, Option.getD_none]
    | some v =>
      have hw : W.2.2 x = some v := h (.programK' x v) hv
      simp only [overwrite, hv, hw, Option.getD_some]

variable (p : Profile) (π : Equiv.Perm (X × Z)) (W : Hw X Z) (t : SpongeKeys X Z)

private theorem block_answer [Params] (B : QReg) (x : GraphSigner.Input) :
    ReadsFrom t W () W () () (blockRead π B x)
      (GraphSigner.answer (Wots.keccakTable (publicH (toKeccak (spongePerm (overwrite W t) π)))) x) := by
  rw [GraphSigner.answer, Wots.keccakTable_qrpm, keccakOf_oneBlock _ (GraphSigner.single_block x)]
  exact (readsFrom_keccakRead t W () π B (absorbOne x.val)).map readState

section localKey

variable (a : Word) (τ : Table) (r : Bases) (y : @Round p.params → X) {f : JointKey}
  (hi : Function.Injective (@capAt p.params (material p a τ) π y f))
  (hw : letI := p.params; ∀ c, ProgOf (frozen (material p a τ) π y f) c → ProgOf W c)

include hi hw in
private theorem key_read :
    a.toList ++ rootBytes p y ++ (Surrogates.nodes p τ).flatten =
      (Surrogates.reveal p τ (capped p (publicH (toKeccak (spongePerm (overwrite W t) π))) a τ r)).pk := by
  let _ := p.params
  have hk := honestAt_pk p a τ π y hi (overwrite W t) r
  rw [overwrite_of_programs hw] at hk
  have hd := detached_local p (publicH_length (toKeccak (spongePerm (overwrite W t) π))) a τ r zeroBases
  exact hk.symm.trans (congrArg (· ++ (Surrogates.nodes p τ).flatten) hd.1.symm)

include hi hw in
private theorem request_read (m : Req) (B : QReg) :
    letI := p.params
    ReadsFrom t W () W () ()
      (Core.compile (blockRead π B) (GraphSigner.request p a τ r (lab (material p a τ) y) m))
      ((capped p (publicH (toKeccak (spongePerm (overwrite W t) π))) a τ r).sign m) := by
  let _ := p.params
  have he := capped_from_paths p a τ r π y hi (overwrite W t)
  rw [overwrite_of_programs hw] at he
  have hr := readsFrom_compile _ _ (block_answer π W t B)
    (GraphSigner.request p a τ r (lab (material p a τ) y) m)
  rw [GraphSigner.eval_request] at hr
  rw [he]
  exact hr

include hi hw in
private theorem verify_read (g : F) :
    ReadsFrom t W () W () ()
      (Core.compile (keccakRead π U) (verifyProg a τ (a.toList ++ rootBytes p y) g))
      ((capped p (publicH (toKeccak (spongePerm (overwrite W t) π))) a τ r).verify g) := by
  let _ := p.params
  set σ := toKeccak (spongePerm (overwrite W t) π)
  have hk := keyProg_pk p a τ π y hi (overwrite W t)
  rw [overwrite_of_programs hw] at hk
  have hv : (verifyProg a τ (a.toList ++ rootBytes p y) g).eval σ =
      (capped p (publicH σ) a τ r).verify g := by
    rw [← hk, eval_verifyProg p a τ σ zeroBases g]
    exact congrFun (detached_local p (publicH_length σ) a τ r zeroBases).2.1.symm g
  exact hv ▸ readsFrom_compile _ _ (readsFrom_keccakRead t W () π U) _

end localKey

variable {n P : ℕ} (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X)
  {f : JointKey} (hi : ∀ i, Function.Injective (@capAt p.params (material p (A i) (T i)) π (y i) f))
  (hw : letI := p.params; ∀ i c, ProgOf (frozen (material p (A i) (T i)) π (y i) f) c → ProgOf W c)
  (b : Adversary n P Parallel.Rpm)

/-- The read target is independent of the fresh functions averaged out by compression. -/
noncomputable def graphRead (R : Fin n → Bases) : QComp (hwReadSpec X Z Unit) U U (Output n × Bool) :=
  letI := p.params
  QuantumComp₂.bind (taggedErased id (fun i m B ↦ Core.compile (blockRead π B)
      (GraphSigner.request p (A i) (T i) (R i) (lab (material p (A i) (T i)) (y i)) m))
    (logged (simSerial π b fun i ↦ (A i).toList ++ rootBytes p (y i) ++
      (Surrogates.nodes p (T i)).flatten))) fun o ↦
    QuantumComp₂.map (fun r ↦ (o, r)) (Core.compile (keccakRead π U)
      (verifyProg (A o.1.1) (T o.1.1) ((A o.1.1).toList ++ rootBytes p (y o.1.1)) o.1.2))

def graphWon (n : ℕ) : Set (Output n × Bool) :=
  {x | x.2 = true ∧ (x.1.1.1, x.1.1.2.1, some x.1.1.2.2) ∉ x.1.2}

include hi hw in
theorem cappedValue_eq_reads :
    letI : MeasurableSpace (Output n × Bool) := ⊤
    cappedValue p A T (fun σ ↦ Parallel.oracle P (rpmAction σ)) b
        (toKeccak (spongePerm (overwrite W t) π)) =
      avg fun R ↦ (spongeFnReadRuntime X Z t W ()).evalDist₂ .instruments
        (graphRead p π A T y b R) (SubState.basis ()) (graphWon n) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  unfold cappedValue
  refine avg_congr fun R ↦ ?_
  dsimp only
  rw [rpmAction_toKeccak, ← winOf_simSerial_fn]
  exact winOf_tagged t W (revealₙ p T (cappedₙ p (publicH (toKeccak (spongePerm (overwrite W t) π))) A T R))
    (simSerial π b) (fun i ↦ (A i).toList ++ rootBytes p (y i) ++ (Surrogates.nodes p (T i)).flatten)
    (fun i m B ↦ Core.compile (blockRead π B)
      (GraphSigner.request p (A i) (T i) (R i) (lab (material p (A i) (T i)) (y i)) m))
    (fun g ↦ Core.compile (keccakRead π U)
      (verifyProg (A g.1) (T g.1) ((A g.1).toList ++ rootBytes p (y g.1)) g.2))
    (fun i ↦ key_read p π W t (A i) (T i) (R i) (y i) (hi i) (hw i))
    (fun i ↦ request_read p π W t (A i) (T i) (R i) (y i) (hi i) (hw i))
    (fun g ↦ verify_read p π W t (A g.1) (T g.1) (R g.1) (y g.1) (hi g.1) (hw g.1) g.2)

noncomputable def graphRun : ℝ≥0∞ :=
  letI : MeasurableSpace (Output n × Bool) := ⊤
  avg fun R ↦ (spongeHardwiredReadRuntime X Z W ()).evalDist₂ .instruments
    (graphRead p π A T y b R) (SubState.basis ()) (graphWon n)

include hi hw in
theorem avg_cappedValue_eq_graphRun :
    (avg fun k : SpongeKeys X Z ↦ cappedValue p A T (fun σ ↦ Parallel.oracle P (rpmAction σ)) b
        (toKeccak (spongePerm (overwrite W k) π))) = graphRun p π W A T y b := by
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  refine (avg_congr fun k ↦ cappedValue_eq_reads p π W k A T y hi hw b).trans ?_
  rw [avg_comm]
  exact avg_congr fun R ↦ avg_evalDist₂_spongeFnReadRuntime W () (graphRead p π A T y b R) _ _

end leanSphincs.QuantumGame.Multi.Qrpm
