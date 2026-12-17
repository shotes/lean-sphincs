module

public import Proof.Qrom.Assembly.Verified
public import Proof.Qrom.Assembly.CoreRuntime
public import Proof.Quantum.StaticWave.GraphRequest

@[expose] public section

/-! # The ranked graph game in runtime 1

`Qrom.Graph.rankedWin p b` is bounded, for every profile and adversary, by the average over the
private material `P`, `T`, `R` and the graph assignment `v` of the winning mass of one read-port
program `graphQ` in runtime 1 started with the cells of `v` hardwired
(`rankedWin_le_runtime1`). The program has no key generation: the adversary is shown the key
`P ‖ rootV v` (`Graph.pk_tab`) followed by the surrogate nodes; each signing request runs the
graph signer `GraphSigner.request` with every call a classical read of `H` at the address of its
input (`hcall`, mapped by `Graph.out`), with no structural read; the verdict is the hash-parametric
verifier with every Keccak call a read. The only loss is dropping the static flag (`≤ 1`).

Against fixed functions the program is exactly the game of the graph honest party
(`evalDist₂_graphQ`); runtime 1 is their average (`cappedGraphWin_eq`). -/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge MeasureTheory
  Stopped Spec Private StaticWave
open Qrpm.Core (Prog compile readsFrom_compile)
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M]

/-- One graph-signer call: a classical read of `H` at the address of the input. -/
noncomputable def gcall (B : QReg) (x : GraphSigner.Input) :
    QComp (Rd M) B B leanSphincs.HashOutput :=
  (hcall B x.val).map Graph.out

/-- **The graph game as one read-port program.** The key `pk` is given; the adversary sees it with
the surrogate nodes appended; signing runs the graph signer on the labels `Y` by reads. -/
noncomputable def graphQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases)
    (pk : Bytes) (Y : @Security.Graph.CanonicalGraphLabels p.params) : QComp (Rd M) U U (Output × Bool) :=
  QuantumComp₂.bind
    (readSigns (fun m B ↦ compile (gcall B) (GraphSigner.request p P T R Y m))
      (logged (b (pk ++ (Surrogates.nodes p T).flatten))) : QComp (Rd M) U U Output) fun o ↦
    QuantumComp₂.map (fun v ↦ (o, v))
      (compile (hcall U) (Spec.Gen.verify (progHashes P T R) pk o.1.1.toList o.1.2))

/-- The honest party of the graph game at the byte hash `G`. -/
noncomputable def graphHonest (p : Profile) (P : Word) (T : Table) (R : Bases) (G : Hash)
    (pk : Bytes) (Y : @Security.Graph.CanonicalGraphLabels p.params) : Honest where
  pk := pk ++ (Surrogates.nodes p T).flatten
  sign := GraphSigner.fromLabels p P T R G Y
  verify f := Id.run (Spec.Gen.verify (hashes (withBases G R) P zeros T) pk f.1.toList f.2)

/-- Keccak at the public hash of `H` is the typed value of `H` at the address. -/
theorem keccakTable_publicH (H : Digests) (x : Bytes) :
    Wots.keccakTable (publicH H) x = Graph.out (H (address x)) :=
  ofBytesLE_bytesLE _

variable (t : (Address → DigestResponse) × (DigestResponse → Address) × (DigestResponse → Address))
  (W₀ : Hw DigestResponse Address) (m₀ : M)

/-- **A signing request returns the graph signer's response with certainty.** -/
theorem readsFrom_request (p : Profile) (P : Word) (T : Table) (R : Bases)
    (Y : @Security.Graph.CanonicalGraphLabels p.params) (m : Req) (B : QReg) :
    ReadsFrom t W₀ m₀ W₀ m₀ m₀ (compile (gcall B) (GraphSigner.request p P T R Y m))
      (GraphSigner.fromLabels p P T R (publicH (overwrite W₀ t).1) Y m) := by
  have h := readsFrom_compile (gcall (M := M) B)
    (fun x ↦ Graph.out ((overwrite W₀ t).1 (address x.val)))
    (fun x ↦ (readsFrom_hcall t W₀ m₀ W₀ m₀ B x.val).map Graph.out)
    (GraphSigner.request p P T R Y m)
  have hφ : (fun x : GraphSigner.Input ↦ Graph.out ((overwrite W₀ t).1 (address x.val))) =
      GraphSigner.answer (Wots.keccakTable (publicH (overwrite W₀ t).1)) :=
    funext fun x ↦ (keccakTable_publicH _ x.val).symm
  rwa [hφ, GraphSigner.eval_request] at h

/-- **The graph program intertwines with the graph game against fixed functions.** -/
theorem intertwines_graphQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases)
    (pk : Bytes) (Y : @Security.Graph.CanonicalGraphLabels p.params) :
    DSubInstrument.Intertwines ((blockAt (M := M) W₀ m₀).amplifyLeft U)
      (fun _ ↦ (blockAt (M := M) W₀ m₀).amplifyLeft U)
      ((runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1))
          (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y).sign).run₂ .instruments
        (QuantumComp₂.map
          (fun o ↦ (o, (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y).verify o.1))
          (logged (b (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y).pk))))
      ((spongeFnReadRuntime DigestResponse Address t W₀ m₀).run₂ .instruments
        (graphQ (M := M) p b P T R pk Y)) := by
  have hl := hashLifts (overwrite W₀ t).1 P T R
  rw [QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure, graphQ]
  erw [QuantumRuntime.run₂_bind]
  refine (intertwines_readSigns t W₀ m₀ _ _ (fun m B ↦ readsFrom_request t W₀ m₀ p P T R Y m B)
    (logged (b (pk ++ (Surrogates.nodes p T).flatten)))).bind fun o ↦ ?_
  exact ReadsFrom.intertwines t W₀ m₀ ((readsFrom_compile_lifts t W₀ m₀ U
    (Qrpm.Core.Gen.lifts_verify hl pk o.1.1.toList o.1.2)).map fun v ↦ (o, v))

/-- **The graph program against fixed functions is the graph game.** -/
theorem evalDist₂_graphQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases)
    (pk : Bytes) (Y : @Security.Graph.CanonicalGraphLabels p.params) :
    letI : MeasurableSpace (Output × Bool) := ⊤
    (spongeFnReadRuntime DigestResponse Address t W₀ m₀).evalDist₂ .instruments
        (graphQ (M := M) p b P T R pk Y) (SubState.basis ()) Won =
      win (hAct (overwrite W₀ t).1) (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y) b := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let _ : MeasurableSpace Output := ⊤
  refine (congrArg (fun μ : Measure (Output × Bool) ↦ μ Won)
    (evalDist₂_eq_of_intertwines
      (R₁ := runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1))
        (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y).sign)
      (R₂ := spongeFnReadRuntime DigestResponse Address t W₀ m₀)
      (blockAt (M := M) W₀ m₀) (isTP_blockAt W₀ m₀)
      (blockAt_init W₀ m₀) _ _ (intertwines_graphQ t W₀ m₀ p b P T R pk Y)
      (SubState.basis ()))).trans ?_
  unfold win winOf lawOf
  unfold QuantumRuntime.evalDist₂
  rw [QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

/-- The winning mass of the graph program in runtime 1 started at `(∅, W₀, m₀)`. -/
noncomputable def cappedGraphWin (W₀ : Hw DigestResponse Address) (m₀ : M) (p : Profile)
    (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) (pk : Bytes)
    (Y : @Security.Graph.CanonicalGraphLabels p.params) : ℝ≥0∞ :=
  letI : MeasurableSpace (Output × Bool) := ⊤
  (spongeHardwiredReadRuntime DigestResponse Address W₀ m₀).evalDist₂ .instruments
    (graphQ (M := M) p b P T R pk Y) (SubState.basis ()) Won

/-- **Runtime 1 is the average of the graph game over the overwritten functions.** -/
theorem cappedGraphWin_eq (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases)
    (pk : Bytes) (Y : @Security.Graph.CanonicalGraphLabels p.params) :
    cappedGraphWin W₀ m₀ p b P T R pk Y =
      avg fun t : (Address → DigestResponse) × (DigestResponse → Address) ×
          (DigestResponse → Address) ↦
        win (hAct (overwrite W₀ t).1) (graphHonest p P T R (publicH (overwrite W₀ t).1) pk Y) b := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  unfold cappedGraphWin
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  erw [read_port_eq_classical_read]
  rw [avg, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ← QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact congrArg _ (evalDist₂_graphQ t W₀ m₀ p b P T R pk Y)

/-- The honest party of `rankedWin` is the graph honest party at the table key. -/
theorem reveal_eq_graphHonest (p : Profile) (P : Word) (T : Table) (R : Bases)
    (v : @Graph.Act p.params → DigestResponse) (H : Digests)
    (Y : @Security.Graph.CanonicalGraphLabels p.params) :
    Surrogates.reveal p T { detached p (publicH (Graph.wired p P T v H)) P T R with
        sign := GraphSigner.fromLabels p P T R (publicH (Graph.wired p P T v H)) Y } =
      graphHonest p P T R (publicH (Graph.wired p P T v H)) (P.toList ++ Graph.rootV p v) Y := by
  have hpk : (detached p (publicH (Graph.wired p P T v H)) P T R).pk =
      P.toList ++ Graph.rootV p v := by
    rw [Graph.pk_tab, Graph.wired, RankedTable.tab_fill]
  unfold Surrogates.reveal graphHonest
  rw [hpk, detached_verify, ← detached_pk, hpk]

/-- **The ranked graph game is bounded by the graph program in runtime 1**, for every profile,
adversary, memory type and initial memory: runtime 1 started with the cells of the graph
assignment `v` hardwired, the adversary shown `P ‖ rootV v` and the surrogate nodes. -/
theorem rankedWin_le_runtime1 (m₀ : M) (p : Profile) (b : Adversary OnlyH) :
    Graph.rankedWin p b ≤
      letI := p.params
      avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v : Graph.Act → DigestResponse ↦
        cappedGraphWin ((Graph.Tg p P T).toLazy.hwOf v) m₀ p b P T R (P.toList ++ Graph.rootV p v)
          (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v) := by
  let _ := p.params
  unfold Graph.rankedWin
  refine avg_mono fun P ↦ avg_mono fun T ↦ ?_
  have hf : ∀ v H, onLabels p P T (hAct (Graph.wired p P T v H)) b
      (publicH (Graph.wired p P T v H))
      (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v) ≤
      avg fun R : Bases ↦ win (hAct (Graph.wired p P T v H))
        (graphHonest p P T R (publicH (Graph.wired p P T v H)) (P.toList ++ Graph.rootV p v)
          (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v)) b := fun v H ↦ by
    refine le_trans ?_ (le_of_eq (avg_congr fun R ↦ congrArg
      (fun h ↦ win (hAct (Graph.wired p P T v H)) h b) (reveal_eq_graphHonest p P T R v H _)))
    unfold onLabels
    by_cases h : Good p (publicH (Graph.wired p P T v H)) P T ∧
        ¬Wots.Bad p (publicH (Graph.wired p P T v H)) P T
    · rw [flag_true h, one_mul]
    · rw [flag_false h, zero_mul]; exact zero_le
  refine (avg_mono fun v ↦ avg_mono fun H ↦ hf v H).trans (le_of_eq ?_)
  rw [show (avg fun v ↦ avg fun H ↦ avg fun R : Bases ↦ win (hAct (Graph.wired p P T v H))
        (graphHonest p P T R (publicH (Graph.wired p P T v H)) (P.toList ++ Graph.rootV p v)
          (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v)) b) =
      avg fun v ↦ avg fun R : Bases ↦ avg fun H ↦ win (hAct (Graph.wired p P T v H))
        (graphHonest p P T R (publicH (Graph.wired p P T v H)) (P.toList ++ Graph.rootV p v)
          (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v)) b from
      avg_congr fun v ↦ avg_comm _, avg_comm]
  refine avg_congr fun R ↦ avg_congr fun v ↦ ?_
  rw [cappedGraphWin_eq]
  exact (avg_triple fun H ↦ win (hAct (Graph.wired p P T v H))
    (graphHonest p P T R (publicH (Graph.wired p P T v H)) (P.toList ++ Graph.rootV p v)
      (Graph.labels (Graph.surT (Graph.shakeOf P T) (decSeed zeros)) v)) b).symm

end leanSphincs.QuantumGame.Qrom.Assembly
