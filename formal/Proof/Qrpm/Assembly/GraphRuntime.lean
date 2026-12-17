module

public import Proof.Qrpm.Assembly.Verified
public import Proof.Quantum.StaticWave.GraphRequest
public import Proof.Quantum.Private.Agreement

@[expose] public section

/-!
# The frozen payoff is the compressed runtime-1 game of the graph signer

`Load.frozenWin` averages, on the physical mask `Function.Injective (capAt M π y f)`, the payoff of
the private game whose signer is the graph signer on the coordinates' labels
(`StaticWave.onLabels … (lab M y)`), against the fixed functions `overwrite (frozen M π y f) t`.

`graphGame p P T R π y b` is runtime 1's program for that game, with **no key generation and no
structural read at signing**:

* the announced key is `P ‖ rootBytes p y ‖ surrogate nodes` (`Surrogates.reveal` is the pk
  extension, exactly as in `GraphKey.keyGame`);
* every sign request runs the shared typed graph signer `GraphSigner.request` on the labels
  `lab M y`, each of its calls (a single-block input of 66 or 120 bytes) one permutation call
  `keccakRead π B (absorbOne x)` read off by `readState` (`blockRead`);
* the verifier is `verifyProg` of `P ‖ rootBytes p y`.

* `win_eq_graphGame`: against fixed functions on the mask, the game of the graph signer has the
  winning law of `graphGame` (`winOf_eq_gameOf`, `keccakOf_oneBlock`, `keccakTable_qrpm`,
  `eval_request`, `keyProg_pk`, `detached_local`);
* `payoff_le_graphRun`: dropping the regularity and cutoff flags, the average over `t` is at most
  the average over `R` of runtime 1 with the frozen cells hardwired
  (`read_port_eq_classical_read` via `avg_evalDist₂_spongeFnReadRuntime`);
* `frozenWin_le_runtimeWin`, `private_le_runtimeWin`: unconditional, for every adversary, every
  memory `m₀` and both profiles. Only the physical mask `capAt` is kept.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Security
  Security.Graph Security.PrunedGraph _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal

theorem flag_mul_le (P : Prop) (x : ℝ≥0∞) : flag P * x ≤ x := by
  by_cases h : P
  · rw [flag_true h, one_mul]
  · rw [flag_false h, zero_mul]; exact zero_le

/-- The private game's functionality with the graph signer on the labels `Y`. -/
noncomputable def labelsHonest (p : Profile) (P : Word) (T : Table) (R : Bases) (G : Hash)
    (Y : @CanonicalGraphLabels p.params) : Honest :=
  Surrogates.reveal p T { detached p G P T R with sign := GraphSigner.fromLabels p P T R G Y }

section game

variable {A : Type} [Fintype A] [DecidableEq A] (p : Profile) (P : Word) (T : Table) (R : Bases)
  (π : Equiv.Perm (X × Z)) (y : @Round p.params → X)

/-- One call of the graph signer: the padded single block, one permutation call by reads, the
256-bit read. -/
noncomputable def blockRead (B : QReg) (x : GraphSigner.Input) :
    QComp (hwReadSpec X Z A) B B HashOutput :=
  (keccakRead π B (absorbOne x.val)).map readState

/-- **Runtime 1's game of the graph signer.** No key generation; the signer is the typed graph
signer on the coordinates' labels, with no structural read. -/
noncomputable def graphGame (b : Adversary Ports) : QComp (hwReadSpec X Z A) U U (Output × Bool) :=
  letI := p.params
  gameOf (QuantumComp₂.pure ())
    (fun _ ↦ P.toList ++ rootBytes p y ++ (Surrogates.nodes p T).flatten)
    (fun _ m B ↦ compile (blockRead π B) (GraphSigner.request p P T R (lab (material p P T) y) m))
    (fun _ g ↦ compile (keccakRead π U) (verifyProg P T (P.toList ++ rootBytes p y) g))
    ((simCompiler π).compile b)

variable {f : JointKey}

/-- **Fixed functions.** On the mask, against `overwrite (frozen M π y f) t`, the game of the
graph signer has the winning law of `graphGame`. -/
theorem win_eq_graphGame
    (hf : Function.Injective (@capAt p.params (material p P T) π y f)) (t : SpongeKeys X Z)
    (m₀ : A) (b : Adversary Ports) :
    letI := p.params
    win (rpmAction (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
        (labelsHonest p P T R
          (publicH (toKeccak (spongePerm (overwrite (frozen (material p P T) π y f) t) π)))
          (lab (material p P T) y)) b =
      (letI : MeasurableSpace (Output × Bool) := ⊤;
      (spongeFnReadRuntime X Z t (frozen (material p P T) π y f) m₀).evalDist₂ .instruments
        (graphGame p P T R π y b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  let _ : Params := p.params
  set W := frozen (material p P T) π y f
  set σ := toKeccak (spongePerm (overwrite W t) π)
  set h := labelsHonest p P T R (publicH σ) (lab (material p P T) y)
  have hd := detached_local p (publicH_length σ) P T R zeroBases
  have hpk : P.toList ++ rootBytes p y ++ (Surrogates.nodes p T).flatten = h.pk := by
    show _ = (detached p (publicH σ) P T R).pk ++ _
    rw [hd.1]
    exact (honestAt_pk p P T π y hf t R).symm
  have hv (g : F) : (verifyProg P T (P.toList ++ rootBytes p y) g).eval σ = h.verify g := by
    rw [← keyProg_pk p P T π y hf t, eval_verifyProg p P T σ zeroBases g]
    exact congrFun hd.2.1.symm g
  have hq (B : QReg) (x : GraphSigner.Input) : ReadsFrom t W m₀ W m₀ m₀ (blockRead π B x)
      (GraphSigner.answer (Wots.keccakTable (publicH σ)) x) := by
    have e : GraphSigner.answer (Wots.keccakTable (publicH σ)) x = readState (σ (absorbOne x.val)) := by
      rw [GraphSigner.answer, Wots.keccakTable_qrpm]
      exact keccakOf_oneBlock σ (GraphSigner.single_block x)
    rw [e]
    exact (readsFrom_keccakRead t W m₀ π B (absorbOne x.val)).map readState
  have hs (m : Req) (B : QReg) : ReadsFrom t W m₀ W m₀ m₀
      (compile (blockRead π B) (GraphSigner.request p P T R (lab (material p P T) y) m))
      (h.sign m) := by
    have e := readsFrom_compile _ _ (hq B) (GraphSigner.request p P T R (lab (material p P T) y) m)
    rw [GraphSigner.eval_request] at e
    exact e
  rw [rpmAction_toKeccak, ← win_simulate (overwrite W t) π]
  exact winOf_eq_gameOf t W m₀ _ _ _ _ _ h () hpk (readsFrom_pure m₀ ()) hs
    (fun g ↦ (hv g) ▸ readsFrom_compile _ _ (readsFrom_keccakRead t W m₀ π U) _)

end game

section win

variable {A : Type} [Fintype A] [DecidableEq A] (m₀ : A) (p : Profile)

/-- Runtime 1 (compressed `h`, `k`, `k'`, the frozen cells hardwired) on the graph signer's game. -/
noncomputable def graphRun (w : Word × Table) (R : Bases) (π : Equiv.Perm (X × Z))
    (y : @Round p.params → X) (f : JointKey) (b : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (spongeHardwiredReadRuntime X Z (frozen (material p w.1 w.2) π y f) m₀).evalDist₂ .instruments
    (graphGame p w.1 w.2 R π y b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}

/-- The averaged runtime-1 game of the graph signer on the physical mask. -/
noncomputable def runtimeWin (b : Adversary Ports) (w : Word × Table) : ℝ≥0∞ :=
  letI := p.params
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
    flag (Function.Injective (capAt (material p w.1 w.2) π y f)) *
      avg fun R : Bases ↦ graphRun m₀ p w R π y f b

/-- **The payoff of one mask point is at most runtime 1.** The regularity and cutoff flags are
dropped; the average over `t` is runtime 1 with the frozen cells hardwired. -/
theorem payoff_le_graphRun (b : Adversary Ports) (w : Word × Table) (π : Equiv.Perm (X × Z))
    (y : @Round p.params → X) {f : JointKey}
    (hf : Function.Injective (@capAt p.params (material p w.1 w.2) π y f)) :
    letI := p.params
    (avg fun t : SpongeKeys X Z ↦
      let θ : Sample := (w, overwrite (frozen (material p w.1 w.2) π y f) t, π)
      flag (regular p θ) * onLabels p w.1 w.2 (rpmAction (perm θ)) b (publicH (perm θ))
        (lab (material p w.1 w.2) y)) ≤
      avg fun R : Bases ↦ graphRun m₀ p w R π y f b := by
  let _ : Params := p.params
  set W := frozen (material p w.1 w.2) π y f
  calc _ ≤ avg fun t : SpongeKeys X Z ↦ avg fun R : Bases ↦
          win (rpmAction (toKeccak (spongePerm (overwrite W t) π)))
            (labelsHonest p w.1 w.2 R (publicH (toKeccak (spongePerm (overwrite W t) π)))
              (lab (material p w.1 w.2) y)) b :=
        avg_mono fun t ↦ (flag_mul_le _ _).trans (flag_mul_le _ _)
    _ = avg fun R : Bases ↦ avg fun t : SpongeKeys X Z ↦
          (letI : MeasurableSpace (Output × Bool) := ⊤;
          (spongeFnReadRuntime X Z t W m₀).evalDist₂ .instruments
            (graphGame p w.1 w.2 R π y b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
        rw [avg_comm]
        exact avg_congr fun R ↦ avg_congr fun t ↦ win_eq_graphGame p w.1 w.2 R π y hf t m₀ b
    _ = _ := avg_congr fun R ↦ avg_evalDist₂_spongeFnReadRuntime W m₀ _ _ _

/-- **`frozenWin` is at most the averaged runtime-1 game of the graph signer**, for every
adversary, every classical memory `m₀` and both profiles. -/
theorem frozenWin_le_runtimeWin (b : Adversary Ports) (w : Word × Table) :
    frozenWin p b w ≤ runtimeWin m₀ p b w := by
  let _ : Params := p.params
  unfold frozenWin runtimeWin
  dsimp only
  refine avg_mono fun π ↦ avg_mono fun y ↦ avg_mono fun f ↦ ?_
  by_cases hf : Function.Injective (capAt (material p w.1 w.2) π y f)
  · rw [flag_true hf, one_mul, one_mul]
    exact payoff_le_graphRun m₀ p b w π y hf
  · rw [flag_false hf, zero_mul, zero_mul]

/-- The private QRPM game against the averaged runtime-1 game of the graph signer. -/
theorem private_le_runtimeWin (a : Adversary Ports) : privateWin p a ≤
    (avg (runtimeWin m₀ p (Surrogates.forget p a)) + (2 ^ 358)⁻¹ + (2 ^ 79)⁻¹ + (2 ^ 240)⁻¹) +
      Wots.qrpmWotsLoss p + windowLoss p :=
  (private_le_frozenWin p a).trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (avg_mono fun w ↦ frozenWin_le_runtimeWin m₀ p _ w) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl)

end win

end leanSphincs.QuantumGame.Qrpm.GraphRuntime
