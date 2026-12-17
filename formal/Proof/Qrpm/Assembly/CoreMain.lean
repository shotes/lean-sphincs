module

public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Qrpm.Assembly.CoreHonest
public import Proof.Qrpm.Assembly.CoreEqual
public import Proof.Qrpm.Assembly.Reduction

@[expose] public section

/-! # The stopped QRPM game is runtime 1

`Qrpm.stoppedWin p b` (one uniform bidirectional permutation of `KeccakState`, the private
expansion tables and randomizer bases of P1, the bounded stopped scan, the announced surrogates)
equals, exactly, the average over the public data `P`, `T`, the private bases `R` and a uniform
permutation `π` of `X × Z` of the winning law of one program `readGame p P T R π b` run against
runtime 1, `spongeHardwiredReadRuntime X Z (hwEmpty X Z) m₀` (compressed `h`, `k`, `k'`, nothing
hardwired, read ports, any classical memory `m₀`), `stoppedWin_eq_runtime1`.

In `readGame` every forward or inverse call of the adversary is six sponge calls
(`simCompiler`), and every honest permutation call (key generation, the stopped scan and the
signer of each request, the final verifier) is three classical read ports around the local `π`
(`permRead`); the adversary's workspace is arbitrary and entangled, and requests, repeats,
failures and exhaustion are exactly those of the game. The only steps are:

1. `φ = spongePerm t π` with uniform `t = (h, k, k')` and `π` is uniform (`avg_perm_spongePerm`);
2. against `φ`, the compiled adversary wins as the original (`win_simulate`);
3. against fixed `t`, the read program of the honest algorithms returns their values with
   certainty (`readsFrom_compile`, `eval_keyProg_fst`, `eval_signProg`, `eval_verifyProg`), so
   the whole program has the winning law (`winOf_eq_gameOf`);
4. averaging the read runtimes over `t` is runtime 1 (`read_port_eq_classical_read`). -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open Model Spec Private Stopped StaticWave QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open MeasureTheory
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The permutation of `KeccakState` behind a permutation of `X × Z`. -/
def toKeccak (φ : Equiv.Perm (X × Z)) : Permutation := keccakStateEquiv.permCongr.symm φ

theorem rpmAction_toKeccak (φ : Equiv.Perm (X × Z)) : rpmAction (toKeccak φ) = rpmAct φ := by
  have h : keccakStateEquiv.symm.trans ((toKeccak φ).trans keccakStateEquiv) = φ := by
    rw [toKeccak]
    exact keccakStateEquiv.permCongr.apply_symm_apply φ
  rw [rpmAction, h]

/-- One permutation call of `toKeccak (spongePerm t π)` by reads. -/
noncomputable def keccakRead (π : Equiv.Perm (X × Z)) (B : QReg) (s : KeccakState) :
    QComp (hwReadSpec X Z M) B B KeccakState :=
  (permRead π B (keccakStateEquiv s)).map keccakStateEquiv.symm

theorem readsFrom_keccakRead (t : SpongeKeys X Z) (W₀ : Hw X Z) (m₀ : M)
    (π : Equiv.Perm (X × Z)) (B : QReg) (s : KeccakState) :
    ReadsFrom t W₀ m₀ W₀ m₀ m₀ (keccakRead π B s) (toKeccak (spongePerm (overwrite W₀ t) π) s) :=
  (readsFrom_permRead t W₀ W₀ m₀ m₀ π B _).map keccakStateEquiv.symm

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (π : Equiv.Perm (X × Z))

/-- **The stopped game over runtime 1's ports.** -/
noncomputable def readGame (b : Adversary Ports) : QComp (hwReadSpec X Z M) U U (Output × Bool) :=
  gameOf (compile (keccakRead π U) (keyProg p P T))
    (fun k : Bytes × SecretKey ↦ k.1 ++ (Surrogates.nodes p T).flatten)
    (fun (k : Bytes × SecretKey) m B ↦ compile (keccakRead π B) (signProg p P T k.2 m (base (R m))))
    (fun (k : Bytes × SecretKey) f ↦ compile (keccakRead π U) (verifyProg P T k.1 f))
    ((simCompiler π).compile b)

/-- The stopped game's honest functionality at a permutation. -/
noncomputable def honestAt (σ : Permutation) : Honest :=
  Surrogates.reveal p T (boundedHonest p (publicH σ) P T R)

/-- **Fixed functions, any hardwired cells.** Against the read runtime of `t` with hardwired cells
`W₀`, the read game has the winning law of the actual game at the functions `overwrite W₀ t`. -/
theorem win_eq_readGame_hw (t : SpongeKeys X Z) (W₀ : Hw X Z) (m₀ : M) (b : Adversary Ports) :
    win (rpmAction (toKeccak (spongePerm (overwrite W₀ t) π)))
        (honestAt p P T R (toKeccak (spongePerm (overwrite W₀ t) π))) b =
      (letI : MeasurableSpace (Output × Bool) := ⊤
      (spongeFnReadRuntime X Z t W₀ m₀).evalDist₂ .instruments
        (readGame p P T R π b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  set σ := toKeccak (spongePerm (overwrite W₀ t) π)
  rw [rpmAction_toKeccak, ← win_simulate (overwrite W₀ t) π]
  have hc := fun B ↦ readsFrom_keccakRead t W₀ m₀ π B
  exact winOf_eq_gameOf t W₀ m₀ _ _ _ _ _ (honestAt p P T R σ)
    ((keyProg p P T).eval σ) (eval_keyProg_fst p P T σ R)
    (readsFrom_compile _ _ (hc U) _)
    (fun m B ↦ (eval_signProg p P T σ R m) ▸ readsFrom_compile _ _ (hc B) _)
    (fun f ↦ (eval_verifyProg p P T σ R f) ▸ readsFrom_compile _ _ (hc U) _)

section generic

variable {X Z S : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] [Nonempty X] [Nonempty Z] [Fintype S] [DecidableEq S]

omit [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z] in
/-- For fixed functions, `π ↦ spongePerm t π` is a bijection. -/
def spongePermLeft (t : SpongeKeys X Z) : Equiv.Perm (X × Z) ≃ Equiv.Perm (X × Z) :=
  (Equiv.mulLeft (rateRound t.1 * capacityRound t.2.2)).trans (Equiv.mulRight (capacityRound t.2.1))

omit [Fintype M] [DecidableEq M] in
/-- **The decomposition is exact**: uniform functions and a uniform `π` give a uniform
permutation, transported along any `e : S ≃ X × Z`. -/
theorem avg_perm_spongePerm (e : S ≃ X × Z) (F : Equiv.Perm S → ℝ≥0∞) :
    avg F = avg fun t : SpongeKeys X Z ↦ avg fun π : Equiv.Perm (X × Z) ↦
      F (e.permCongr.symm (spongePerm t π)) := by
  have h₁ : avg F = avg fun φ : Equiv.Perm (X × Z) ↦ F (e.permCongr.symm φ) :=
    (avg_equiv e.permCongr.symm F).symm
  rw [h₁]
  refine (avg_const (T := SpongeKeys X Z) _).symm.trans (avg_congr fun t ↦ ?_)
  exact (avg_equiv (spongePermLeft t) fun φ ↦ F (e.permCongr.symm φ)).symm

omit [Fintype S] [DecidableEq S] in
/-- **Averaging the read runtimes over the functions is runtime 1.** -/
theorem avg_evalDist₂_spongeFnReadRuntime {A B : QReg} {α : Type} (W₀ : Hw X Z) (m₀ : M)
    (x : QComp (hwReadSpec X Z M) A B α) (ρ : SubState A) (S : Set α) :
    (avg fun t : (Z → X) × (X → Z) × (X → Z) ↦ (letI : MeasurableSpace α := ⊤
      (spongeFnReadRuntime X Z t W₀ m₀).evalDist₂ .instruments x ρ S)) =
      (letI : MeasurableSpace α := ⊤
      (spongeHardwiredReadRuntime X Z W₀ m₀).evalDist₂ .instruments x ρ S) := by
  let _ : MeasurableSpace α := ⊤
  simp only [QuantumRuntime.evalDist₂_eq_evalDistMap]
  have h := read_port_eq_classical_read (X := X) (Z := Z) W₀ m₀ LocalSig.Interp.instruments x ρ
    (QuantumComp₂.leafEquiv B α).symm
  refine Eq.trans ?_ (congrArg (fun μ : Measure α ↦ μ S) h).symm
  rw [_root_.sum_apply, avg, Finset.mul_sum]
  simp only [smul_apply, smul_eq_mul]

end generic

/-- **The stopped QRPM game is runtime 1**, exactly, for every adversary. -/
theorem stoppedWin_eq_runtime1 (m₀ : M) (b : Adversary Ports) :
    stoppedWin p b = avg fun P : Word ↦ avg fun T : Table ↦ avg fun R : Bases ↦
      avg fun π : Equiv.Perm (X × Z) ↦ (letI : MeasurableSpace (Output × Bool) := ⊤
        (spongeHardwiredReadRuntime X Z (hwEmpty X Z) m₀).evalDist₂ .instruments
          (readGame p P T R π b) (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  unfold stoppedWin announced
  refine avg_congr fun P ↦ avg_congr fun T ↦ ?_
  rw [avg_comm]
  refine avg_congr fun R ↦ ?_
  rw [avg_perm_spongePerm keccakStateEquiv, avg_comm]
  refine avg_congr fun π ↦ ?_
  rw [← avg_evalDist₂_spongeFnReadRuntime]
  exact avg_congr fun t ↦ win_eq_readGame_hw p P T R π t (hwEmpty X Z) m₀ b

/-- **The hardwiring interface.** Runtime 1 with any hardwired cells `W₀` runs the read game with
the average, over uniform functions `t`, of the actual game at `overwrite W₀ t` (uniform functions
consistent with `W₀`). -/
theorem avg_eq_runtime1_hw (W₀ : Hw X Z) (m₀ : M) (b : Adversary Ports) :
    (avg fun t : SpongeKeys X Z ↦ win (rpmAction (toKeccak (spongePerm (overwrite W₀ t) π)))
        (honestAt p P T R (toKeccak (spongePerm (overwrite W₀ t) π))) b) =
      (letI : MeasurableSpace (Output × Bool) := ⊤
      (spongeHardwiredReadRuntime X Z W₀ m₀).evalDist₂ .instruments (readGame p P T R π b)
        (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  rw [← avg_evalDist₂_spongeFnReadRuntime]
  exact avg_congr fun t ↦ win_eq_readGame_hw p P T R π t W₀ m₀ b

end leanSphincs.QuantumGame.Qrpm.Core
