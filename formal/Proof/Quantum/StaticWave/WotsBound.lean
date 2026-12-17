module

public import Proof.Quantum.StaticWave.WotsTables
public import Proof.Quantum.Truncation.Qrom
public import Proof.Quantum.Truncation.Qrpm
public import Proof.Qrom.Simulate
public import Proof.Qrpm.Material
public import Proof.Quantum.Games.Observe
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Proof.Quantum.Bounds.Common

@[expose] public section

/-!
# The WOTS+C static cutoff in the two private games

The bad event `Bad p G P T` (some active WOTS+C key finds no counter among its first `2^19` for what
it signs) is a union over the active keys (`bad_iff`), at most `keyBound` of them.

* **QROM** (`Qrom.privateWin`): the honest Keccak-256 is `Qrom.publicH H` for the uniform digest
  table `H`, i.e. `Selection.xorTable H` (`keccakTable_qrom`). For every private material `P, T`,
  every key's `2^19` trials are fresh cells off the cells of the message derivations, so
  `Pr[Bad] ≤ keyBound · (2047/2048)^(2^19)` (`prob_bad_qrom`): `2^-337` automated, `2^-347` standard
  (`qrom_avg_bad_le`).
* **QRPM, coarse** (`Qrpm.privateWin`): the honest Keccak-256 is the sponge `Spec.keccakOf π` of the
  one uniform permutation (`keccakTable_qrpm`). The messages are computed from `π` itself, and no
  independence of a signed node from `π` is assumed: every one of the `2^160` possible signed
  digests is charged, `Pr[Bad] ≤ keyBound · 2^160 · (2047/2048)^(2^19)` (`prob_bad_qrpm`):
  `2^-177` automated, `2^-187` standard (`qrpmWotsBad_le_coarse`, at `qrpmCoarseLoss`).
* **QRPM, charged** (`qrpmWotsLoss`): the static loss `W₀ + 2^-440` with `W₀ = qromWotsLoss`,
  proved in `WotsExposed` (`qrpmWotsBad_le_exposed`) by exposing the honest derivations.

The private bases `R` play no role (`bad_withBases`), so the bad event is paid once, outside the
interaction: `qrom_privateWin_le`, `qrpm_privateWin_le` mask the private win by `¬ Bad` at the
cost `qromWotsBad p`, `qrpmWotsBad p`.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave.Wots

open Spec Private _root_.Quantum _root_.Quantum.Qrom QuantumBridge leanSphincs.Quantum

/-- **Union over keys.** The bad event is the failure of one of the active keys. -/
theorem bad_iff (p : Profile) (G : Hash) (P : Word) (T : Table) :
    Bad p G P T ↔
      letI := p.params
      letI : ShakeTable := ⟨shakeTable P T⟩
      ∃ key ∈ Selection.activeKeys, ¬Selection.KeyGood (keccakTable G)
        (Truncation.fixedParameter privSeed) key.1 key.2.1 key.2.2
        (Security.SignatureWitness.keyMessageValue (keccakTable G)
          (Truncation.fixedParameter privSeed) privSeed key) := by
  simp only [Bad, Selection.wotsGood_iff, not_forall, exists_prop]

theorem card_activeKeys_le_profile (p : Profile) :
    (letI := p.params; Selection.activeKeys.card) ≤ (letI := p.params; Selection.keyBound) :=
  @Selection.card_activeKeys_le p.params

/-! ### Averages and probabilities -/

/-- An average of a flag is the probability under a uniform sample. -/
theorem avg_flag_eq_prob {T : Type} [Fintype T] [SampleableType T] (E : T → Prop) :
    avg (fun t ↦ flag (E t)) = Pr{let t ← $ᵗ T}[E t] := by
  classical
  rw [SampleableType.prEvent_uniformSample, avg, div_eq_mul_inv, mul_comm]
  congr 1
  simp only [flag]
  rw [Finset.sum_boole]

/-! ### QROM -/

/-- The honest Keccak-256 of the QROM private game is the XOR digest table. -/
theorem keccakTable_qrom [Params] (H : Qrom.Digests) :
    keccakTable (Qrom.publicH H) = Selection.xorTable H := by
  funext x
  show ofBytesLE 32 (bytesLE 32 ((bitsEquiv 256).symm (H (address x)))) = _
  rw [ofBytesLE_bytesLE]
  rfl

/-- **The QROM WOTS+C cutoff at the private material**: a union over the active keys of the
fresh-cell estimate, for every `P, T`. -/
theorem prob_bad_qrom (p : Profile) (P : Word) (T : Table) [SampleableType Qrom.Digests] :
    Pr{let H ← $ᵗ Qrom.Digests}[Bad p (Qrom.publicH H) P T] ≤
      (letI := p.params;
        (Selection.keyBound : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ Selection.selectionCutoff) := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  have h := Selection.prob_not_wotsGood_xor (Truncation.fixedParameter privSeed) privSeed
  simp only [Bad, keccakTable_qrom]
  exact h

theorem qrom_avg_bad_le (p : Profile) (P : Word) (T : Table) :
    avg (fun H : Qrom.Digests ↦ flag (Bad p (Qrom.publicH H) P T)) ≤ qromWotsLoss p := by
  let _ := SampleableType.ofFintype Qrom.Digests
  rw [avg_flag_eq_prob]
  refine (prob_bad_qrom p P T).trans ?_
  cases p
  · exact Selection.standard_bound
  · exact Selection.automated_bound

/-- The WOTS+C failure of the QROM private material. -/
noncomputable def qromWotsBad (p : Profile) : ℝ≥0∞ :=
  avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
    flag (Bad p (Qrom.publicH H) P T)

theorem qromWotsBad_le (p : Profile) : qromWotsBad p ≤ qromWotsLoss p := by
  unfold qromWotsBad
  rw [avg_comm]
  refine avg_le fun P ↦ ?_
  rw [avg_comm]
  exact avg_le fun T ↦ qrom_avg_bad_le p P T

/-- **The QROM private win, masked**: off the WOTS+C bad event, plus its probability. -/
theorem qrom_privateWin_le (p : Profile) (b : Adversary Qrom.OnlyH) :
    Qrom.privateWin p b ≤
      (avg fun H : Qrom.Digests ↦ avg fun P : Word ↦ avg fun T : Table ↦
        flag (¬ Bad p (Qrom.publicH H) P T) * avg fun R : Bases ↦
          win (Qrom.hAct H) (detached p (Qrom.publicH H) P T R) b) + qromWotsBad p := by
  unfold Qrom.privateWin qromWotsBad
  rw [← avg_add]
  refine avg_mono fun H ↦ ?_
  rw [← avg_add]
  refine avg_mono fun P ↦ ?_
  rw [← avg_add]
  refine avg_mono fun T ↦ ?_
  by_cases hb : Bad p (Qrom.publicH H) P T
  · rw [flag_true hb, flag_false (not_not.mpr hb), zero_mul, zero_add]
    exact avg_le fun R ↦ Compare.win_le_one _ _ _
  · rw [flag_true hb, flag_false hb, one_mul, add_zero]

/-! ### QRPM -/

/-- The honest Keccak-256 of the QRPM private game is the sponge over the permutation. -/
theorem keccakTable_qrpm [Params] (π : Qrpm.Permutation) :
    keccakTable (Qrpm.publicH π) = Spec.keccakOf π := by
  funext x
  show ofBytesLE 32 ((hashesOf π).keccak256 x) = _
  rw [(hashesAgree_of' π).1 x]
  exact ofBytesLE_bytesLE (n := 32) _

/-- **The coarse QRPM WOTS+C cutoff at the private material**: a union over the active keys and
over every signed digest, with the messages computed from the permutation itself. -/
theorem prob_bad_qrpm (p : Profile) (P : Word) (T : Table) :
    Pr{let π ← Model.uniformPermutation}[Bad p (Qrpm.publicH π) P T] ≤
      (letI := p.params;
        ((Selection.keyBound * 2 ^ 160 : ℕ) : ℝ≥0∞) *
          ((2047 : ℝ≥0∞) / 2048) ^ Selection.selectionCutoff) := by
  let _ := p.params
  let _ : ShakeTable := ⟨shakeTable P T⟩
  have h := Selection.prob_not_wotsGood_keccak (Truncation.fixedParameter privSeed) privSeed
  simp only [Bad, keccakTable_qrpm]
  exact h

/-- The coarse static WOTS+C loss of a profile in the QRPM: a union over every signed digest. -/
noncomputable def qrpmCoarseLoss : Profile → ℝ≥0∞
  | .standard => (2 ^ 187)⁻¹
  | .automated => (2 ^ 177)⁻¹

/-- The static WOTS+C loss charged in the QRPM: `W₀ + 2^-440` with `W₀ = qromWotsLoss`, proved
along the exposed honest derivations (`qrpmWotsBad_le_exposed` in `WotsExposed`). -/
noncomputable def qrpmWotsLoss : Profile → ℝ≥0∞
  | .standard => (2 ^ 347)⁻¹ + (2 ^ 440)⁻¹
  | .automated => (2 ^ 337)⁻¹ + (2 ^ 440)⁻¹

theorem qrpm_avg_bad_le_coarse (p : Profile) (P : Word) (T : Table) :
    avg (fun π : Qrpm.Permutation ↦ flag (Bad p (Qrpm.publicH π) P T)) ≤ qrpmCoarseLoss p := by
  let _ := SampleableType.ofFintype Qrpm.Permutation
  rw [avg_flag_eq_prob]
  refine (prob_bad_qrpm p P T).trans ?_
  cases p
  · exact Selection.standard_messages_bound
  · exact Selection.automated_messages_bound

/-- The WOTS+C failure of the QRPM private material. -/
noncomputable def qrpmWotsBad (p : Profile) : ℝ≥0∞ :=
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
    flag (Bad p (Qrpm.publicH π) P T)

/-- The coarse bound, without exposing the derivations. -/
theorem qrpmWotsBad_le_coarse (p : Profile) : qrpmWotsBad p ≤ qrpmCoarseLoss p :=
  avg_le fun P ↦ avg_le fun T ↦ qrpm_avg_bad_le_coarse p P T

/-- **The QRPM private win, masked**: off the WOTS+C bad event, plus its probability. -/
theorem qrpm_privateWin_le (p : Profile) (a : Adversary Qrpm.Ports) :
    Qrpm.privateWin p a ≤
      (avg fun P : Word ↦ avg fun T : Table ↦ avg fun π : Qrpm.Permutation ↦
        flag (¬ Bad p (Qrpm.publicH π) P T) * avg fun R : Bases ↦
          win (rpmAction π) (detached p (Qrpm.publicH π) P T R) a) + qrpmWotsBad p := by
  unfold Qrpm.privateWin qrpmWotsBad
  rw [← avg_add]
  refine avg_mono fun P ↦ ?_
  rw [← avg_add]
  refine avg_mono fun T ↦ ?_
  rw [avg_comm, ← avg_add]
  refine avg_mono fun π ↦ ?_
  by_cases hb : Bad p (Qrpm.publicH π) P T
  · rw [flag_true hb, flag_false (not_not.mpr hb), zero_mul, zero_add]
    exact avg_le fun R ↦ Compare.win_le_one _ _ _
  · rw [flag_true hb, flag_false hb, one_mul, add_zero]

end leanSphincs.QuantumGame.StaticWave.Wots

end
