module

public import Proof.Quantum.Stopped.Bridge
public import Proof.Quantum.Games.Observe
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Proof.Quantum.Bounds.Common

@[expose] public section

/-!
# The static window condition at the private material

`Stopped.Digest.detached` evaluates the private game of `Private.detached` as the stopped scan
(`scanWin`) under the static window condition `Good` of the fixed public pair: every message and
every start reach a landing `H_msg` output within `Stopped.limit p` consecutive randomizers, for
the actual `H_msg` of the game and the actual root of the honest key computed from it.

Off `Good` the win is at most `1`, so the private win is at most the flagged scan plus the
probability of `¬ Good` (`avg_win_le`); `Good` holds outright for the automated profile
(`good_automated`). The model-specific bad probabilities are in `WindowsQrom` and `WindowsQrpm`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private _root_.Quantum

/-- The static window condition of `Stopped.Digest.detached`, at the honest key's actual root. -/
def Good (p : Profile) (H : Hash) (P : Word) (T : Table) : Prop :=
  leanSphincs.Quantum.Windows.WindowHit (hashes H P zeros T) P.toList (Stopped.root p H P T) p.b (Stopped.limit p)

/-- The stopped-scan value of `Stopped.Digest.detached`. -/
noncomputable def scanWin {I : Type} {Rg : I → QReg} (p : Profile) (H : Hash) (P : Word)
    (T : Table) (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) : ℝ≥0∞ :=
  let h := Private.detached p H P T (fun _ ↦ Vector.replicate 20 0)
  ∑' o, flag (h.verify o.1 = true ∧ fresh o) * memoWeight O h.pk a o *
    (Stopped.Digest.engine p H P T id).check (Stopped.start (Stopped.Digest.read p H P T)) o.2

/-- `Stopped.Digest.detached` under `Good`. -/
theorem avg_winOf_eq {I : Type} {Rg : I → QReg} (p : Profile) {H : Hash}
    (len : ∀ x, (H x).length = 32) (P : Word) (T : Table) (hg : Good p H P T)
    (O : QuantumRuntime (directSpec Rg)) (a : Adversary Rg) :
    avg (fun R ↦ winOf O (Private.detached p H P T R) a) = scanWin p H P T O a :=
  Stopped.Digest.detached p H P T len hg O a

/-- The automated window always holds. -/
theorem good_automated (H : Hash) (P : Word) (T : Table) : Good .automated H P T :=
  Stopped.windowHit_limit_automated _ _ _

/-- The root of the honest key has `N` bytes. -/
theorem length_root (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32) (P : Word)
    (T : Table) : (Stopped.root p H P T).length = N :=
  (Stopped.key_spec p len P T Stopped.zeroBases).2.2.2.2.2

/-- `WindowHit` reads only `keccak256`. -/
theorem windowHit_congr {X Y : Hashes Id} (h : ∀ x, X.keccak256 x = Y.keccak256 x)
    {P root : Bytes} {b L : ℕ} :
    leanSphincs.Quantum.Windows.WindowHit X P root b L ↔ leanSphincs.Quantum.Windows.WindowHit Y P root b L := by
  simp only [leanSphincs.Quantum.Windows.windowHit_iff, h]

/-- **The private win at fixed `H, P, T`**: the flagged stopped scan plus the window failure. -/
theorem avg_win_le {I : Type} {Rg : I → QReg} (p : Profile) {H : Hash}
    (len : ∀ x, (H x).length = 32) (P : Word) (T : Table) (A : Action Rg) (a : Adversary Rg) :
    avg (fun R ↦ win A (Private.detached p H P T R) a) ≤
      flag (Good p H P T) * scanWin p H P T (unitaryOracle A) a + flag (¬ Good p H P T) := by
  by_cases hg : Good p H P T
  · rw [flag_true hg, flag_false (not_not.mpr hg), one_mul, add_zero]
    exact (avg_winOf_eq p len P T hg (unitaryOracle A) a).le
  · rw [flag_false hg, flag_true hg, zero_mul, zero_add]
    exact avg_le fun R ↦ Compare.win_le_one A _ a

/-- The automated private win at fixed `H, P, T` is the stopped scan. -/
theorem avg_win_automated {I : Type} {Rg : I → QReg} {H : Hash} (len : ∀ x, (H x).length = 32)
    (P : Word) (T : Table) (A : Action Rg) (a : Adversary Rg) :
    avg (fun R ↦ win A (Private.detached .automated H P T R) a) =
      scanWin .automated H P T (unitaryOracle A) a :=
  avg_winOf_eq .automated len P T (good_automated H P T) (unitaryOracle A) a

/-! ### Averages and probabilities -/

/-- An average of a flag is the probability under a uniform sample. -/
theorem avg_flag_eq {T : Type} [Fintype T] [SampleableType T] (E : T → Prop) :
    avg (fun t ↦ flag (E t)) = Pr{let t ← $ᵗ T}[E t] := by
  classical
  rw [SampleableType.prEvent_uniformSample, avg, div_eq_mul_inv, mul_comm]
  congr 1
  simp only [flag]
  rw [Finset.sum_boole]

/-- A finite average of values below `c` is below `c`. -/
theorem avg_lt {T : Type} [Fintype T] [Nonempty T] {f : T → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ t, f t < c) : avg f < c := by
  obtain ⟨t, ht⟩ := Finite.exists_max f
  exact (avg_le ht).trans_lt (h t)

end leanSphincs.QuantumGame.StaticWave
