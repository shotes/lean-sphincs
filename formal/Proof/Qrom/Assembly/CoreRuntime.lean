module

public import Proof.Qrom.Assembly.CoreGame
public import Proof.Qrom.Tables
public import Proof.Quantum.Hybrid.Empty

@[expose] public section

/-! # The private interface game in the compressed oracle runtime

`Qrom.privateWin p b` is exactly the average over the private material `P`, `T`, `R` of the
winning mass of the read-port game program `gameQ p b P T R` in runtime 1
(`spongeHardwiredReadRuntime DigestResponse Address W₀ m₀`):

* with nothing hardwired (`privateWin_eq_runtime1`): the compressed database of `H` started
  empty, the honest key generation, signing and verification reading it through the classical read
  ports;
* for any family of lazy tables `Tg P T` of the honest hash cells (`privateWin_eq_runtime1_table`):
  the average over uniform table values `v` of runtime 1 started with the cells of `v` hardwired to
  `v` (`LazyTable.hwOf`).

Both are equalities, for every adversary, every memory type and initial memory, with no cutoff,
window or budget hypothesis. The proof: runtime 1 is the average over uniform functions `t` of the
fixed-function read runtime (`Quantum.Sponge.read_port_eq_classical_read`), where `gameQ` is the
private game at `(overwrite W₀ t).1` (`evalDist₂_gameQ`); the hardwired cells of `v` give the
functions `fill v v H`, uniform on average over `v` (`Qrom.avg_fill`). -/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge MeasureTheory
  Stopped Spec Private
open scoped ENNReal

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The winning event of the game program: verdict `true` on a fresh output. -/
def Won : Set (Output × Bool) := {z | z.2 = true ∧ fresh z.1}

/-- The winning mass of the game program in runtime 1 started at `(∅, W₀, m₀)`. -/
noncomputable def runtime1Win (W₀ : Hw DigestResponse Address) (m₀ : M) (p : Profile)
    (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) : ℝ≥0∞ :=
  letI : MeasurableSpace (Output × Bool) := ⊤
  (spongeHardwiredReadRuntime DigestResponse Address W₀ m₀).evalDist₂ .instruments
    (gameQ (M := M) p b P T R) (SubState.basis ()) Won

/-- **Runtime 1 is the average of the private game over the overwritten functions.** -/
theorem runtime1Win_eq (W₀ : Hw DigestResponse Address) (m₀ : M) (p : Profile)
    (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) :
    runtime1Win W₀ m₀ p b P T R =
      avg fun t : (Address → DigestResponse) × (DigestResponse → Address) ×
          (DigestResponse → Address) ↦
        win (hAct (overwrite W₀ t).1) (detached p (publicH (overwrite W₀ t).1) P T R) b := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  unfold runtime1Win
  rw [QuantumRuntime.evalDist₂_eq_evalDistMap]
  erw [read_port_eq_classical_read]
  rw [avg, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ← QuantumRuntime.evalDist₂_eq_evalDistMap]
  exact congrArg _ (evalDist₂_gameQ t W₀ m₀ p b P T R)

/-- Averaging over the unused `k`, `k'` of the function triples. -/
theorem avg_triple (f : (Address → DigestResponse) → ℝ≥0∞) :
    (avg fun t : (Address → DigestResponse) × (DigestResponse → Address) ×
        (DigestResponse → Address) ↦ f t.1) = avg f := by
  rw [avg_prod]
  exact avg_congr fun H ↦ avg_const (f H)

/-- Reorder the averages of `privateWin`: private material outside, `H` inside. -/
theorem privateWin_eq_inner (p : Profile) (b : Adversary OnlyH) :
    privateWin p b = avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun H : Digests ↦
      win (hAct H) (detached p (publicH H) P T R) b := by
  unfold privateWin
  rw [avg_comm]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  refine avg_congr fun T ↦ ?_
  rw [avg_comm]

/-- **The private interface game in the compressed oracle runtime.** Runtime 1 with nothing
hardwired: the compressed database of `H` started empty. -/
theorem privateWin_eq_runtime1 (m₀ : M) (p : Profile) (b : Adversary OnlyH) :
    privateWin p b = avg fun P ↦ avg fun T ↦ avg fun R ↦
      runtime1Win (hwEmpty (X := DigestResponse) (Z := Address)) m₀ p b P T R := by
  rw [privateWin_eq_inner]
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ ?_
  rw [runtime1Win_eq]
  exact (avg_triple fun H ↦ win (hAct H) (detached p (publicH H) P T R) b).symm

/-- The function seen against the hardwired cells of the table values `v`. -/
theorem overwrite_hwOf {Pos : Type} (Tg : LazyTable Pos Address DigestResponse)
    (v : Pos → DigestResponse)
    (t : (Address → DigestResponse) × (DigestResponse → Address) × (DigestResponse → Address)) :
    (overwrite (Tg.hwOf v) t).1 = Tg.fill v v t.1 :=
  rfl

/-- **The private interface game in runtime 1 with the honest table hardwired.** For any family
of lazy tables of hash cells, `privateWin` is the average over the private material and uniform
table values `v` of runtime 1 started with the cells of `v` hardwired to `v`. -/
theorem privateWin_eq_runtime1_table {Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (Tg : Word → Table → LazyTable Pos Address DigestResponse) (m₀ : M) (p : Profile)
    (b : Adversary OnlyH) :
    privateWin p b = avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v : Pos → DigestResponse ↦
      runtime1Win ((Tg P T).hwOf v) m₀ p b P T R := by
  rw [privateWin_eq_inner]
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ ?_
  rw [avg_fill (Tg P T)]
  refine avg_congr fun v ↦ ?_
  rw [runtime1Win_eq]
  exact (avg_triple fun H ↦ win (hAct ((Tg P T).fill v v H))
    (detached p (publicH ((Tg P T).fill v v H)) P T R) b).symm

end leanSphincs.QuantumGame.Qrom.Assembly
