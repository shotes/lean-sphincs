module

public import Proof.Quantum.Sanity.Embedding
import QuantumFoundations.SubInstrument.Relabel

/-! # Quantum programs that run as classical samplers

At a fixed permutation `σ`, a program `x` *agrees* with a classical sampler `p` when its run
against `permutationRuntime width σ` is the run of `p` with uniform coins (`runProb p`): the
same subinstrument, which reports each value with its classical probability and leaves the
held register untouched. Agreement is preserved by `pure` and `bind`, and holds for coins,
classical permutation calls, classical algorithms (`runClassical`) and basis rounds of the
superposition port. -/

@[expose] public section

namespace leanSphincs.QuantumSanity

open _root_.Quantum OracleComp Model.Quantum

variable {width : ℕ} {B : QReg} {α β : Type}

/-- At the permutation `σ`, the program `x` runs as the classical sampler `p`. -/
def Agrees (σ : Equiv.Perm Model.KeccakState)
    (x : QComp (QuantumRandomPermutationOracles width) B B α) (p : ProbComp α) : Prop :=
  (permutationRuntime width σ).run₂ .instruments x =
    (permutationRuntime width σ).run₂ .instruments
      (runProb (spec := QuantumRandomPermutationOracles width) (B := B) p)

/-- The answer of a classical permutation query at `σ`. -/
def answer (σ : Equiv.Perm Model.KeccakState) :
    Model.PermutationQuery Model.KeccakState → Model.KeccakState
  | .forward x => σ x
  | .inverse y => σ.symm y

theorem permutationImpl_inr (σ : Equiv.Perm Model.KeccakState)
    (q : Model.PermutationQuery Model.KeccakState) :
    Model.permutationImpl σ (.inr q) = pure (answer σ q) := by
  cases q <;> rfl

section runProb

variable {spec : QuantumOracleSpec.{0, 0}}

theorem runProb_pure (a : α) :
    runProb (spec := spec) (B := B) (pure a : ProbComp α) = QuantumComp₂.pure a :=
  rfl

theorem runProb_bind (p : ProbComp α) (q : α → ProbComp β) :
    runProb (spec := spec) (B := B) (p >>= q) =
      (runProb (spec := spec) (B := B) p).bind fun a ↦ runProb (spec := spec) (B := B) (q a) := by
  rw [runProb, simulateQ_bind]
  rfl

end runProb

variable {σ : Equiv.Perm Model.KeccakState}

theorem Agrees.pure (a : α) : Agrees (width := width) (B := B) σ (QuantumComp₂.pure a) (pure a) := by
  rw [Agrees, runProb_pure]

theorem Agrees.bind {x : QComp (QuantumRandomPermutationOracles width) B B α} {p : ProbComp α}
    {k : α → QComp (QuantumRandomPermutationOracles width) B B β} {q : α → ProbComp β}
    (hx : Agrees σ x p) (hk : ∀ a, Agrees σ (k a) (q a)) :
    Agrees σ (x.bind k) (p >>= q) := by
  rw [Agrees, QuantumRuntime.run₂_bind, hx, runProb_bind, QuantumRuntime.run₂_bind]
  exact congrArg _ (funext hk)

/-- A program agreeing with a fixed value, followed by a continuation agreeing at that value. -/
theorem Agrees.bind_pure {x : QComp (QuantumRandomPermutationOracles width) B B α} {a : α}
    {k : α → QComp (QuantumRandomPermutationOracles width) B B β} {q : ProbComp β}
    (hx : Agrees σ x (Pure.pure a)) (hk : Agrees σ (k a) q) : Agrees σ (x.bind k) q := by
  rw [Agrees, QuantumRuntime.run₂_bind, hx, runProb_pure, QuantumRuntime.run₂_pure,
    SubInstrument.pure_bind]
  exact hk

theorem Agrees.of_run₂_eq {x y : QComp (QuantumRandomPermutationOracles width) B B α}
    {p : ProbComp α} (h : (permutationRuntime width σ).run₂ .instruments x =
      (permutationRuntime width σ).run₂ .instruments y) (hy : Agrees σ y p) : Agrees σ x p :=
  h.trans hy

theorem Agrees.congr_right {x : QComp (QuantumRandomPermutationOracles width) B B α}
    {p p' : ProbComp α} (h : Agrees σ x p) (hp : p = p') : Agrees σ x p' :=
  hp ▸ h

theorem Agrees.map {x : QComp (QuantumRandomPermutationOracles width) B B α} {p : ProbComp α}
    (hx : Agrees σ x p) (f : α → β) :
    Agrees σ (x.bind fun a ↦ QuantumComp₂.pure (f a)) (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a ↦ Agrees.pure (f a)

theorem agrees_coin (n : ℕ) :
    Agrees (width := width) (B := B) σ (QComp.coinImpl _ B n)
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) := by
  rw [Agrees, runProb, simulateQ_spec_query]

/-- A classical permutation call returns its answer and leaves the held register untouched. -/
theorem run₂_callClassical (q : Model.PermutationQuery Model.KeccakState) :
    (permutationRuntime width σ).run₂ .instruments (callClassical (B := B) q) =
      SubInstrument.pure (answer σ q) := by
  have step : (permutationRuntime width σ).step (.inr q) =
      (SubInstrument.pure (answer σ q) : SubInstrument Unit Unit Model.KeccakState).frame Unit := by
    cases q <;> rfl
  have call : (permutationRuntime width σ).queryStep (A := B) (.inr q) B (Equiv.punitProd B).symm =
      ((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
        SubInstrument.pure (answer σ q) := by
    erw [QuantumRuntime.queryStep, step]
    change (SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.punitProd B).symm Unit)).bind
      (fun _ ↦ (((SubInstrument.pure (answer σ q) :
        SubInstrument Unit Unit Model.KeccakState).frame Unit).frame B).bind fun a ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit Unit B)).bind fun _ ↦
            SubInstrument.pure a) = _
    rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind,
      ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
    rfl
  have cancel : (((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
      (SubInstrument.relabel (Equiv.punitProd B)).frame Unit) = SubInstrument.pure () := by
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
    exact SubInstrument.relabel_refl
  erw [callClassical, QuantumRuntime.run₂_query_bind, call, SubInstrument.bind_assoc,
    SubInstrument.pure_bind (answer σ q), QuantumRuntime.run₂_act_bind,
    ← SubInstrument.bind_assoc, cancel, SubInstrument.pure_bind, QuantumRuntime.run₂_pure]

/-- **A classical algorithm run inside a quantum program** runs as the algorithm with `π` and
`π⁻¹` answered by `σ`. -/
theorem agrees_runClassical (x : OracleComp Model.RandomPermutationOracles α) :
    Agrees (width := width) (B := B) σ (runClassical x) (simulateQ (Model.permutationImpl σ) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => exact Agrees.pure a
  | query_bind t k ih =>
    have hL : runClassical (width := width) (B := B) (liftM (Model.RandomPermutationOracles.query t) >>= k) =
        (runClassical (liftM (Model.RandomPermutationOracles.query t))).bind
          fun u ↦ runClassical (k u) := by
      rw [runClassical, runClassical, simulateQ_bind]
      rfl
    rw [hL, simulateQ_bind, simulateQ_spec_query]
    cases t with
    | inl n =>
      refine Agrees.bind ?_ ih
      rw [runClassical, simulateQ_spec_query]
      exact agrees_coin n
    | inr q =>
      rw [permutationImpl_inr, pure_bind]
      rw [Agrees, QuantumRuntime.run₂_bind]
      erw [runClassical, simulateQ_spec_query]
      erw [run₂_callClassical, SubInstrument.pure_bind]
      exact ih (answer σ q)

/-- The zero answer register reads the answer after one round. -/
theorem zeroState_xor (v : Model.KeccakState) : zeroState.zipWith (· ^^^ ·) v = v := by
  ext i hi
  simp [zeroState]

theorem readAnswer_portPerm (hw : 0 < width) (q : Model.PermutationQuery Model.KeccakState) :
    readAnswer hw (portPerm σ (queryInput q)) portResult = answer σ q := by
  change ((permutationOracle width σ (fun _ ↦ querySlot q) : Fin width → Slot) ⟨0, hw⟩).2.2 =
    answer σ q
  cases q <;> simp [querySlot, permutationOracle, answer, zeroState_xor]

/-- **A basis round of the superposition port** runs as the classical answer of its query. -/
theorem agrees_callBasis (hw : 0 < width) (q : Model.PermutationQuery Model.KeccakState) :
    Agrees (B := B) σ
      (QComp.callBasis (spec := QuantumRandomPermutationOracles width) (.inl ()) B (queryInput q)
        (readAnswer hw)) (pure (answer σ q)) := by
  rw [Agrees, run₂_callBasis_inl, readAnswer_portPerm, runProb_pure, QuantumRuntime.run₂_pure]

/-- Sequencing agreeing programs agrees with sequencing their samplers. -/
theorem Agrees.pi {k : ℕ} {f : Fin k → QComp (QuantumRandomPermutationOracles width) B B α}
    {g : Fin k → ProbComp α} (h : ∀ i, Agrees σ (f i) (g i)) :
    Agrees σ (QComp.pi f) (Fin.mOfFn k g) := by
  induction k with
  | zero => exact Agrees.pure _
  | succ k ih =>
    rw [QComp.pi_succ, Fin.mOfFn]
    exact (h 0).bind fun a ↦ (ih fun i ↦ h i.succ).bind fun as ↦ Agrees.pure _

end leanSphincs.QuantumSanity
