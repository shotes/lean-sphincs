module

public import Proof.Qrpm.Assembly.CoreGame
public import Proof.Quantum.Hybrid.Empty

@[expose] public section

/-! # Equal laws against fixed functions

* `permRead π s`: one classical evaluation of `spongePerm (overwrite W t) π` at `s` by three read
  ports (`k`, then `k'`, then `h`) around the local `π`; `readsFrom_permRead`.
* `evalDist₂_eq_of_intertwines`: intertwined runs of two programs over two signatures, a
  trace-preserving `V` and matching initial states give equal outcome laws.
* `gameOf`: key generation, the translated adversary and the verifier, all over runtime 1's
  ports. `winOf_eq_gameOf`: if the three classical parts return the honest values with certainty
  on the block, its law of `(verified, fresh)` against `spongeFnReadRuntime t W₀ m₀` is the
  winning mass against the oracles of `overwrite W₀ t`. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom IPFunctor Matrix Stopped
open scoped Kronecker
open MeasureTheory

section equal

variable {s₁ s₂ : QuantumOracleSpec.{0, 0}} {R₁ : QuantumRuntime s₁} {R₂ : QuantumRuntime s₂}
  {A B : QReg} {α : Type}

/-- **Intertwined programs have equal laws.** -/
theorem evalDist₂_eq_of_intertwines [MeasurableSpace α] (V : MatrixMap R₁.D R₂.D) (hV : V.IsTP)
    (hinit : V R₁.init.matrix = R₂.init.matrix) (x₁ : QComp s₁ A B α) (x₂ : QComp s₂ A B α)
    (h : DSubInstrument.Intertwines (V.amplifyLeft A) (fun _ ↦ V.amplifyLeft B)
      (R₁.run₂ .instruments x₁) (R₂.run₂ .instruments x₂)) (ρ : SubState A) :
    R₂.evalDist₂ .instruments x₂ ρ = R₁.evalDist₂ .instruments x₁ ρ := by
  refine DSubInstrument.outcomeMeasure_congr fun a ↦ ?_
  change ((R₂.run₂ .instruments x₂).branch a (ρ.matrix ⊗ₖ R₂.init.matrix)).trace =
    ((R₁.run₂ .instruments x₁).branch a (ρ.matrix ⊗ₖ R₁.init.matrix)).trace
  rw [← hinit, ← MatrixMap.amplifyLeft_kronecker, ← LinearMap.comp_apply, h a,
    LinearMap.comp_apply, ← MatrixMap.trace_traceRight, ← LinearMap.comp_apply,
    MatrixMap.traceRight_comp_amplifyLeft hV, MatrixMap.trace_traceRight]

end equal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

theorem isTP_blockAt (W : Hw X Z) (m : M) : (blockAt W m).IsTP := by
  refine MatrixMap.isTP_conj ?_
  ext ⟨⟩ ⟨⟩
  simp [blockCol, rowAt, Matrix.mul_apply, conjTranspose_apply]

theorem blockAt_init (W : Hw X Z) (m : M) :
    blockAt W m (SubState.basis ()).matrix = (SubState.basis (((), W, m) : Unit × Hw X Z × M)).matrix := by
  ext a b
  simp only [blockAt, MatrixMap.conj_apply, blockCol, SubState.basis]
  by_cases ha : a = ((), W, m) <;> by_cases hb : b = ((), W, m) <;>
    simp [rowAt, Matrix.mul_apply, conjTranspose_apply, ha, hb, eq_comm]

variable [AddCommGroup X] [AddCommGroup Z]

/-- The memory update that keeps the memory. -/
def keepR {Y : Type} (m : M) (_ : Option Y) : M := m

/-- **One permutation call by three reads**: `k` at the rate, the local `π`, `k'` at the new
rate, `h` at the new capacity. -/
noncomputable def permRead (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z) :
    QComp (hwReadSpec X Z M) B B (X × Z) :=
  (readCall (.readK s.1 keepR) B).bind fun r₁ ↦
    (readCall (.readK' (π (s.1, s.2 + r₁.1.getD 0)).1 keepR) B).bind fun r₂ ↦
      (readCall (.readH ((π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0) keepR) B).map fun r₃ ↦
        ((π (s.1, s.2 + r₁.1.getD 0)).1 + r₃.1.getD 0, (π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)

theorem spongePerm_apply (u : (Z → X) × (X → Z) × (X → Z)) (π : Equiv.Perm (X × Z)) (s : X × Z) :
    spongePerm u π s = ((π (s.1, s.2 + u.2.1 s.1)).1 + u.1 ((π (s.1, s.2 + u.2.1 s.1)).2 +
      u.2.2 (π (s.1, s.2 + u.2.1 s.1)).1), (π (s.1, s.2 + u.2.1 s.1)).2 +
      u.2.2 (π (s.1, s.2 + u.2.1 s.1)).1) := by
  simp [spongePerm, Equiv.Perm.mul_apply]

theorem readsFrom_permRead (t : (Z → X) × (X → Z) × (X → Z)) (W₀ W : Hw X Z) (m₀ m : M)
    (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z) :
    ReadsFrom t W₀ m₀ W m m (permRead π B s) (spongePerm (overwrite W t) π s) := by
  rw [spongePerm_apply]
  exact (readsFrom_readCall m _ B).bind ((readsFrom_readCall m _ B).bind
    ((readsFrom_readCall m _ B).map _))

/-! ## The game over runtime 1's ports -/

/-- **The game over runtime 1's ports**: key generation, the translated adversary on the
announced key, the verifier; the returned flag is the verifier's. -/
noncomputable def gameOf {κ : Type} (kq : QComp (hwReadSpec X Z M) U U κ) (pkOf : κ → PK)
    (sgn : κ → Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    (vq : κ → F → QComp (hwReadSpec X Z M) U U Bool) (b : Adversary (spongeIn X Z)) :
    QComp (hwReadSpec X Z M) U U (Output × Bool) :=
  kq.bind fun k ↦ QuantumComp₂.bind
    (readSigns (sgn k) (logged (b (pkOf k))) : QComp (hwReadSpec X Z M) U U Output) fun o ↦
      (vq k o.1).map fun v ↦ (o, v)

/-- A program with a certain result on the block is replaced by its result. -/
theorem ReadsFrom.branch_bind {t : (Z → X) × (X → Z) × (X → Z)} {W₀ W : Hw X Z} {m₀ m m' : M}
    {B C : QReg} {α β : Type} {x : QComp (hwReadSpec X Z M) B B α} {a₀ : α}
    (hx : ReadsFrom t W₀ m₀ W m m' x a₀) (k : α → QComp (hwReadSpec X Z M) B C β) (c : β) :
    ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (x.bind k)).branch c ∘ₗ
        (blockAt W m).amplifyLeft B =
      ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (k a₀)).branch c ∘ₗ
        (blockAt W m').amplifyLeft B := by
  refine LinearMap.ext fun ρ ↦ ?_
  have h₀ : ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a₀
      ((blockAt W m).amplifyLeft B ρ) = (blockAt W m').amplifyLeft B ρ :=
    LinearMap.congr_fun hx.1 ρ
  have h₁ : ∀ a ≠ a₀, ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments x).branch a
      ((blockAt W m).amplifyLeft B ρ) = 0 := fun a ha ↦ LinearMap.congr_fun (hx.2 a ha) ρ
  change ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (x.bind k)).branch c
      ((blockAt W m).amplifyLeft B ρ) =
    ((spongeFnReadRuntime X Z t W₀ m₀).run₂ .instruments (k a₀)).branch c
      ((blockAt W m').amplifyLeft B ρ)
  rw [QuantumRuntime.run₂_bind]
  erw [DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single a₀ fun a ha ↦ by erw [h₁ a ha, map_zero]]
  erw [h₀]

theorem evalDist₂_map_apply {s : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime s) {A B : QReg}
    {α γ : Type} (g : α → γ) (x : QComp s A B α) (ρ : SubState A) (S : Set γ) :
    (letI : MeasurableSpace γ := ⊤; R.evalDist₂ .instruments (x.map g) ρ S) =
      (letI : MeasurableSpace α := ⊤; R.evalDist₂ .instruments x ρ (g ⁻¹' S)) := by
  let _ : MeasurableSpace γ := ⊤
  let _ : MeasurableSpace α := ⊤
  rw [QuantumRuntime.evalDist₂_map_eq_evalDistMap, QuantumRuntime.evalDist₂_eq_evalDistMap]
  unfold QuantumRuntime.evalDistMap
  rw [Measure.sum_apply _ MeasurableSpace.measurableSet_top,
    Measure.sum_apply _ MeasurableSpace.measurableSet_top]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top,
    smul_eq_mul]
  rfl

/-- **The game over runtime 1's ports has the winning law** against fixed functions. -/
theorem winOf_eq_gameOf (t : (Z → X) × (X → Z) × (X → Z)) (W₀ : Hw X Z) (m₀ : M) {κ : Type}
    (kq : QComp (hwReadSpec X Z M) U U κ) (pkOf : κ → PK)
    (sgn : κ → Req → ∀ B : QReg, QComp (hwReadSpec X Z M) B B Resp)
    (vq : κ → F → QComp (hwReadSpec X Z M) U U Bool) (b : Adversary (spongeIn X Z)) (h : Honest)
    (k₀ : κ) (hpk : pkOf k₀ = h.pk) (hk : ReadsFrom t W₀ m₀ W₀ m₀ m₀ kq k₀)
    (hs : ∀ m B, ReadsFrom t W₀ m₀ W₀ m₀ m₀ (sgn k₀ m B) (h.sign m))
    (hv : ∀ f, ReadsFrom t W₀ m₀ W₀ m₀ m₀ (vq k₀ f) (h.verify f)) :
    winOf (fnOracle' (overwrite W₀ t)) h b =
      (letI : MeasurableSpace (Output × Bool) := ⊤
      (spongeFnReadRuntime X Z t W₀ m₀).evalDist₂ .instruments (gameOf kq pkOf sgn vq b)
        (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
  set O := fnOracle' (overwrite W₀ t)
  set Rr := spongeFnReadRuntime X Z t W₀ m₀
  set V := blockAt (M := M) W₀ m₀
  let g : Output → Output × Bool := fun o ↦ (o, h.verify o.1)
  have hw : winOf O h b = (letI : MeasurableSpace (Output × Bool) := ⊤
      (runtimeOf O h.sign).evalDist₂ .instruments ((logged (b h.pk)).map g)
        (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}) := by
    rw [evalDist₂_map_apply]
    rfl
  rw [hw]
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine congrArg (fun μ ↦ μ {x : Output × Bool | x.2 = true ∧ fresh x.1})
    (evalDist₂_eq_of_intertwines (R₁ := runtimeOf O h.sign) (R₂ := Rr) V (isTP_blockAt W₀ m₀)
      (blockAt_init W₀ m₀) _ _ (fun c ↦ ?_) _).symm
  have hG : DSubInstrument.Intertwines (V.amplifyLeft U) (fun _ ↦ V.amplifyLeft U)
      ((runtimeOf O h.sign).run₂ .instruments ((logged (b h.pk)).map g))
      (Rr.run₂ .instruments (QuantumComp₂.bind (readSigns (sgn k₀) (logged (b (pkOf k₀))) :
        QComp (hwReadSpec X Z M) U U Output) fun o ↦ (vq k₀ o.1).map fun v ↦ (o, v))) := by
    have e1 : (runtimeOf O h.sign).run₂ .instruments ((logged (b h.pk)).map g) =
        ((runtimeOf O h.sign).run₂ .instruments (logged (b h.pk))).bind fun o ↦
          SubInstrument.pure (g o) := by
      rw [QuantumComp₂.map_eq_bind_pure, QuantumRuntime.run₂_bind]
      simp only [QuantumRuntime.run₂_pure]
    have e2 := QuantumRuntime.run₂_bind Rr .instruments (readSigns (sgn k₀) (logged (b (pkOf k₀))) :
        QComp (hwReadSpec X Z M) U U Output) fun o ↦ (vq k₀ o.1).map fun v ↦ (o, v)
    rw [e1, e2, hpk]
    exact (intertwines_readSigns t W₀ m₀ h.sign (sgn k₀) hs (logged (b h.pk))).bind fun o ↦
      ReadsFrom.intertwines t W₀ m₀ ((hv o.1).map fun v ↦ (o, v))
  exact (ReadsFrom.branch_bind hk _ c).trans (hG c)

end leanSphincs.QuantumGame.Qrpm.Core
