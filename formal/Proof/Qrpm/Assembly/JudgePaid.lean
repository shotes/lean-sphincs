module

public import Proof.Qrpm.Assembly.JudgeCreditBound
public import Proof.Qrpm.Assembly.ShadowResidual

@[expose] public section

/-!
# The paid part of the QRPM judge

`paid … o ρ` is the winning weight of the judge on `o` projected off the actual contact
`contactJ`. The pruned game is at most the award of `paid` plus the contact residual
(`prunedWith_le_paid_add`), and `paid` is bounded by `judge_credit_shadow` (`paid_le_shadow`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
  _root_.Quantum.QuantumRuntime Qrom.Assembly.JudgeLeaf FixedSplit
open scoped Classical ENNReal Kronecker ComplexOrder

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- **The paid effect**: the winning weight of the judge on `o` off the actual contact. -/
noncomputable def paid (o : Output) (ρ : SubState (U × Store p M)) : ℝ≥0∞ :=
  letI := p.params
  ∑' r, Cut.wt (Cut.retain {x | x.2 ∉ contactJ (M := M) π p P T y f}
    (((oracle p m₀).run₂ .instruments (judge π p P T y f uv o)).post ρ r)) * Won.indicator 1 r

/-- A projected weight scaled by at most one is a payoff. -/
theorem payoff_retain_mul {A : Type} {iA : Fintype A} {dA : DecidableEq A} (G : Set A)
    (c : ℝ≥0∞) (hc : c ≤ 1) : Cut.Payoff (fun τ : SubState A ↦ Cut.wt (Cut.retain G τ) * c) := by
  have h := Cut.Payoff.restrict (f := Cut.wt) ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩ G
  refine ⟨?_, fun τ ↦ ?_⟩
  · have hw := h.weight.mul c
    simp only [mul_comm c] at hw
    exact hw
  · calc Cut.wt (Cut.retain G τ) * c ≤ Cut.wt (Cut.retain G τ) * 1 := by gcongr
      _ ≤ Cut.wt τ := by rw [mul_one]; exact h.le τ

theorem paid_payoff (o : Output) : Cut.Payoff (paid π p P T y f uv m₀ o) := by
  delta paid
  exact Cut.Payoff.instrument _ _ fun r ↦ payoff_retain_mul _ _ (by
    by_cases hr : r ∈ Won <;> simp [hr])

/-- The weight splits along a set and its complement (with independent decidability). -/
theorem wt_le_split2 {A : Type} {iA : Fintype A} {d1 d2 : DecidableEq A} (G H : Set A)
    (hGH : Gᶜ = H) (σ : SubState A) :
    Cut.wt σ ≤ Cut.wt (@Cut.retain A iA d1 G σ) + Cut.wt (@Cut.retain A iA d2 H σ) := by
  subst hGH
  rw [@Cut.wt_retain A iA d1 G σ, @Cut.wt_retain A iA d2 Gᶜ σ, diagMass, diagMass,
    ← Finset.sum_add_distrib]
  simp only [Set.indicator_self_add_compl_apply]
  rw [Cut.wt, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum]
  exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    (Complex.le_def.mp (σ.posSemidef.diag_nonneg (i := a))).1).le

/-- The winning mass of the judge is the paid part plus the contact weight. -/
theorem judge_le_paid_add (o : Output) (ρ : SubState (U × Store p M)) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    ((oracle p m₀).run₂ .instruments (judge π p P T y f uv o)).outcomeMeasure ρ Won ≤
      paid π p P T y f uv m₀ o ρ + contactPay π p P T y f uv m₀ o ρ := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  erw [DSubInstrument.outcomeMeasure_apply _ _ (MeasurableSpace.measurableSet_top)]
  delta paid contactPay keepPay
  rw [← tsum_add]
  refine tsum_le_tsum fun r ↦ ?_
  by_cases hr : r ∈ Won
  · simp only [Set.indicator_of_mem hr, Pi.one_apply, mul_one]
    refine le_trans (le_of_eq rfl) (wt_le_split2 _ _ ?_
      (((oracle p m₀).run₂ .instruments (judge π p P T y f uv o)).post ρ r))
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact Iff.rfl
  · simp only [Set.indicator_of_notMem hr, mul_zero, zero_add]
    exact zero_le

/-- **The pruned game is at most the award of the paid part plus the contact residual.** -/
theorem prunedWith_le_paid_add (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (ρ : SubState (U × Store p M)) :
    letI := p.params
    prunedWith π p P T y f us uv m₀ b G ρ ≤
      Cut.award id (oracle p m₀) (world p T y f) (issue π p P T us) G
          (paid π p P T y f uv m₀) (user π p P T y b) (fun _ ↦ none) ρ +
        residual π p P T y f us uv m₀ b G ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  exact Cut.pruned_le_awards id (oracle p m₀) (world p T y f) (issue π p P T us) G
    (paid π p P T y f uv m₀) (judge π p P T y f uv) Won (contactPay π p P T y f uv m₀)
    (fun o σ ↦ judge_le_paid_add π p P T y f uv m₀ o σ) (user π p P T y b) (fun _ ↦ none) ρ

/-- **The paid part against the shadow event**, at memory-keeping verifier marks. -/
theorem paid_le_shadow (hπ : PermGood π 18) {F' : Hw X Z}
    {structTgt : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X →
      Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X → Bool}
    {d : letI := p.params; Multiset ForsPrice.View}
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop) (I : Store p M → Prop)
    (o : Output)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (Shadow.shadowBad π (2 ^ 79) F' structTgt covTail d ∪
          contactJ (M := M) π p P T y f) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic (2 ^ 72)) ρ.matrix) :
    letI := p.params
    paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (Shadow.shadowBad π (2 ^ 79) F' structTgt covTail d) ρ)
        (6 * Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) d * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12)
        ((2 ^ 42)⁻¹) :=
  judge_credit_shadow π p P T y f m₀ o hπ (contactJ (M := M) π p P T y f) Inv I hx ρ hs hg

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
