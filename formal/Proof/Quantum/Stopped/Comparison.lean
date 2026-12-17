module

public import Proof.Quantum.Stopped.Prior
public import Proof.Quantum.Stopped.Projection
public import Proof.Quantum.Stopped.GradesPrior

@[expose] public section

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

namespace leanSphincs.QuantumGame.Stopped.Prior

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
open _root_.Quantum.Sponge Grades

variable {S : QuantumOracleSpec.{0,0}} {L : LocalSig.{0,0}} {X : QReg → Type}
  {D A : QReg} {Λ : Type}

/-- A purified, private base draw in a signing instrument. The base is tagged on the
output of the dilation, not sent to the adversary. Off-record equality is pointwise
on columns, so there is no measurement of the input database. -/
structure OffRecord {J O α : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (U W : α → Matrix O J ℂ) (bad : Base → Set J) where
  left : Base → α → Matrix O J ℂ
  right : Base → α → Matrix O J ℂ
  tag : O → Base
  tag_left : ∀ b r o j, left b r o j ≠ 0 → tag o = b
  tag_right : ∀ b r o j, right b r o j ≠ 0 → tag o = b
  tni_left : ∀ b (T : Finset α), (1 - ∑ r ∈ T, (left b r)ᴴ * left b r).PosSemidef
  tni_right : ∀ b (T : Finset α), (1 - ∑ r ∈ T, (right b r)ᴴ * right b r).PosSemidef
  agree : ∀ b r o j, j ∉ bad b → left b r o j = right b r o j
  c : ℝ
  uniform : c ^ 2 = (Fintype.card Base : ℝ)⁻¹
  real : ∀ r, U r = ∑ b, (c : ℂ) • left b r
  ideal : ∀ r, W r = ∑ b, (c : ℂ) • right b r

def touched (addr : ∀ i, S.In i × D → Base → Λ) (rec : ∀ i, S.In i × D → Finset Λ)
    (len : ℕ) (i : S.Port) (b : Base) : Set (S.In i × D) :=
  {a | ∃ d ∈ rec i a, d ∈ window (addr i a) b len}

/-- The prior-window loss on a measured event, with independent all-path budgets for
signing and grade growth. The only incidence hypothesis is on a single basis state;
the adaptive workspace and its mass can otherwise be arbitrary. -/
theorem compare (I : L.Interp) (σ₀ : SubState D)
    {s₀ s₁ : ∀ i, SubInstrument (S.In i × D) (S.Out i × D) (S.Result i)}
    {U W : ∀ i, S.Result i → Matrix (S.Out i × D) (S.In i × D) ℂ}
    (hU : ∀ i r, (s₀ i).branch r = MatrixMap.conj (U i r))
    (hW : ∀ i r, (s₁ i).branch r = MatrixMap.conj (W i r))
    (cmp : S.Port → Bool) (same : ∀ i, cmp i = false → ∀ r, U i r = W i r)
    (addr : ∀ i, S.In i × D → Base → Λ) (rec : ∀ i, S.In i × D → Finset Λ)
    (inj : ∀ i, cmp i = true → ∀ a, Function.Injective (addr i a))
    (p : Spec.Profile) (split : ∀ i, cmp i = true →
      OffRecord (U i) (W i) (touched (S := S) addr rec (limit p) i))
    (g : D → ℕ) (cost : S.Port → ℕ) (growth : Growth (QuantumRuntime.mk D σ₀ s₀) g cost)
    {k : ℕ} (inc : ∀ i, cmp i = true → ∀ a, (rec i a).card ≤ k * g a.2)
    (x : QuantumComp L S X A) {s q : ℕ}
    (hx : IFreeM.IsChargeBound x (portCharge fun i ↦ if cmp i then 1 else 0) s)
    (hq : IFreeM.IsChargeBound x (portCharge cost) q) (ρ : SubState A) {t : ℕ}
    (init : QuerySupportedOn (fun a : A × D ↦ g a.2) (Set.Iic t) (ρ.matrix ⊗ₖ σ₀.matrix))
    {γ : Type} [MeasurableSpace γ] (f : (Σ u, X u) → γ) {E : Set γ} (hE : MeasurableSet E) :
    (QuantumRuntime.mk D σ₀ s₁).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (QuantumRuntime.mk D σ₀ s₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        priorBudget s (k * (t + q)) (limit p) := by
  classical
  let bad := touched (S := S) addr rec (limit p)
  let w := fun (i : S.Port) (σ : Matrix (S.In i × D) (S.In i × D) ℂ) ↦
    avg fun b ↦ diagMass (bad i b) σ
  rw [priorBudget_eq]
  refine rpow_inv_two_evalDistMap_le_proj_of_callWeight_le I σ₀ hU hW same
    (w := w) ?_ x hx ρ (fun n _ ↦ ?_) f hE
  · intro i hi σ hσ
    let d := split i hi
    exact krausWeight_sub_le_avg i d.left d.right d.tag d.tag_left d.tag_right d.tni_left d.tni_right
      (bad i) d.agree d.c d.uniform d.real d.ideal hσ
  · have h : ∀ i, (!cmp i) = false → ∀ σ : Matrix (S.In i × D) (S.In i × D) ℂ,
        σ.PosSemidef → QuerySupportedOn (fun a ↦ g a.2) (Set.Iic (t + q)) σ →
        w i σ ≤ priorRate (k * (t + q)) (limit p) * ENNReal.ofReal σ.trace.re := by
      intro i hi σ hσ hs
      have hc : cmp i = true := by simpa using hi
      refine avg_diagMass_window_le_adaptive (addr i) (inj i hc) (rec i) _ hσ fun a ha ↦ ?_
      have hn : σ a a ≠ 0 := by intro he; simp [he] at ha
      exact (inc i hc a).trans (Nat.mul_le_mul_left k (hs a a hn).1)
    refine (nth_le I growth (fun i ↦ !cmp i) w h x hq le_rfl (ρ.prod σ₀).posSemidef init n).trans ?_
    exact (mul_le_mul_right (ENNReal.ofReal_le_one.2 (ρ.prod σ₀).trace_re_le_one) _).trans_eq
      (mul_one _)

end leanSphincs.QuantumGame.Stopped.Prior
