module

public import Proof.Quantum.StaticWave.AdaptiveCut
public import Proof.Quantum.StaticWave.Stage

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private GraphSigner MeasureTheory _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  {g : R.D → ℕ} {κ : (recHwSpec X Z S M).Port → ℕ} {d c T : ℕ} {δ : ℝ≥0∞}

omit [MeasurableSpace β] in
/-- The record and local frame still execute. Only the classical choice of the next
command is resolved by the already sampled private values. -/
theorem fetch_bind (f : Fetch D α) (k : α → Stage X Z D M good A β) :
    realizeT v (f.next k) = QuantumComp₂.bind
      (realizeT v (f.next (fun _ ↦ QuantumComp₂.pure ()) : Stage X Z D M good A Unit))
      (fun _ ↦ realizeT v (k (f.get v))) := rfl

noncomputable def after (setup : QComp (recHwSpec X Z S M) A A Unit) (ρ : SubState (A × R.D)) :=
  (R.run₂ .instruments setup).post ρ ()

theorem with_setup (setup : QComp (recHwSpec X Z S M) A A Unit)
    (z : QComp (recHwSpec X Z S M) A C β) (ρ : SubState (A × R.D)) :
    (R.run₂ .instruments (setup.bind fun _ ↦ z)).outcomeMeasure ρ =
      (R.run₂ .instruments z).outcomeMeasure (after R setup ρ) := by
  rw [run₂_bind, DSubInstrument.outcomeMeasure_bind, Measure.sum_fintype, Fintype.sum_unique]
  rfl

theorem from_setup (hW : MeasurableSet W) (growth : Prior.Growth R g κ)
    (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ w m A, IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge κ) c)
    (hδ : ∀ (A : QReg) m (ρ : SubState (A × R.D)),
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic T) ρ.matrix →
        avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix) ≤ δ * wt ρ)
    (setup : QComp (recHwSpec X Z S M) A A Unit) {n : ℕ}
    (hsetup : IFreeM.IsChargeBound setup (portCharge κ) n)
    (x : QComp (spec (wires ports X Z)) A B α) {q s : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (hl : n + d*q + c*s ≤ T) (ρ : SubState (A × R.D))
    (hρ : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic 0) ρ.matrix) :
    avg (fun r ↦ (play ports R v sg suffix r x).outcomeMeasure (after R setup ρ) W) ^ (2⁻¹ : ℝ) ≤
      pruned ports R v sg suffix W G x (fun _ ↦ none) (after R setup ρ) ^ (2⁻¹ : ℝ) +
        s * δ ^ (2⁻¹ : ℝ) := by
  have hu := growth_run growth hsetup hρ ()
  rw [Nat.zero_add] at hu
  refine (adaptive ports R v sg suffix W G hW growth hd hc hδ x hq hs hl (fun _ ↦ none)
    (after R setup ρ) hu).trans (add_le_add le_rfl (mul_le_of_le_one_right zero_le ?_))
  exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (after R setup ρ).trace_re_le_one) (by norm_num)

end leanSphincs.QuantumGame.StaticWave.Cut
