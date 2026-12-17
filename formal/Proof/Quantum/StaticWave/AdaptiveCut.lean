module

public import Proof.Quantum.StaticWave.PrunedGame

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (hW : MeasurableSet W) {g : R.D → ℕ} {κ : (recHwSpec X Z S M).Port → ℕ}
  {d c T : ℕ} {δ : ℝ≥0∞}

include hW in
/-- Pruning before fresh requests costs the sum of their prior-window amplitudes.
Both budgets are all-path; the direct budget enters only through the reachable grade. -/
theorem adaptive (growth : Prior.Growth R g κ)
    (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ w m A, IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge κ) c)
    (hδ : ∀ (A : QReg) m (ρ : SubState (A × R.D)),
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic T) ρ.matrix →
        avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix) ≤ δ * wt ρ)
    (x : QComp (spec (wires ports X Z)) A B α) {q s l : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (hl : l + d*q + c*s ≤ T) (t : Memo) (ρ : SubState (A × R.D))
    (hρ : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic l) ρ.matrix) :
    avg (fun r ↦ (play ports R v sg suffix (memoFill t r) x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      pruned ports R v sg suffix W G x t ρ ^ (2⁻¹ : ℝ) + s * δ ^ (2⁻¹ : ℝ) * wt ρ ^ (2⁻¹ : ℝ) := by
  induction x using QuantumComp₂.inductionOn generalizing q s l t with
  | pure A a =>
    let p := (R.run₂ .instruments (suffix a)).outcomeMeasure ρ W
    change avg (fun _ : Bases ↦ p) ^ (2⁻¹ : ℝ) ≤ p ^ (2⁻¹ : ℝ) + _
    rw [avg_const]; exact le_self_add
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    simp only [play_prim ports R v sg suffix W hW]
    refine through ((LocalSig.Interp.instruments o).frame R.D) ρ _
      (fun b ↦ pruned ports R v sg suffix W G (k b) t
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) _ fun b ↦ ?_
    exact ih b suffix (hq.2 (ULift.up b)) (hs.2 (ULift.up b)) hl t _
      (QuerySupportedOn.amplify_snd (q := g) hρ _)
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have hq' : 1 ≤ q := hq.1
      have ht : d*q = d*(q-1)+d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq']
      let u := R.queryStep (.inl (.inl (.inl (ports i)))) E e
      simp only [play_query ports R v sg suffix W hW]
      refine through u ρ _ (fun r ↦ pruned ports R v sg suffix W G (k r) t (u.post ρ r)) _ fun r ↦ ?_
      refine ih r suffix (hq.2 (ULift.up r)) (hs.2 (ULift.up r)) ?_ t _ (growth.query (.inl (.inl (.inl (ports i)))) E e r hρ)
      change l + κ (.inl (.inl (.inl (ports i)))) + d * (q-1) + c*s ≤ T
      have := hd i
      omega
    | sign m =>
      have hs' : 1 ≤ s := hs.1
      have ht : c*s = c*(s-1)+c := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs']
      have next (t' : Memo) (w : Word) (hw : ∀ r, memoFill t' r m = w) (σ : SubState (A × R.D))
          (hσ : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic l) σ.matrix) :
          avg (fun r ↦ (play ports R v sg suffix (memoFill t' r)
            (QuantumComp₂.queryBind (.sign m) E e k)).outcomeMeasure σ W) ^ (2⁻¹ : ℝ) ≤
          (∑' b, pruned ports R v sg suffix W G (k b) t'
            ((request R v sg m E e w).post σ b)) ^ (2⁻¹ : ℝ) +
            ((s-1 : ℕ) : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) * wt σ ^ (2⁻¹ : ℝ) := by
        simp only [play_sign ports R v sg suffix W hW, hw]
        refine through (request R v sg m E e w) σ _ _ _ fun b ↦ ?_
        refine ih b suffix (hq.2 (ULift.up b)) (hs.2 (ULift.up b)) ?_ t' _
          (growth_run growth (cost_framed (sg w) v κ E e (hc w m A)) hσ b)
        change l + c + d*q + c*(s-1) ≤ T
        omega
      have he : (s : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) = ((s-1 : ℕ) : ℝ≥0∞) * δ ^ (2⁻¹ : ℝ) + δ ^ (2⁻¹ : ℝ) := by
        rw [← add_one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hs']
      rw [he]
      erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e (fun b ↦ k b.down)]
      cases hm : t m with
      | some w =>
        refine (next t w (fun r ↦ by simp [memoFill, hm]) ρ hρ).trans ?_
        exact add_le_add le_rfl (mul_le_mul_left le_self_add _)
      | none =>
        refine first t m hm ρ (G A m) (fun a ↦ play ports R v sg suffix a
          (QuantumComp₂.queryBind (.sign m) E e k)) W hW _ _ _
          (hδ A m ρ (hρ.mono (Set.Iic_subset_Iic.mpr (by omega)))) fun w ↦ ?_
        exact next _ w (fun r ↦ memoFill_update_self t m r w) _ (retain_supp _ hρ)

end leanSphincs.QuantumGame.StaticWave.Cut
