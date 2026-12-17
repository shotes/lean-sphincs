module

public import Proof.Quantum.StaticWave.Award
public import Proof.Quantum.StaticWave.Twin

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

section paired

variable {J ι : Type} [Fintype J] {Y : ι → Type} [∀ i, Fintype (Y i)]
  {ρ σ : SubState J} {ε : ℝ≥0∞}

theorem paired_sum (d : DSubInstrument J ι Y) (h : Twin ρ σ ε) (c : ℝ≥0∞)
    (f g : ι → ℝ≥0∞) (hfg : ∀ i e, Twin (d.post ρ i) (d.post σ i) e →
      f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (e + c * wt (d.post ρ i)) ^ (2⁻¹ : ℝ)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ (∑' i, g i) ^ (2⁻¹ : ℝ) + (ε + c * wt ρ) ^ (2⁻¹ : ℝ) := by
  obtain ⟨e,he,ht⟩ := h.post d
  refine (rpow_inv_two_tsum_le_of_le_add (fun i ↦ hfg i (e i) (ht i))).trans
    (add_le_add le_rfl (Compare.root_mono ?_))
  rw [tsum_add, ENNReal.tsum_mul_left]
  exact add_le_add he (mul_le_mul_right (sumPost d ρ) _)

theorem twin_final {B : Type} [Fintype B] [DecidableEq B] (d : SubInstrument J B ι)
    (G : Set B) (h : Twin ρ σ ε) :
    (∑' i, wt (retain G (d.post σ i))) ^ (2⁻¹ : ℝ) ≤
    (∑' i, wt (retain G (d.post ρ i))) ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ) := by
  obtain ⟨e,he,ht⟩ := h.post d
  exact (rpow_inv_two_tsum_le_of_le_add fun i ↦ ((ht i).both G).wt).trans
    (add_le_add le_rfl (Compare.root_mono he))

end paired

private theorem keep_all {J : Type} [Fintype J] [DecidableEq J] (ρ : SubState J) :
    retain Set.univ ρ = ρ := by
  apply SubState.ext
  have he : setProj (Set.univ : Set J) = 1 := by
    ext i j
    simp [setProj, Matrix.diagonal_apply, Matrix.one_apply]
  change setProj Set.univ * ρ.matrix * (setProj Set.univ)ᴴ = _
  rw [he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B : QReg} {α : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (F : α → SubState (B × R.D) → ℝ≥0∞)
  {g : R.D → ℕ} {κ : (recHwSpec X Z S M).Port → ℕ} {d c T : ℕ} {δ : ℝ≥0∞}

/-- A one-sided comparison of final effects. At a miss the new error is orthogonal
 to the surviving difference. Thus its **mass**, rather than its amplitude, adds
 to the running squared distance. All grades are taken on the unprojected branch. -/
theorem gentle (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a σ ^ (2⁻¹ : ℝ) ≤ F a ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : Prior.Growth R g κ) (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ w m A, IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge κ) c)
    (hδ : ∀ (A : QReg) m (ρ : SubState (A × R.D)),
      QuerySupportedOn (fun a ↦ g a.2) (Set.Iic T) ρ.matrix →
        avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix) ≤ δ * wt ρ)
    (x : QComp (spec (wires ports X Z)) A B α) {q s l : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (hl : l + d*q + c*s ≤ T) (t : Memo) (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞}
    (hρ : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic l) ρ.matrix) (h : Twin ρ σ ε) :
    award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) +
      (ε + s * δ * wt ρ) ^ (2⁻¹ : ℝ) := by
  let U₀ : ∀ A : QReg, Req → Word → Set (A × R.D) := fun _ _ _ ↦ Set.univ
  induction x using QuantumComp₂.inductionOn generalizing q s l t ε with
  | pure A a => exact (hF a _ _ _ h).trans (add_le_add le_rfl (Compare.root_mono le_self_add))
  | primBind A B o k ih =>
    let u := (LocalSig.Interp.instruments o).frame R.D
    refine paired_sum u h (s * δ) (fun i ↦ award ports R v sg G F (k i) t (u.post σ i))
      (fun i ↦ award ports R v sg U₀ F (k i) t (u.post ρ i)) ?_
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    exact fun i _ hi ↦ ih i F hF (hq.2 (ULift.up i)) (hs.2 (ULift.up i)) hl t _ _
      (QuerySupportedOn.amplify_snd (q := g) hρ _) hi
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have hq' : 1 ≤ q := hq.1
      have ht : d*q = d*(q-1)+d := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq']
      let u := R.queryStep (.inl (.inl (.inl (ports i)))) E e
      refine paired_sum u h (s * δ) (fun r ↦ award ports R v sg G F (k r) t (u.post σ r))
        (fun r ↦ award ports R v sg U₀ F (k r) t (u.post ρ r)) ?_
      intro r _ hr
      refine ih r F hF (hq.2 (ULift.up r)) (hs.2 (ULift.up r)) ?_ t _ _
        (growth.query (.inl (.inl (.inl (ports i)))) E e r hρ) hr
      change l + κ (.inl (.inl (.inl (ports i)))) + d*(q-1) + c*s ≤ T
      have := hd i
      omega
    | sign m =>
      have hs' : 1 ≤ s := hs.1
      have ht : c*s = c*(s-1)+c := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs']
      let pay (G' : ∀ A : QReg, Req → Word → Set (A × R.D)) (w : Word) (t' : Memo)
          (τ : SubState (A × R.D)) :=
        ∑' r, award ports R v sg G' F (k r) t' ((request R v sg m E e w).post τ r)
      have step (w : Word) (t' : Memo) (τ : SubState (A × R.D)) {η} (hτ : Twin ρ τ η) :
          pay G w t' τ ^ (2⁻¹ : ℝ) ≤ pay U₀ w t' ρ ^ (2⁻¹ : ℝ) +
            (η + ((s-1 : ℕ) : ℝ≥0∞) * δ * wt ρ) ^ (2⁻¹ : ℝ) := by
        let u := request R v sg m E e w
        refine paired_sum u hτ (((s-1 : ℕ) : ℝ≥0∞) * δ)
          (fun r ↦ award ports R v sg G F (k r) t' (u.post τ r))
          (fun r ↦ award ports R v sg U₀ F (k r) t' (u.post ρ r)) ?_
        intro r _ hr
        refine ih r F hF (hq.2 (ULift.up r)) (hs.2 (ULift.up r)) ?_ t' _ _
          (growth_run growth (cost_framed (sg w) v κ E e (hc w m A)) hρ r) hr
        change l + c + d*q + c*(s-1) ≤ T
        omega
      erw [award.eq_4 ports R v sg G F A t σ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg U₀ F A t ρ m E e (fun b ↦ k b.down)]
      cases hm : t m with
      | some w =>
        exact (step w t σ h).trans (add_le_add le_rfl (Compare.root_mono (by gcongr; omega)))
      | none =>
        simp only [U₀, keep_all]
        have hp := Compare.avg_two (fun w ↦ pay G w (Function.update t m (some w)) (retain (G A m w) σ))
          (fun w ↦ pay U₀ w (Function.update t m (some w)) ρ)
          (fun w ↦ ε + diagMass (G A m w)ᶜ ρ.matrix + ((s-1 : ℕ) : ℝ≥0∞)*δ*wt ρ)
          (fun w ↦ step w _ _ (h.retain _))
        refine hp.trans (add_le_add le_rfl (Compare.root_mono ?_))
        rw [avg_add, avg_add, avg_const, avg_const]
        refine (add_le_add (add_le_add le_rfl (hδ A m ρ
          (hρ.mono (Set.Iic_subset_Iic.mpr (by omega))))) le_rfl).trans_eq ?_
        rw [add_assoc, add_comm (δ * wt ρ), ← add_mul, ← add_one_mul,
          ← Nat.cast_add_one, Nat.sub_add_cancel hs']

end leanSphincs.QuantumGame.StaticWave.Cut
