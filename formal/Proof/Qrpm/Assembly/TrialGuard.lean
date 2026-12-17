module

public import Proof.Qrpm.Assembly.TrialScan

@[expose] public section

/-!
# Projected digest calls with arbitrary guards

`trialG G₁ G₂ s u F ρ` is the digest call at input `s` with the projection on `G₁ s r₁` after its
`k` read and on `G₂ s r₁ r₂` after its `k'` read. With `univ` guards it is the actual call
(`trialG_univ`). Guards are intersections of whatever the analysis needs: fresh cells, cells
avoiding static or frozen addresses, records equal to the measured answers.

* `trialG_cut`: projecting the actual call (`trialG_univ`) costs at most `(√γ₁ + √γ₂) √wt` in amplitude, when the guards miss
  mass `γ₁` after the `k` read and `γ₂` after the `k'` read, for every payoff continuation;
* `diag_inter_compl_le`: guard misses add up;
* `trialG_wt`: when `G₂ ⊆ FreshH`, the digest is uniform: the `a`-weighted weight of the leaves is at
  most `avg a` times the weight;
* `trialG_shift`, `payoff_trialG`, `freshAll_g₃`, `grade_g₃`: as for `trial`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M
local notation "Rk" => Option Z × (Finset S × M)
local notation "Rh" => Option X × (Finset S × M)

variable (G₁ : X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set (Live.State X Z S M))

noncomputable def g₁ (s : X × Z) (ρ : SubState (A × St)) (r₁ : Rk) : SubState (A × St) :=
  keep (G₁ s r₁) (qK m₀ s.1 ρ r₁)

noncomputable def g₂ (s : X × Z) (ρ : SubState (A × St)) (r₁ r₂ : Rk) : SubState (A × St) :=
  keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 (g₁ m₀ G₁ s ρ r₁) r₂)

noncomputable def g₃ (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ : Rk) (r₃ : Rh) : SubState (A × St) :=
  join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) (g₂ m₀ π G₁ G₂ s ρ r₁ r₂) r₃)

/-- **The guarded call.** The continuation may depend on the measured `k` and `k'` answers (for
instance, to avoid the cells this call recorded in later guards). -/
noncomputable def trialG (s : X × Z) (u : X × Z → M → Option X → M)
    (F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₁, ∑' r₂, ∑' r₃, F r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃)

/-- With `univ` guards, the guarded call is the actual call. -/
theorem trialG_univ (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialG m₀ π (fun _ _ ↦ Set.univ) (fun _ _ _ ↦ Set.univ) s u (fun _ _ ↦ F) ρ =
      trial m₀ π false s u F ρ := by
  unfold trialG trial g₃ g₂ g₁ t₃ t₂ t₁
  simp only [guard, Bool.false_eq_true, ↓reduceIte]

/-- After the `k'` read. -/
noncomputable def afterH (s : X × Z) (u : X × Z → M → Option X → M)
    (F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞) (r₁ r₂ : Rk)
    (τ : SubState ((Unit × A) × St)) : ℝ≥0∞ :=
  ∑' r₃, F r₁ r₂ (tout π s r₁ r₂ r₃)
    (join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) (join τ) r₃))

theorem payoff_afterH (s : X × Z) (u : X × Z → M → Option X → M)
    {F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ r₁ r₂ y, Payoff (F r₁ r₂ y))
    (r₁ r₂ : Rk) : Payoff (afterH m₀ π s u F r₁ r₂) :=
  payoff_join (payoff_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂))))
    (G := fun r₃ τ ↦ F r₁ r₂ (tout π s r₁ r₂ r₃) (join τ)) fun _ ↦ payoff_join (hF _ _ _))

/-- After the `k` read, with `G₂`. -/
noncomputable def afterG (s : X × Z) (u : X × Z → M → Option X → M)
    (F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞) (r₁ : Rk) (σ : SubState (A × St)) :
    ℝ≥0∞ :=
  ∑' r₂, afterH m₀ π s u F r₁ r₂ (retain {a | a.2 ∈ G₂ s r₁ r₂} (qK' m₀ (wv π s r₁).1 σ r₂))

theorem trialG_eq (s : X × Z) (u : X × Z → M → Option X → M)
    (F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trialG m₀ π G₁ G₂ s u F ρ = ∑' r₁, afterG m₀ π G₂ s u F r₁ (g₁ m₀ G₁ s ρ r₁) :=
  rfl

theorem payoff_afterG (s : X × Z) (u : X × Z → M → Option X → M)
    {F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ r₁ r₂ y, Payoff (F r₁ r₂ y))
    (r₁ : Rk) :
    Payoff (fun τ : SubState ((Unit × A) × St) ↦ afterG m₀ π G₂ s u F r₁ (join τ)) :=
  payoff_join (payoff_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR))
    (G := fun r₂ τ ↦ afterH m₀ π s u F r₁ r₂ (retain {a | a.2 ∈ G₂ s r₁ r₂} τ))
    fun r₂ ↦ (payoff_afterH m₀ π s u hF r₁ r₂).restrict _)

theorem payoff_trialG (s : X × Z) (u : X × Z → M → Option X → M)
    {F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ r₁ r₂ y, Payoff (F r₁ r₂ y)) :
    Payoff (trialG m₀ π G₁ G₂ s u F) :=
  payoff_qpost m₀ (liftRead (.readK s.1 keepR))
    (G := fun r₁ τ ↦ afterG m₀ π G₂ s u F r₁ (join (retain {a | a.2 ∈ G₁ s r₁} τ)))
    fun r₁ ↦ (payoff_afterG m₀ π G₂ s u hF r₁).restrict _

/-! ## The cut -/

/-- Guard misses add up. -/
theorem diag_inter_compl_le {B : Type} [Fintype B] (G G' : Set St) (σ : Matrix (B × St) (B × St) ℂ) :
    diagMass {a | a.2 ∈ G ∩ G'}ᶜ σ ≤ diagMass {a | a.2 ∈ G}ᶜ σ + diagMass {a | a.2 ∈ G'}ᶜ σ := by
  refine (diagMass_mono (T := {a | a.2 ∈ G}ᶜ ∪ {a | a.2 ∈ G'}ᶜ) (fun a ha ↦ ?_) σ).trans
    (diagMass_union_le _ _ σ)
  by_contra h
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at h
  exact ha ⟨h.1, h.2⟩

/-- **Projecting on the guards costs at most `(√γ₁ + √γ₂) √wt`** for every payoff continuation. -/
theorem trialG_cut (s : X × Z) (u : X × Z → M → Option X → M)
    {F : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ r₁ r₂ y, Payoff (F r₁ r₂ y))
    {ρ : SubState (A × St)}
    {γ₁ γ₂ : ℝ≥0∞}
    (h₁ : ∑' r₁, diagMass {a | a.2 ∈ G₁ s r₁}ᶜ (qK m₀ s.1 ρ r₁).matrix ≤ γ₁ * wt ρ)
    (h₂ : ∀ r₁, ∑' r₂, diagMass {a | a.2 ∈ G₂ s r₁ r₂}ᶜ
      (qK' m₀ (wv π s r₁).1 (g₁ m₀ G₁ s ρ r₁) r₂).matrix ≤ γ₂ * wt (g₁ m₀ G₁ s ρ r₁)) :
    trialG m₀ π (fun _ _ ↦ Set.univ) (fun _ _ _ ↦ Set.univ) s u F ρ ^ (2⁻¹ : ℝ) ≤
      trialG m₀ π G₁ G₂ s u F ρ ^ (2⁻¹ : ℝ) +
        (γ₁ ^ (2⁻¹ : ℝ) + γ₂ ^ (2⁻¹ : ℝ)) * wt ρ ^ (2⁻¹ : ℝ) := by
  let U₂ : X × Z → Rk → Rk → Set St := fun _ _ _ ↦ Set.univ
  have hU : trialG m₀ π (fun _ _ ↦ Set.univ) U₂ s u F ρ =
      ∑' r₁, afterG m₀ π U₂ s u F r₁ (join (qK m₀ s.1 ρ r₁)) := by
    rw [trialG_eq]
    refine tsum_congr fun r₁ ↦ ?_
    unfold g₁
    rw [keep_univ]
  have c₁ : trialG m₀ π (fun _ _ ↦ Set.univ) U₂ s u F ρ ^ (2⁻¹ : ℝ) ≤
      (∑' r₁, afterG m₀ π U₂ s u F r₁ (g₁ m₀ G₁ s ρ r₁)) ^ (2⁻¹ : ℝ) + (γ₁ * wt ρ) ^ (2⁻¹ : ℝ) := by
    rw [hU]
    refine (rpow_inv_two_tsum_le_of_le_add fun r₁ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono h₁))
    exact (payoff_afterG m₀ π U₂ s u hF r₁).drop {a | a.2 ∈ G₁ s r₁} (qK m₀ s.1 ρ r₁)
  have c₂ (r₁ : Rk) : afterG m₀ π U₂ s u F r₁ (g₁ m₀ G₁ s ρ r₁) ^ (2⁻¹ : ℝ) ≤
      afterG m₀ π G₂ s u F r₁ (g₁ m₀ G₁ s ρ r₁) ^ (2⁻¹ : ℝ) +
        (γ₂ * wt (g₁ m₀ G₁ s ρ r₁)) ^ (2⁻¹ : ℝ) := by
    refine (rpow_inv_two_tsum_le_of_le_add fun r₂ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono (h₂ r₁)))
    have hd := (payoff_afterH m₀ π s u hF r₁ r₂).drop {a | a.2 ∈ G₂ s r₁ r₂}
      (qK' m₀ (wv π s r₁).1 (g₁ m₀ G₁ s ρ r₁) r₂)
    rw [show {a : (Unit × A) × St | a.2 ∈ (Set.univ : Set St)} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ Set.mem_univ _, retain_univ]
    exact hd
  have hsum : ∑' r₁, γ₂ * wt (g₁ m₀ G₁ s ρ r₁) ≤ γ₂ * wt ρ := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((tsum_le_tsum fun r₁ ↦ wt_keep _ (qK m₀ s.1 ρ r₁)).trans
      (tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) ρ)) _
  have c₃ := (rpow_inv_two_tsum_le_of_le_add c₂).trans (add_le_add le_rfl (Compare.root_mono hsum))
  refine c₁.trans ((add_le_add c₃ le_rfl).trans (le_of_eq ?_))
  rw [trialG_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), add_mul]
  ring

/-! ## Weights and supports -/

theorem tsum_wt_g₁ (s : X × Z) (ρ : SubState (A × St)) :
    ∑' r₁, wt (g₁ m₀ G₁ s ρ r₁) ≤ wt ρ :=
  (tsum_le_tsum fun r₁ ↦ wt_keep _ (qK m₀ s.1 ρ r₁)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) ρ)

theorem tsum_wt_g₂ (s : X × Z) (ρ : SubState (A × St)) (r₁ : Rk) :
    ∑' r₂, wt (g₂ m₀ π G₁ G₂ s ρ r₁ r₂) ≤ wt (g₁ m₀ G₁ s ρ r₁) :=
  (tsum_le_tsum fun r₂ ↦ wt_keep _ (qK' m₀ (wv π s r₁).1 (g₁ m₀ G₁ s ρ r₁) r₂)).trans
    (tsum_wt_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) _)

theorem tsum_wt_g₃ (s : X × Z) (u : X × Z → M → Option X → M) (ρ : SubState (A × St))
    (r₁ r₂ : Rk) : ∑' r₃, wt (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃) ≤ wt (g₂ m₀ π G₁ G₂ s ρ r₁ r₂) := by
  simp only [g₃, wt_join]
  exact tsum_wt_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) _

/-- Root errors of the continuation on the reached states pass through a guarded call. -/
theorem trialG_shift (s : X × Z) (u : X × Z → M → Option X → M)
    {F G : Rk → Rk → HashOutput → SubState (A × St) → ℝ≥0∞} (c : ℝ≥0∞) {ρ : SubState (A × St)}
    (h : ∀ r₁ r₂ r₃, F r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      G r₁ r₂ (tout π s r₁ r₂ r₃) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) +
        c * wt (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ)) :
    trialG m₀ π G₁ G₂ s u F ρ ^ (2⁻¹ : ℝ) ≤ trialG m₀ π G₁ G₂ s u G ρ ^ (2⁻¹ : ℝ) +
      c * wt ρ ^ (2⁻¹ : ℝ) :=
  shift_layer _ (tsum_wt_g₁ m₀ G₁ s ρ) _ _ c fun r₁ ↦
    shift_layer _ (tsum_wt_g₂ m₀ π G₁ G₂ s ρ r₁) _ _ c fun r₂ ↦
      shift_layer _ (tsum_wt_g₃ m₀ π G₁ G₂ s u ρ r₁ r₂) _ _ c fun r₃ ↦ h r₁ r₂ r₃

theorem supp_g₁ (s : X × Z) (ρ : SubState (A × St)) (r₁ : Rk) :
    QuerySupportedOn Prod.snd (G₁ s r₁) (g₁ m₀ G₁ s ρ r₁).matrix :=
  supp_join (supp_retain_self Prod.snd _ _)

theorem supp_g₂ (s : X × Z) (ρ : SubState (A × St)) (r₁ r₂ : Rk) :
    QuerySupportedOn Prod.snd (G₂ s r₁ r₂) (g₂ m₀ π G₁ G₂ s ρ r₁ r₂).matrix :=
  supp_join (supp_retain_self Prod.snd _ _)

theorem freshAll_g₃ (s : X × Z) (u : X × Z → M → Option X → M) {L : List X} (hL : s.1 ∉ L)
    {ρ : SubState (A × St)} (h : QuerySupportedOn Prod.snd (FreshAll L) ρ.matrix) (r₁ r₂ r₃) :
    QuerySupportedOn Prod.snd (FreshAll (S := S) (M := M) L) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃).matrix := by
  have h₁ := supp_keep (G₁ s r₁)
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK s.1 keepR)) r₁
      (fun t t' hk ht x hx ↦ fresh_readK (x := s.1) (fun e ↦ hL (e ▸ hx)) hk
        ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h)
  have h₂ := supp_keep (G₂ s r₁ r₂)
    (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L) (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
      (fun t t' hk ht x hx ↦ fresh_readK' hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₁)
  exact supp_join (supp_qpost m₀ (Q := FreshAll L) (Q' := FreshAll L)
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃
    (fun t t' hk ht x hx ↦ fresh_readH hk ((show ∀ x ∈ L, Fresh false x t' from ht) x hx)) h₂)

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

theorem grade_g₁ (s : X × Z) {ρ : SubState (A × St)} {t : ℕ}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) ρ.matrix) (r₁ : Rk) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 1)) (g₁ m₀ G₁ s ρ r₁).matrix :=
  grade_keep π p mat y f _ (grade_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ h)

theorem grade_g₂ (s : X × Z) {ρ : SubState (A × St)} {t : ℕ}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) ρ.matrix) (r₁ r₂ : Rk) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 2)) (g₂ m₀ π G₁ G₂ s ρ r₁ r₂).matrix :=
  grade_keep π p mat y f _ (grade_qpost m₀ π p mat y f (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
    (grade_g₁ m₀ π G₁ p mat y f s h r₁))

theorem grade_g₃ (s : X × Z) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} {t : ℕ}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) ρ.matrix) (r₁ r₂ r₃) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 3)) (g₃ m₀ π G₁ G₂ s u ρ r₁ r₂ r₃).matrix :=
  grade_join π p mat y f (grade_qpost m₀ π p mat y f
    (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃
    (grade_g₂ m₀ π G₁ G₂ p mat y f s h r₁ r₂))

end leanSphincs.QuantumGame.Qrpm.Trial
