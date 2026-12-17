module

public import Proof.Qrpm.Assembly.TrialLaw
public import Proof.Qrpm.Assembly.RoomLive

@[expose] public section

/-!
# Paying for the fresh `k'` and `h` projections of one digest call

At a call whose input `k` cell is fresh (capacity zero), the actual call and the projected call
differ by at most `2^-216.5 + 2^-217.5` in amplitude (`trial_cut`): the `k'` projection after the
`k` read pays `Room.live_rate_room` (`2^-433` in mass) and the `h` projection after the `k'` read
pays `Room.live_cap_room` (`2^-435`), each in amplitude, for every continuation that is a payoff.
The only properties of the permutation used are `Thin π`, and of the state its support: a fresh
input cell and actual grade below `2^72`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-! ## Payoffs through the read steps -/

theorem payoff_qpost (c : HwRead X Z (Finset S × M))
    {G : c.Result → SubState ((Unit × A) × St) → ℝ≥0∞} (hG : ∀ r, Payoff (G r)) :
    Payoff (fun σ : SubState (A × St) ↦ ∑' r, G r (qpost m₀ c σ r)) :=
  Payoff.instrument ((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) A (rsplit c A)) G hG

theorem keep_univ (τ : SubState ((Unit × A) × St)) : keep Set.univ τ = join τ := by
  unfold keep
  rw [show {a : (Unit × A) × St | a.2 ∈ (Set.univ : Set St)} = Set.univ from Set.eq_univ_of_forall
    fun _ ↦ Set.mem_univ _, retain_univ]

theorem wt_keep (G : Set St) (τ : SubState ((Unit × A) × St)) : wt (keep G τ) ≤ wt τ := by
  rw [keep, wt_join]
  exact retain_le _ _

theorem tsum_wt_qpost (c : HwRead X Z (Finset S × M)) (σ : SubState (A × St)) :
    ∑' r, wt (qpost m₀ c σ r) ≤ wt σ :=
  sumPost ((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) A (rsplit c A)) σ

theorem supp_keep {Q : Set St} (G : Set St) {τ : SubState ((Unit × A) × St)}
    (h : QuerySupportedOn Prod.snd Q τ.matrix) : QuerySupportedOn Prod.snd Q (keep G τ).matrix :=
  supp_join (retain_supp _ h)

/-! ## The cut -/

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- The grade of the live runtime grows by one per read step. -/
theorem grade_qpost (c : HwRead X Z (Finset S × M)) (r : c.Result) {t : ℕ}
    {σ : SubState (A × St)}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) σ.matrix) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic (t + 1)) (qpost m₀ c σ r).matrix := by
  let _ := p.params
  exact Prior.Growth.query (FullPrior.growth (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y)
    (hwK' mat π (keys f).1 (keys f).2 y) m₀) (rport c) A (rsplit c A) r h

theorem grade_keep (G : Set St) {t : ℕ} {τ : SubState ((Unit × A) × St)}
    (h : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) τ.matrix) :
    letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic t) (keep G τ).matrix := by
  let _ := p.params
  have h' := (retain_supp {a | a.2 ∈ G} h).imp (q' := Prod.snd)
    (S' := {s | GraphRuntime.Staged.Pruning.grade π mat y f s ∈ Set.Iic t}) fun _ h ↦ h
  exact (supp_join h').imp fun _ h ↦ h

theorem diag_of_supp {B : Type} [Fintype B] {Λ : Type} {g : B → Λ} {C : Set Λ} {ρ : Matrix B B ℂ}
    (h : QuerySupportedOn g C ρ) (a : B) (ha : ρ a a ≠ 0) : g a ∈ C :=
  (h a a ha).1

/-- The bad mass of the `k'` projection: at most `2^-433` of the weight. -/
theorem bad_k' (ht : Thin π) (s : X × Z) (hs0 : s.2 = 0) {ρ : SubState (A × St)}
    (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T ≤ 2^72) :
    ∑' r₁ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ {t | Fresh true (wv π s r₁).1 t}}ᶜ (qK m₀ s.1 ρ r₁).matrix ≤
      ((2 : ℝ≥0∞)^433)⁻¹ * wt ρ := by
  let _ := p.params
  have h0 (w : Finset S × M) :
      diagMass {a | a.2 ∈ {t | Fresh true (wv π s (none, w)).1 t}}ᶜ (qK m₀ s.1 ρ (none, w)).matrix = 0 := by
    rw [show (qK m₀ s.1 ρ (none, w)).matrix = 0 from none_readK m₀ w hρ, diagMass_zero]
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  have hl := Room.live_rate_room p mat π y f m₀ s.1 (fun m o ↦ (m.1, keepR m.2 o)) A
    (Equiv.uniqueProd A Unit).symm ρ
    (fun a ha ↦ (diag_of_supp hg a ha).trans hT) ht hρ
  refine le_trans (le_of_eq ?_) hl
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hw : (wv π s (some z, w)).1 = (π (s.1, z)).1 := by
    simp only [wv, hs0, Option.getD_some, zero_add]
  rw [hw]
  rfl

/-- The bad mass of the `h` projection after one `k'` read: at most `2^-435` of the weight. -/
theorem bad_h (s : X × Z) (r₁ : Option Z × (Finset S × M)) {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} σ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) σ.matrix) (hT : T ≤ 2^72) :
    ∑' r₂ : Option Z × (Finset S × M),
      diagMass {a | a.2 ∈ {t | FreshH (cv π s r₁ r₂) t}}ᶜ (qK' m₀ (wv π s r₁).1 σ r₂).matrix ≤
      ((2 : ℝ≥0∞)^435)⁻¹ * wt σ := by
  let _ := p.params
  have h0 (w : Finset S × M) : diagMass {a | a.2 ∈ {t | FreshH (cv π s r₁ (none, w)) t}}ᶜ
      (qK' m₀ (wv π s r₁).1 σ (none, w)).matrix = 0 := by
    rw [show (qK' m₀ (wv π s r₁).1 σ (none, w)).matrix = 0 from none_readK' m₀ w hσ, diagMass_zero]
  rw [tsum_option_prod, Finset.sum_eq_zero fun w _ ↦ h0 w, zero_add]
  have hl := Room.live_cap_room p mat π y f m₀ (wv π s r₁).1 (fun m o ↦ (m.1, keepR m.2 o)) A
    (Equiv.uniqueProd A Unit).symm σ (wv π s r₁).2
    (fun a ha ↦ (diag_of_supp hg a ha).trans hT) hσ
  refine le_trans (le_of_eq ?_) hl
  rfl

/-- The value of the call after its `k'` read. -/
noncomputable def afterK' (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (r₁ r₂ : Option Z × (Finset S × M))
    (τ : SubState ((Unit × A) × St)) : ℝ≥0∞ :=
  ∑' r₃, F (tout π s r₁ r₂ r₃)
    (join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) (join τ) r₃))

/-- The value of the call after its `k` read. -/
noncomputable def afterK (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (r₁ : Option Z × (Finset S × M))
    (σ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₂, afterK' m₀ π s u F r₁ r₂ (retain {a | a.2 ∈ guard pr {t | FreshH (cv π s r₁ r₂) t}}
    (qK' m₀ (wv π s r₁).1 σ r₂))

theorem payoff_afterK' (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y))
    (r₁ r₂ : Option Z × (Finset S × M)) : Payoff (afterK' m₀ π s u F r₁ r₂) :=
  payoff_join (payoff_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂))))
    (G := fun r₃ τ ↦ F (tout π s r₁ r₂ r₃) (join τ)) fun _ ↦ payoff_join (hF _))

theorem payoff_afterK (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y))
    (r₁ : Option Z × (Finset S × M)) :
    Payoff (fun τ : SubState ((Unit × A) × St) ↦ afterK m₀ π pr s u F r₁ (join τ)) :=
  payoff_join (payoff_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR))
    (G := fun r₂ τ ↦ afterK' m₀ π s u F r₁ r₂
      (retain {a | a.2 ∈ guard pr {t | FreshH (cv π s r₁ r₂) t}} τ))
    fun r₂ ↦ (payoff_afterK' m₀ π s u hF r₁ r₂).restrict _)

theorem trial_eq (pr : Bool) (s : X × Z) (u : X × Z → M → Option X → M)
    (F : HashOutput → SubState (A × St) → ℝ≥0∞) (ρ : SubState (A × St)) :
    trial m₀ π pr s u F ρ = ∑' r₁, afterK m₀ π pr s u F r₁ (t₁ m₀ π pr s ρ r₁) :=
  rfl

/-- **The fresh projections of one digest call cost at most `2^-216.5 + 2^-217.5` in
amplitude**, for every payoff continuation, on a state whose input `k` cell is fresh and whose
actual grade is below `2^72 - 1`. -/
theorem trial_cut (ht : Thin π) (s : X × Z) (hs0 : s.2 = 0) (u : X × Z → M → Option X → M)
    {F : HashOutput → SubState (A × St) → ℝ≥0∞} (hF : ∀ y, Payoff (F y)) {ρ : SubState (A × St)}
    (hρ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} ρ.matrix) {T : ℕ}
    (hg : letI := p.params; QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2)
      (Set.Iic T) ρ.matrix) (hT : T + 1 ≤ 2^72) :
    trial m₀ π false s u F ρ ^ (2⁻¹ : ℝ) ≤ trial m₀ π true s u F ρ ^ (2⁻¹ : ℝ) +
      (((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)) * wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  have htrial := trial_eq (A := A) m₀ π
  -- the projected states after the `k` read
  have hsupp (r₁) := supp_t₁ m₀ π s ρ r₁
  have hgr (r₁ : Option Z × (Finset S × M)) := grade_keep π p mat y f
    (guard true {t | Fresh true (wv π s r₁).1 t}) (grade_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ hg)
  -- first cut
  have c₁ : trial m₀ π false s u F ρ ^ (2⁻¹ : ℝ) ≤
      (∑' r₁, afterK m₀ π false s u F r₁ (t₁ m₀ π true s ρ r₁)) ^ (2⁻¹ : ℝ) +
        (((2 : ℝ≥0∞)^433)⁻¹ * wt ρ) ^ (2⁻¹ : ℝ) := by
    rw [htrial]
    refine (rpow_inv_two_tsum_le_of_le_add fun r₁ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono (bad_k' m₀ π p mat y f ht s hs0 hρ hg ((Nat.le_succ T).trans hT))))
    have hd := (payoff_afterK m₀ π false s u hF r₁).drop {a | a.2 ∈ {t | Fresh true (wv π s r₁).1 t}} (qK m₀ s.1 ρ r₁)
    have e : t₁ m₀ π false s ρ r₁ = join (qK m₀ s.1 ρ r₁) := by
      simp only [t₁, guard, Bool.false_eq_true, ↓reduceIte, keep_univ]
    rw [e]
    exact hd
  -- second cut, inside every branch of the first
  have c₂ (r₁ : Option Z × (Finset S × M)) :
      afterK m₀ π false s u F r₁ (t₁ m₀ π true s ρ r₁) ^ (2⁻¹ : ℝ) ≤ afterK m₀ π true s u F r₁ (t₁ m₀ π true s ρ r₁) ^ (2⁻¹ : ℝ) +
        (((2 : ℝ≥0∞)^435)⁻¹ * wt (t₁ m₀ π true s ρ r₁)) ^ (2⁻¹ : ℝ) := by
    refine (rpow_inv_two_tsum_le_of_le_add fun r₂ ↦ ?_).trans
      (add_le_add le_rfl (Compare.root_mono (bad_h m₀ π p mat y f s r₁ (hsupp r₁) (hgr r₁) hT)))
    have hd := (payoff_afterK' m₀ π s u hF r₁ r₂).drop {a | a.2 ∈ {t | FreshH (cv π s r₁ r₂) t}}
      (qK' m₀ (wv π s r₁).1 (t₁ m₀ π true s ρ r₁) r₂)
    simp only [guard, Bool.false_eq_true, ↓reduceIte]
    rw [show {a : (Unit × A) × St | a.2 ∈ (Set.univ : Set St)} = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ Set.mem_univ _, retain_univ]
    exact hd
  have hsum : ∑' r₁, ((2 : ℝ≥0∞)^435)⁻¹ * wt (t₁ m₀ π true s ρ r₁) ≤ ((2 : ℝ≥0∞)^435)⁻¹ * wt ρ := by
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ((tsum_le_tsum fun r₁ ↦ wt_keep _ (qK m₀ s.1 ρ r₁)).trans ?_) _
    exact tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) ρ
  have c₃ := (rpow_inv_two_tsum_le_of_le_add c₂).trans
    (add_le_add le_rfl (Compare.root_mono hsum))
  rw [← htrial] at c₃
  refine c₁.trans ((add_le_add c₃ le_rfl).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹), add_mul]
  ring

end leanSphincs.QuantumGame.Qrpm.Trial
