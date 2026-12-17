module

public import Proof.Qrpm.Assembly.TrialGuard

@[expose] public section

/-!
# Crossing into an event during one projected digest call

For a 0/1 event `E` of the database register and digest weights `a`, `crossV a E σ` is the
`a`-weighted mass of `E` on the leaves of the guarded call `trialG G₁ G₂` from `σ` (with `G₂ ⊆ FreshH`). No stability of
`E` under the reads is assumed. Instead each read may enter `E` from outside only with a small
mass (`CrossK`, `CrossK'`, `CrossH`; `cross_of_hit` derives them from a hit predicate and its
diagonal mass). Then (`cross_le`)

`√(crossV a E σ) ≤ √(avg a · mass E σ) + (√ηK + √ηK' + √ηH) · √(avg a · wt σ)`:

the mass already in `E` keeps its correlation with the digest (the uniform law of the projected
call, `trial_law` on `univ` only, is applied to the projected input `retain E σ`), and every read
pays only for the new mass it brings into `E`, weighted by the law of the rest of the call.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

/-! ## Weights -/

theorem weight_diag (E : Set St) : Weight (A × St) (fun σ ↦ diagMass {a | a.2 ∈ E} σ.matrix) := by
  have h : (fun σ : SubState (A × St) ↦ diagMass {a | a.2 ∈ E} σ.matrix) =
      fun σ ↦ wt (retain {a | a.2 ∈ E} σ) := funext fun σ ↦ (wt_retain _ σ).symm
  rw [h]
  exact Weight.total.restrict _

theorem weight_join {f : SubState (A × St) → ℝ≥0∞} (hf : Weight (A × St) f) :
    Weight ((Unit × A) × St) (fun τ ↦ f (join τ)) := by
  let _ : ∀ i, Fintype ((LocalSig.instruments.next (joinOp A) i).carrier × St) :=
    fun _ ↦ inferInstanceAs (Fintype (A × St))
  exact Weight.branch ((LocalSig.Interp.instruments (joinOp A)).frame St) () hf

theorem weight_keep (G : Set St) {f : SubState (A × St) → ℝ≥0∞} (hf : Weight (A × St) f) :
    Weight ((Unit × A) × St) (fun τ ↦ f (keep G τ)) :=
  (weight_join hf).restrict _

theorem weight_qpost (c : HwRead X Z (Finset S × M))
    {G : c.Result → SubState ((Unit × A) × St) → ℝ≥0∞} (hG : ∀ r, Weight _ (G r)) :
    Weight (A × St) (fun σ ↦ ∑' r, G r (qpost m₀ c σ r)) :=
  Weight.instrument ((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) A (rsplit c A)) G hG

theorem diag_retain_in (E : Set St) (σ : SubState (A × St)) :
    diagMass {a | a.2 ∈ E} (retain {a | a.2 ∈ E} σ).matrix = diagMass {a | a.2 ∈ E} σ.matrix := by
  rw [diag_retain, Set.inter_self]

theorem wt_retain_in (E : Set St) (σ : SubState (A × St)) :
    wt (retain {a | a.2 ∈ E} σ) = diagMass {a | a.2 ∈ E} σ.matrix :=
  wt_retain _ σ

theorem supp_off (E : Set St) (σ : SubState (A × St)) :
    QuerySupportedOn Prod.snd Eᶜ (retain {a | a.2 ∈ E}ᶜ σ).matrix :=
  supp_retain_self Prod.snd Eᶜ σ

theorem diag_univ (σ : SubState (A × St)) :
    diagMass {a | a.2 ∈ (Set.univ : Set St)} σ.matrix = wt σ := by
  unfold diagMass wt
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Matrix.trace, Complex.re_sum]
  exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    (Complex.nonneg_iff.1 (σ.posSemidef.diag_nonneg (i := a))).1).symm

/-! ## Hypotheses at the three reads -/

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

/-- Grade support. -/
def Graded (T : ℕ) {B : Type} [Fintype B] (σ : SubState (B × St)) : Prop :=
  letI := p.params
  QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π mat y f a.2) (Set.Iic T) σ.matrix

variable (G₁ : X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set (Live.State X Z S M))

/-- The `k` read of the call at `s` enters `E` from outside it with mass at most `η`. -/
def CrossK (s : X × Z) (T : ℕ) (η : ℝ≥0∞) (E : Set St) : Prop :=
  ∀ σ : SubState (A × St), QuerySupportedOn Prod.snd {t | Fresh false s.1 t} σ.matrix →
    QuerySupportedOn Prod.snd Eᶜ σ.matrix → Graded π p mat y f T σ →
      ∑' r, diagMass {a | a.2 ∈ E} (qK m₀ s.1 σ r).matrix ≤ η * wt σ

/-- The `k'` read of the call at `s` enters `E` from outside it with mass at most `η`, on the
states its first guard admits. -/
def CrossK' (s : X × Z) (T : ℕ) (η : ℝ≥0∞) (E : Set St) : Prop :=
  ∀ (r₁ : Option Z × (Finset S × M)) (σ : SubState (A × St)),
    QuerySupportedOn Prod.snd (G₁ s r₁) σ.matrix →
    QuerySupportedOn Prod.snd Eᶜ σ.matrix → Graded π p mat y f T σ →
      ∑' r, diagMass {a | a.2 ∈ E} (qK' m₀ (wv π s r₁).1 σ r).matrix ≤ η * wt σ

/-- The `h` read of the call at `s` enters `E` from outside it with mass at most `η` of the
weight, weighted by any function of the digest it answers, on the states its second guard admits
(which can witness the `k` and `k'` records the address `cv` is computed from). -/
def CrossH (s : X × Z) (u : X × Z → M → Option X → M) (T : ℕ) (η : ℝ≥0∞) (E : Set St) : Prop :=
  ∀ (r₁ r₂ : Option Z × (Finset S × M)) (g : HashOutput → ℝ≥0∞) (σ : SubState (A × St)),
    QuerySupportedOn Prod.snd (G₂ s r₁ r₂) σ.matrix →
    QuerySupportedOn Prod.snd Eᶜ σ.matrix → Graded π p mat y f T σ →
      ∑' r, g (tout π s r₁ r₂ r) *
        diagMass {a | a.2 ∈ E} (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) σ r).matrix ≤
          η * avg g * wt σ

/-- **Crossings by hits.** If a read enters `E` from outside it only on the states of `N r`, the
mass it brings into `E` is at most the diagonal mass of `N r` after it. -/
theorem cross_of_hit (c : HwRead X Z (Finset S × M)) (r : c.Result) (E N : Set St)
    (hK : ∀ t s, hwReadKraus c r ((), t) ((), s) ≠ 0 → s ∉ E → t ∈ E → t ∈ N)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd Eᶜ σ.matrix) :
    diagMass {a | a.2 ∈ E} (qpost m₀ c σ r).matrix ≤
      diagMass {a | a.2 ∈ N} (qpost m₀ c σ r).matrix := by
  have hs := supp_qpost m₀ c r (Q' := {t | t ∈ E → t ∈ N}) (fun t s hk hs ht ↦ hK t s hk hs ht) hσ
  rw [← diag_inter_of_supp Prod.snd _ _ hs]
  exact diagMass_mono (show {a : (Unit × A) × St | a.2 ∈ E} ∩ {a | a.2 ∈ {t | t ∈ E → t ∈ N}} ⊆ {a | a.2 ∈ N} from
    fun x hx ↦ hx.2 hx.1) _

/-! ## The weighted mass of an event on the leaves of a projected call -/

variable (s : X × Z) (u : X × Z → M → Option X → M) (a : HashOutput → ℝ≥0∞) (E : Set (Live.State X Z S M))

/-- After the `k'` read and its projection. -/
noncomputable def resH (r₁ r₂ : Option Z × (Finset S × M)) (τ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₃, a (tout π s r₁ r₂ r₃) * diagMass {x : A × St | x.2 ∈ E}
    (join (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)) τ r₃)).matrix

/-- After the `k` read and its projection. -/
noncomputable def resK (r₁ : Option Z × (Finset S × M)) (τ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₂, resH m₀ π s u a E r₁ r₂ (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ r₂))

/-- **The `a`-weighted mass of `E` on the leaves of the guarded call.** -/
noncomputable def crossV (σ : SubState (A × St)) : ℝ≥0∞ :=
  ∑' r₁, resK m₀ π G₂ s u a E r₁ (keep (G₁ s r₁) (qK m₀ s.1 σ r₁))

theorem crossV_eq (σ : SubState (A × St)) :
    crossV m₀ π G₁ G₂ s u a E σ = ∑' r₁, ∑' r₂, ∑' r₃,
      a (tout π s r₁ r₂ r₃) * diagMass {x : A × St | x.2 ∈ E} (g₃ m₀ π G₁ G₂ s u σ r₁ r₂ r₃).matrix :=
  rfl

theorem weight_resH (r₁ r₂) : Weight (A × St) (resH m₀ π s u a E r₁ r₂) :=
  weight_qpost m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂))))
    (G := fun r₃ τ ↦ a (tout π s r₁ r₂ r₃) * diagMass {x : A × St | x.2 ∈ E} (join τ).matrix)
    fun _ ↦ Weight.mul _ (weight_join (weight_diag E))

theorem weight_resK (r₁) : Weight (A × St) (resK m₀ π G₂ s u a E r₁) :=
  weight_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR))
    (G := fun r₂ τ ↦ resH m₀ π s u a E r₁ r₂ (keep (G₂ s r₁ r₂) τ))
    fun r₂ ↦ weight_keep _ (weight_resH m₀ π s u a E r₁ r₂)

theorem weight_crossV : Weight (A × St) (crossV m₀ π G₁ G₂ s u a E) :=
  weight_qpost m₀ (liftRead (.readK s.1 keepR))
    (G := fun r₁ τ ↦ resK m₀ π G₂ s u a E r₁ (keep (G₁ s r₁) τ))
    fun r₁ ↦ weight_keep _ (weight_resK m₀ π G₂ s u a E r₁)

theorem resH_le (r₁ r₂) (τ : SubState (A × St)) :
    resH m₀ π s u a E r₁ r₂ τ ≤ resH m₀ π s u a Set.univ r₁ r₂ τ :=
  tsum_le_tsum fun _ ↦ mul_le_mul_right (diagMass_mono (fun x _ ↦ Set.mem_univ x.2) _) _

theorem resK_le (r₁) (τ : SubState (A × St)) :
    resK m₀ π G₂ s u a E r₁ τ ≤ resK m₀ π G₂ s u a Set.univ r₁ τ :=
  tsum_le_tsum fun r₂ ↦ resH_le m₀ π s u a E r₁ r₂ _

theorem crossV_le (σ : SubState (A × St)) :
    crossV m₀ π G₁ G₂ s u a E σ ≤ crossV m₀ π G₁ G₂ s u a Set.univ σ :=
  tsum_le_tsum fun r₁ ↦ resK_le m₀ π G₂ s u a E r₁ _

/-- The uniform answer at a fresh `h` cell. -/
theorem resH_univ (r₁ r₂) {τ : SubState (A × St)}
    (hτ : QuerySupportedOn Prod.snd {t | FreshH (cv π s r₁ r₂) t} τ.matrix) :
    resH m₀ π s u a Set.univ r₁ r₂ τ = avg a * wt τ := by
  have h := tsum_diag_qH m₀ (Bad := Set.univ) readStable_univ (wv π s r₁).1 (cv π s r₁ r₂)
    (u ((wv π s r₁).1, cv π s r₁ r₂)) (fun y ↦ a y) hτ
  rw [diag_univ] at h
  refine Eq.trans ?_ h
  unfold resH
  exact tsum_congr fun r₃ ↦ by rw [diag_join_snd]; rfl

variable {G₂ s} in
theorem resK_univ (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t}) (r₁)
    (τ : SubState (A × St)) :
    resK m₀ π G₂ s u a Set.univ r₁ τ ≤ avg a * wt τ := by
  unfold resK
  calc _ = ∑' r₂, avg a * wt (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ r₂)) :=
        tsum_congr fun r₂ ↦ resH_univ m₀ π s u a r₁ r₂
          ((supp_join (supp_retain_self Prod.snd _ _)).imp fun t ht ↦ hG₂ r₁ r₂ ht)
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ((tsum_le_tsum fun r₂ ↦ wt_keep _ _).trans
          (tsum_wt_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) τ)) _

variable {G₂ s} in
/-- **The uniform law of the guarded call**, with digest weights `a`. -/
theorem crossV_univ (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (σ : SubState (A × St)) :
    crossV m₀ π G₁ G₂ s u a Set.univ σ ≤ avg a * wt σ := by
  unfold crossV
  calc _ ≤ ∑' r₁, avg a * wt (keep (G₁ s r₁) (qK m₀ s.1 σ r₁)) :=
        tsum_le_tsum fun r₁ ↦ resK_univ m₀ π u a hG₂ r₁ _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ((tsum_le_tsum fun r₁ ↦ wt_keep _ _).trans
          (tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) σ)) _

/-! ## The chain of crossings -/

theorem root_mul (x z : ℝ≥0∞) : (x * z) ^ (2⁻¹ : ℝ) = x ^ (2⁻¹ : ℝ) * z ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

variable {T : ℕ} {ηK ηK' ηH : ℝ≥0∞}

theorem graded_retain (G : Set (A × St)) {σ : SubState (A × St)} (h : Graded π p mat y f T σ) :
    Graded π p mat y f T (retain G σ) := by
  let _ := p.params
  exact retain_supp G h

theorem root_amt (x η w : ℝ≥0∞) : (x * (η * w)) ^ (2⁻¹ : ℝ) = η ^ (2⁻¹ : ℝ) * (x * w) ^ (2⁻¹ : ℝ) := by
  rw [mul_left_comm, root_mul]

theorem graded_mono {T T' : ℕ} {B : Type} [Fintype B] {σ : SubState (B × St)} (h : T ≤ T')
    (hg : Graded π p mat y f T σ) : Graded π p mat y f T' σ := by
  let _ := p.params
  exact QuerySupportedOn.mono hg (Set.Iic_subset_Iic.mpr h)

theorem graded_keep (G : Set St) {T : ℕ} {τ : SubState ((Unit × A) × St)}
    (h : Graded π p mat y f T τ) : Graded π p mat y f T (keep G τ) :=
  grade_keep π p mat y f G h

theorem graded_qpost (c : HwRead X Z (Finset S × M)) (r : c.Result) {T : ℕ} {σ : SubState (A × St)}
    (h : Graded π p mat y f T σ) : Graded π p mat y f (T + 1) (qpost m₀ c σ r) :=
  grade_qpost m₀ π p mat y f c r h

variable {G₁ G₂ s u} in
/-- The `h` read: what is already in `E` keeps its law; the read adds at most `ηH`. -/
theorem resH_cross (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hH : CrossH (A := A) m₀ π p mat y f G₂ s u T ηH E) (r₁ r₂) {τ : SubState (A × St)}
    (hτ : QuerySupportedOn Prod.snd (G₂ s r₁ r₂) τ.matrix)
    (hg : Graded π p mat y f T τ) :
    resH m₀ π s u a E r₁ r₂ τ ^ (2⁻¹ : ℝ) ≤ (avg a * diagMass {x : A × St | x.2 ∈ E} τ.matrix) ^ (2⁻¹ : ℝ) +
      (avg a * (ηH * wt τ)) ^ (2⁻¹ : ℝ) := by
  refine ((weight_resH m₀ π s u a E r₁ r₂).project {x | x.2 ∈ E} τ).trans (add_le_add ?_ ?_)
  · refine Compare.root_mono ((resH_le m₀ π s u a E r₁ r₂ _).trans (le_of_eq ?_))
    rw [resH_univ m₀ π s u a r₁ r₂ ((retain_supp _ hτ).imp fun t ht ↦ hG₂ r₁ r₂ ht), wt_retain_in]
  · refine Compare.root_mono (le_trans (le_of_eq ?_) ((hH r₁ r₂ a _ (retain_supp _ hτ) (supp_off E τ)
      (graded_retain π p mat y f _ hg)).trans ?_))
    · unfold resH
      exact tsum_congr fun r₃ ↦ by rw [diag_join_snd]
    · rw [mul_comm ηH, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (retain_le _ _) _) _

variable {G₁ G₂ s u} in
/-- The `k'` read and the `h` read after a `k` read. -/
theorem resK_cross (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hK' : CrossK' (A := A) m₀ π p mat y f G₁ s T ηK' E)
    (hH : CrossH (A := A) m₀ π p mat y f G₂ s u T ηH E) (r₁) {T' : ℕ} (hT : T' + 1 ≤ T)
    {τ : SubState (A × St)} (hτ : QuerySupportedOn Prod.snd (G₁ s r₁) τ.matrix)
    (hg : Graded π p mat y f T' τ) :
    resK m₀ π G₂ s u a E r₁ τ ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : A × St | x.2 ∈ E} τ.matrix) ^ (2⁻¹ : ℝ) +
        (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) * (avg a * wt τ) ^ (2⁻¹ : ℝ) := by
  set τ' := retain {x : A × St | x.2 ∈ E}ᶜ τ
  have hτ' : QuerySupportedOn Prod.snd (G₁ s r₁) τ'.matrix := retain_supp _ hτ
  have hg' : Graded π p mat y f T τ' :=
    graded_retain π p mat y f _ (graded_mono π p mat y f (by omega) hg)
  have h₂ (r₂ : Option Z × (Finset S × M)) :
      resH m₀ π s u a E r₁ r₂ (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂)) ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ^ (2⁻¹ : ℝ) +
        (avg a * (ηH * wt (qK' m₀ (wv π s r₁).1 τ' r₂))) ^ (2⁻¹ : ℝ) :=
    (resH_cross m₀ π p mat y f a E hG₂ hH r₁ r₂ (supp_join (supp_retain_self Prod.snd _ _))
      (graded_keep π p mat y f _ (graded_mono π p mat y f (by omega)
        (graded_qpost m₀ π p mat y f (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
          (graded_retain π p mat y f _ hg))))).trans
      (add_le_add (Compare.root_mono (mul_le_mul_right (diag_keep _ _) _))
        (Compare.root_mono (mul_le_mul_right (mul_le_mul_right (wt_keep _ _) _) _)))
  have hsum := rpow_inv_two_tsum_le_of_le_add h₂
  have hK'b := hK' r₁ τ' hτ' (supp_off E τ) hg'
  have e₁ : (∑' r₂, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ≤
      avg a * (ηK' * wt τ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hK'b.trans (mul_le_mul_right (retain_le _ _) _)) _
  have e₂ : (∑' r₂, avg a * (ηH * wt (qK' m₀ (wv π s r₁).1 τ' r₂))) ≤ avg a * (ηH * wt τ) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (mul_le_mul_right ((tsum_wt_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) τ').trans (retain_le _ _)) _) _
  have hb : resK m₀ π G₂ s u a E r₁ τ' ^ (2⁻¹ : ℝ) ≤
      (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) * (avg a * wt τ) ^ (2⁻¹ : ℝ) := by
    refine hsum.trans ((add_le_add (Compare.root_mono e₁) (Compare.root_mono e₂)).trans (le_of_eq ?_))
    rw [root_amt, root_amt, add_mul]
  refine ((weight_resK m₀ π G₂ s u a E r₁).project {x | x.2 ∈ E} τ).trans (add_le_add ?_ hb)
  refine Compare.root_mono ((resK_le m₀ π G₂ s u a E r₁ _).trans
    ((resK_univ m₀ π u a hG₂ r₁ _).trans ?_))
  rw [wt_retain_in]

variable {G₁ G₂ s u} in
/-- **One guarded call adds at most `√ηK + √ηK' + √ηH` in amplitude to the weighted mass of
`E`**; what was already in `E` keeps the uniform law of the call. -/
theorem cross_le (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hK : CrossK (A := A) m₀ π p mat y f s T ηK E)
    (hK' : CrossK' (A := A) m₀ π p mat y f G₁ s T ηK' E)
    (hH : CrossH (A := A) m₀ π p mat y f G₂ s u T ηH E) {t : ℕ} (ht : t + 2 ≤ T)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} σ.matrix)
    (hg : Graded π p mat y f t σ) :
    crossV m₀ π G₁ G₂ s u a E σ ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : A × St | x.2 ∈ E} σ.matrix) ^ (2⁻¹ : ℝ) +
        (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) * (avg a * wt σ) ^ (2⁻¹ : ℝ) := by
  set σ' := retain {x : A × St | x.2 ∈ E}ᶜ σ
  have hg' : Graded π p mat y f t σ' := graded_retain π p mat y f _ hg
  have h₁ (r₁ : Option Z × (Finset S × M)) :
      resK m₀ π G₂ s u a E r₁ (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁)) ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK m₀ s.1 σ' r₁).matrix) ^ (2⁻¹ : ℝ) +
        (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) * (avg a * wt (qK m₀ s.1 σ' r₁)) ^ (2⁻¹ : ℝ) :=
    (resK_cross m₀ π p mat y f a E hG₂ hK' hH r₁ (T' := t + 1) (by omega)
      (supp_join (supp_retain_self Prod.snd _ _))
      (graded_keep π p mat y f _ (graded_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ hg'))).trans
      (add_le_add (Compare.root_mono (mul_le_mul_right (diag_keep _ _) _))
        (mul_le_mul_right (Compare.root_mono (mul_le_mul_right (wt_keep _ _) _)) _))
  have hsum := Stopped.Costs.rpow_inv_two_tsum_le_mul_add
    (F := fun r₁ ↦ resK m₀ π G₂ s u a E r₁ (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁)))
    (τ := fun r₁ ↦ avg a * wt (qK m₀ s.1 σ' r₁))
    (t := fun r₁ ↦ avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK m₀ s.1 σ' r₁).matrix)
    (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) fun r₁ ↦ (h₁ r₁).trans_eq (add_comm _ _)
  have hKb := hK σ' (retain_supp _ hσ) (supp_off E σ) (graded_mono π p mat y f (by omega) hg')
  have e₁ : (∑' r₁, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK m₀ s.1 σ' r₁).matrix) ≤
      avg a * (ηK * wt σ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hKb.trans (mul_le_mul_right (retain_le _ _) _)) _
  have e₂ : (∑' r₁, avg a * wt (qK m₀ s.1 σ' r₁)) ≤ avg a * wt σ := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) σ').trans (retain_le _ _)) _
  have hb : crossV m₀ π G₁ G₂ s u a E σ' ^ (2⁻¹ : ℝ) ≤
      (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ)) * (avg a * wt σ) ^ (2⁻¹ : ℝ) := by
    refine hsum.trans ((add_le_add (mul_le_mul_right (Compare.root_mono e₂) _)
      (Compare.root_mono e₁)).trans (le_of_eq ?_))
    rw [root_amt, add_mul, add_mul, add_mul]
    ring
  refine ((weight_crossV m₀ π G₁ G₂ s u a E).project {x | x.2 ∈ E} σ).trans (add_le_add ?_ hb)
  refine Compare.root_mono ((crossV_le m₀ π G₁ G₂ s u a E _).trans
    ((crossV_univ m₀ π G₁ u a hG₂ _).trans ?_))
  rw [wt_retain_in]

end leanSphincs.QuantumGame.Qrpm.Trial
