module

public import Proof.Qrpm.Assembly.TrialWit
public import Proof.Qrpm.Assembly.TrialCross

@[expose] public section

/-!
# Crossings with witnessed records

The `k'` and `h` reads of a guarded call need only enter an event from outside on the states
whose `k` (and `k'`) databases record the answers just measured (`WG₁`, `WG₂`). The mass off the
witnesses is paid by the record law of the fresh reads (`miss_qK`, `miss_qK'`): at most
`2 |Z|⁻¹` of the weight per read. Then (`cross_leW`)

`√(crossV a E σ) ≤ √(avg a · mass E σ) + (√ηK + √ηK' + √ηH + 2 √(2 |Z|⁻¹)) · √(avg a · wt σ)`.

The game guards `G₁`, `G₂` are unchanged; the witnesses enter the cost only.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private Paths Load
open scoped Kronecker ENNReal ComplexOrder

/-- Minkowski over a sum, with three terms. -/
theorem tsum3 {κ : Type*} {F a b c : κ → ℝ≥0∞} (k : ℝ≥0∞)
    (h : ∀ r, F r ^ (2⁻¹ : ℝ) ≤ a r ^ (2⁻¹ : ℝ) + k * b r ^ (2⁻¹ : ℝ) + c r ^ (2⁻¹ : ℝ)) :
    (∑' r, F r) ^ (2⁻¹ : ℝ) ≤
      (∑' r, a r) ^ (2⁻¹ : ℝ) + k * (∑' r, b r) ^ (2⁻¹ : ℝ) + (∑' r, c r) ^ (2⁻¹ : ℝ) := by
  have hsq (x : ℝ≥0∞) : (x ^ 2) ^ (2⁻¹ : ℝ) = x := by
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ENNReal.rpow_rpow_inv two_ne_zero]
  have h₁ := Stopped.Costs.rpow_inv_two_tsum_le_mul_add (F := F) (τ := b)
    (t := fun r ↦ (a r ^ (2⁻¹ : ℝ) + c r ^ (2⁻¹ : ℝ)) ^ 2) k fun r ↦ by
      rw [hsq]
      exact (h r).trans (le_of_eq (by ring))
  have h₂ := rpow_inv_two_tsum_le_of_le_add
    (t := fun r ↦ (a r ^ (2⁻¹ : ℝ) + c r ^ (2⁻¹ : ℝ)) ^ 2) (a := a) (b := c) fun r ↦ by
      rw [hsq]
  calc _ ≤ _ := h₁
    _ ≤ k * (∑' r, b r) ^ (2⁻¹ : ℝ) + ((∑' r, a r) ^ (2⁻¹ : ℝ) + (∑' r, c r) ^ (2⁻¹ : ℝ)) :=
        add_le_add le_rfl h₂
    _ = _ := by ring

theorem supp_and {B D : Type} {g : B → D} {C₁ C₂ : Set D} {ρ : Matrix B B ℂ}
    (h₁ : QuerySupportedOn g C₁ ρ) (h₂ : QuerySupportedOn g C₂ ρ) :
    QuerySupportedOn g (C₁ ∩ C₂) ρ :=
  fun a b h ↦ ⟨⟨(h₁ a b h).1, (h₂ a b h).1⟩, ⟨(h₁ a b h).2, (h₂ a b h).2⟩⟩

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M
local notation "Rk" => Option Z × (Finset S × M)

/-- A fresh `k` read answers some value. -/
theorem suppK_some (x : X) {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd {t | Fresh false x t} σ.matrix) (r : Rk) :
    QuerySupportedOn Prod.snd {_t : St | r.1.isSome} (qK m₀ x σ r).matrix := by
  obtain ⟨o, w⟩ := r
  cases o with
  | none =>
    rw [show (qK m₀ x σ (none, w)).matrix = 0 from none_readK m₀ w hσ]
    exact querySupportedOn_zero _ _
  | some z => exact fun _ _ _ ↦ ⟨rfl, rfl⟩

variable (p : Profile) (mat : @Mat p.params) (y : @Round p.params → X) (f : JointKey)

variable (G₁ : X × Z → Option Z × (Finset S × M) → Set (Live.State X Z S M))
  (G₂ : X × Z → Option Z × (Finset S × M) → Option Z × (Finset S × M) → Set (Live.State X Z S M))

/-- The states the first guard admits whose `k` database records the `k` answer. -/
def WG₁ (s : X × Z) (r₁ : Rk) : Set St :=
  {t | t ∈ G₁ s r₁ ∧ r₁.1.isSome ∧ t.1.2.1 s.1 = r₁.1}

/-- The states the second guard admits after an admitted first read, whose `k` and `k'`
databases record the two answers. -/
def WG₂ (s : X × Z) (r₁ r₂ : Rk) : Set St :=
  {t | t ∈ G₂ s r₁ r₂ ∧ (G₁ s r₁).Nonempty ∧ r₁.1.isSome ∧ t.1.2.1 s.1 = r₁.1 ∧
    r₂.1.isSome ∧ t.1.2.2 (wv π s r₁).1 = r₂.1}

variable (s : X × Z) (u : X × Z → M → Option X → M) (a : HashOutput → ℝ≥0∞)
  (E : Set (Live.State X Z S M))

variable {T : ℕ} {ηK ηK' ηH : ℝ≥0∞}

variable {G₁ G₂ s u} in
/-- The `k'` and `h` reads after a `k` read, on witnessed states. -/
theorem resK_crossW (hG₁ : ∀ r₁, G₁ s r₁ ⊆ {t | Fresh true (wv π s r₁).1 t})
    (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hK' : CrossK' (A := A) m₀ π p mat y f (WG₁ G₁) s T ηK' E)
    (hH : CrossH (A := A) m₀ π p mat y f (WG₂ π G₁ G₂) s u T ηH E) (r₁ : Rk) {T' : ℕ}
    (hT : T' + 1 ≤ T) {τ : SubState (A × St)}
    (hτ : QuerySupportedOn Prod.snd (WG₁ G₁ s r₁) τ.matrix) (hg : Graded π p mat y f T' τ) :
    resK m₀ π G₂ s u a E r₁ τ ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : A × St | x.2 ∈ E} τ.matrix) ^ (2⁻¹ : ℝ) +
        (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) + (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) *
          (avg a * wt τ) ^ (2⁻¹ : ℝ) := by
  set ω := 2 * (Fintype.card Z : ℝ≥0∞)⁻¹
  set τ' := retain {x : A × St | x.2 ∈ E}ᶜ τ
  have hτ' : QuerySupportedOn Prod.snd (WG₁ G₁ s r₁) τ'.matrix := retain_supp _ hτ
  have hτf : QuerySupportedOn Prod.snd {t | Fresh true (wv π s r₁).1 t} τ'.matrix :=
    hτ'.imp fun t ht ↦ hG₁ r₁ ht.1
  have hg' : Graded π p mat y f T τ' :=
    graded_retain π p mat y f _ (graded_mono π p mat y f (by omega) hg)
  have hW (r₂ : Rk) : QuerySupportedOn Prod.snd
      {t : St | (G₁ s r₁).Nonempty ∧ r₁.1.isSome ∧ t.1.2.1 s.1 = r₁.1 ∧ r₂.1.isSome}
      (qK' m₀ (wv π s r₁).1 τ' r₂).matrix := by
    obtain ⟨o, w⟩ := r₂
    cases o with
    | none =>
      rw [show (qK' m₀ (wv π s r₁).1 τ' (none, w)).matrix = 0 from none_readK' m₀ w hτf]
      exact querySupportedOn_zero _ _
    | some z =>
      exact supp_qpost m₀ (liftRead (.readK' (wv π s r₁).1 keepR)) (some z, w)
        (Q := WG₁ G₁ s r₁)
        (Q' := {t : St | (G₁ s r₁).Nonempty ∧ r₁.1.isSome ∧ t.1.2.1 s.1 = r₁.1 ∧
          (some z, w).1.isSome}) (fun t t' hk ht ↦
          ⟨⟨t', ht.1⟩, ht.2.1, by rw [(kraus_readK' hk).2]; exact ht.2.2, rfl⟩) hτ'
  have h₂ (r₂ : Rk) :
      resH m₀ π s u a E r₁ r₂ (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂)) ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E}
          (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ^ (2⁻¹ : ℝ) +
        1 * (avg a * (ηH * wt (qK' m₀ (wv π s r₁).1 τ' r₂))) ^ (2⁻¹ : ℝ) +
        (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 ≠ r₂.1}}
          (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ^ (2⁻¹ : ℝ) := by
    have hg₂ : Graded π p mat y f T (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂)) :=
      graded_keep π p mat y f _ (graded_mono π p mat y f hT
        (graded_qpost m₀ π p mat y f (liftRead (.readK' (wv π s r₁).1 keepR)) r₂
          (graded_retain π p mat y f _ hg)))
    have hs₂ : QuerySupportedOn Prod.snd (G₂ s r₁ r₂)
        (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂)).matrix :=
      supp_join (supp_retain_self Prod.snd _ _)
    have hwit : QuerySupportedOn Prod.snd (WG₂ π G₁ G₂ s r₁ r₂)
        (retain {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}
          (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂))).matrix := by
      have h1 := retain_supp {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}
        (supp_and hs₂ (supp_keep (G₂ s r₁ r₂) (hW r₂)))
      have h2 : QuerySupportedOn Prod.snd {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}
          (retain {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}
            (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂))).matrix :=
        supp_retain_self Prod.snd _ _
      exact (supp_and h1 h2).imp fun t ⟨⟨hg, hn, hs, he, hs'⟩, hw⟩ ↦ ⟨hg, hn, hs, he, hs', hw⟩
    have hproj := (weight_resH m₀ π s u a E r₁ r₂).project
      {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}
      (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂))
    have hA := resH_cross m₀ π p mat y f a E (G₂ := WG₂ π G₁ G₂)
      (fun r₁ r₂ t ht ↦ hG₂ r₁ r₂ ht.1) hH r₁ r₂ hwit (graded_retain π p mat y f _ hg₂)
    have hB : resH m₀ π s u a E r₁ r₂
        (retain {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}ᶜ
          (keep (G₂ s r₁ r₂) (qK' m₀ (wv π s r₁).1 τ' r₂))) ≤
        avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 ≠ r₂.1}}
          (qK' m₀ (wv π s r₁).1 τ' r₂).matrix := by
      refine (resH_le m₀ π s u a E r₁ r₂ _).trans ?_
      rw [resH_univ m₀ π s u a r₁ r₂ ((retain_supp _ hs₂).imp fun t ht ↦ hG₂ r₁ r₂ ht), wt_retain,
        show {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}}ᶜ =
          {x : A × St | x.2 ∈ {t : St | t.1.2.2 (wv π s r₁).1 = r₂.1}ᶜ} from rfl,
        keep, diag_join_snd, diag_retain]
      exact mul_le_mul_right (diagMass_mono Set.inter_subset_left _) _
    refine hproj.trans ?_
    rw [one_mul]
    refine add_le_add (hA.trans (add_le_add ?_ ?_)) (Compare.root_mono hB)
    · refine Compare.root_mono (mul_le_mul_right ?_ _)
      rw [diag_retain]
      exact (diagMass_mono Set.inter_subset_left _).trans (diag_keep _ _)
    · exact Compare.root_mono (mul_le_mul_right (mul_le_mul_right
        ((retain_le _ _).trans (wt_keep _ _)) _) _)
  have hsum := tsum3 1 h₂
  have e₁ : (∑' r₂, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E}
      (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ≤ avg a * (ηK' * wt τ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((hK' r₁ τ' hτ' (supp_off E τ) hg').trans
      (mul_le_mul_right (retain_le _ _) _)) _
  have e₂ : (∑' r₂, avg a * (ηH * wt (qK' m₀ (wv π s r₁).1 τ' r₂))) ≤ avg a * (ηH * wt τ) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (mul_le_mul_right ((tsum_wt_qpost m₀
      (liftRead (.readK' (wv π s r₁).1 keepR)) τ').trans (retain_le _ _)) _) _
  have e₃ : (∑' r₂, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St |
      t.1.2.2 (wv π s r₁).1 ≠ r₂.1}} (qK' m₀ (wv π s r₁).1 τ' r₂).matrix) ≤
      avg a * (ω * wt τ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((miss_qK' m₀ (wv π s r₁).1 hτf).trans
      (mul_le_mul_right (retain_le _ _) _)) _
  have hb : resK m₀ π G₂ s u a E r₁ τ' ^ (2⁻¹ : ℝ) ≤
      (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) + ω ^ (2⁻¹ : ℝ)) * (avg a * wt τ) ^ (2⁻¹ : ℝ) := by
    refine hsum.trans ((add_le_add (add_le_add (Compare.root_mono e₁)
      (mul_le_mul_right (Compare.root_mono e₂) _)) (Compare.root_mono e₃)).trans (le_of_eq ?_))
    rw [root_amt, root_amt, root_amt]
    ring
  refine ((weight_resK m₀ π G₂ s u a E r₁).project {x | x.2 ∈ E} τ).trans (add_le_add ?_ hb)
  refine Compare.root_mono ((resK_le m₀ π G₂ s u a E r₁ _).trans
    ((resK_univ m₀ π u a hG₂ r₁ _).trans ?_))
  rw [wt_retain_in]

variable {G₁ G₂ s u} in
/-- **One guarded call with witnessed crossings adds at most
`√ηK + √ηK' + √ηH + 2 √(2 |Z|⁻¹)` in amplitude to the weighted mass of `E`.** -/
theorem cross_leW (hG₁ : ∀ r₁, G₁ s r₁ ⊆ {t | Fresh true (wv π s r₁).1 t})
    (hG₂ : ∀ r₁ r₂, G₂ s r₁ r₂ ⊆ {t | FreshH (cv π s r₁ r₂) t})
    (hK : CrossK (A := A) m₀ π p mat y f s T ηK E)
    (hK' : CrossK' (A := A) m₀ π p mat y f (WG₁ G₁) s T ηK' E)
    (hH : CrossH (A := A) m₀ π p mat y f (WG₂ π G₁ G₂) s u T ηH E) {t : ℕ} (ht : t + 2 ≤ T)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} σ.matrix)
    (hg : Graded π p mat y f t σ) :
    crossV m₀ π G₁ G₂ s u a E σ ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : A × St | x.2 ∈ E} σ.matrix) ^ (2⁻¹ : ℝ) +
        (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) +
          2 * (2 * (Fintype.card Z : ℝ≥0∞)⁻¹) ^ (2⁻¹ : ℝ)) * (avg a * wt σ) ^ (2⁻¹ : ℝ) := by
  set ω := 2 * (Fintype.card Z : ℝ≥0∞)⁻¹
  set σ' := retain {x : A × St | x.2 ∈ E}ᶜ σ
  have hg' : Graded π p mat y f t σ' := graded_retain π p mat y f _ hg
  have hσf : QuerySupportedOn Prod.snd {t | Fresh false s.1 t} σ'.matrix := retain_supp _ hσ
  have h₁ (r₁ : Rk) :
      resK m₀ π G₂ s u a E r₁ (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁)) ^ (2⁻¹ : ℝ) ≤
      (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E} (qK m₀ s.1 σ' r₁).matrix) ^ (2⁻¹ : ℝ) +
        (ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) + ω ^ (2⁻¹ : ℝ)) *
          (avg a * wt (qK m₀ s.1 σ' r₁)) ^ (2⁻¹ : ℝ) +
        (avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St | t.1.2.1 s.1 ≠ r₁.1}}
          (qK m₀ s.1 σ' r₁).matrix) ^ (2⁻¹ : ℝ) := by
    have hg₁ : Graded π p mat y f (t + 1) (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁)) :=
      graded_keep π p mat y f _ (graded_qpost m₀ π p mat y f (liftRead (.readK s.1 keepR)) r₁ hg')
    have hs₁ : QuerySupportedOn Prod.snd (G₁ s r₁) (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁)).matrix :=
      supp_join (supp_retain_self Prod.snd _ _)
    have hwit : QuerySupportedOn Prod.snd (WG₁ G₁ s r₁)
        (retain {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}}
          (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁))).matrix := by
      have h1 := retain_supp {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}}
        (supp_and hs₁ (supp_keep (G₁ s r₁) (suppK_some m₀ s.1 hσf r₁)))
      have h2 : QuerySupportedOn Prod.snd {t : St | t.1.2.1 s.1 = r₁.1}
          (retain {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}}
            (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁))).matrix :=
        supp_retain_self Prod.snd _ _
      exact (supp_and h1 h2).imp fun t ⟨⟨hg, hs⟩, hw⟩ ↦ ⟨hg, hs, hw⟩
    have hproj := (weight_resK m₀ π G₂ s u a E r₁).project
      {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}} (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁))
    have hA := resK_crossW m₀ π p mat y f a E hG₁ hG₂ hK' hH r₁ (T' := t + 1) (by omega) hwit
      (graded_retain π p mat y f _ hg₁)
    have hB : resK m₀ π G₂ s u a E r₁
        (retain {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}}ᶜ
          (keep (G₁ s r₁) (qK m₀ s.1 σ' r₁))) ≤
        avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St | t.1.2.1 s.1 ≠ r₁.1}}
          (qK m₀ s.1 σ' r₁).matrix := by
      refine (resK_le m₀ π G₂ s u a E r₁ _).trans ((resK_univ m₀ π u a hG₂ r₁ _).trans ?_)
      rw [wt_retain,
        show {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}}ᶜ =
          {x : A × St | x.2 ∈ {t : St | t.1.2.1 s.1 = r₁.1}ᶜ} from rfl,
        keep, diag_join_snd, diag_retain]
      exact mul_le_mul_right (diagMass_mono Set.inter_subset_left _) _
    refine hproj.trans (add_le_add (hA.trans (add_le_add ?_ ?_)) (Compare.root_mono hB))
    · refine Compare.root_mono (mul_le_mul_right ?_ _)
      rw [diag_retain]
      exact (diagMass_mono Set.inter_subset_left _).trans (diag_keep _ _)
    · exact mul_le_mul_right (Compare.root_mono (mul_le_mul_right
        ((retain_le _ _).trans (wt_keep _ _)) _)) _
  have hsum := tsum3 _ h₁
  have hKb := hK σ' hσf (supp_off E σ) (graded_mono π p mat y f (by omega) hg')
  have e₁ : (∑' r₁, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ E}
      (qK m₀ s.1 σ' r₁).matrix) ≤ avg a * (ηK * wt σ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hKb.trans (mul_le_mul_right (retain_le _ _) _)) _
  have e₂ : (∑' r₁, avg a * wt (qK m₀ s.1 σ' r₁)) ≤ avg a * wt σ := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((tsum_wt_qpost m₀ (liftRead (.readK s.1 keepR)) σ').trans
      (retain_le _ _)) _
  have e₃ : (∑' r₁, avg a * diagMass {x : (Unit × A) × St | x.2 ∈ {t : St |
      t.1.2.1 s.1 ≠ r₁.1}} (qK m₀ s.1 σ' r₁).matrix) ≤ avg a * (ω * wt σ) := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((miss_qK m₀ s.1 hσf).trans (mul_le_mul_right (retain_le _ _) _)) _
  have hb : crossV m₀ π G₁ G₂ s u a E σ' ^ (2⁻¹ : ℝ) ≤
      (ηK ^ (2⁻¹ : ℝ) + ηK' ^ (2⁻¹ : ℝ) + ηH ^ (2⁻¹ : ℝ) + 2 * ω ^ (2⁻¹ : ℝ)) *
        (avg a * wt σ) ^ (2⁻¹ : ℝ) := by
    refine hsum.trans ((add_le_add (add_le_add (Compare.root_mono e₁)
      (mul_le_mul_right (Compare.root_mono e₂) _)) (Compare.root_mono e₃)).trans (le_of_eq ?_))
    rw [root_amt, root_amt]
    ring
  refine ((weight_crossV m₀ π G₁ G₂ s u a E).project {x | x.2 ∈ E} σ).trans (add_le_add ?_ hb)
  refine Compare.root_mono ((crossV_le m₀ π G₁ G₂ s u a E _).trans
    ((crossV_univ m₀ π G₁ u a hG₂ _).trans ?_))
  rw [wt_retain_in]

end leanSphincs.QuantumGame.Qrpm.Trial
