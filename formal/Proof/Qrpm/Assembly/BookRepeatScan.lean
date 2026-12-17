module

public import Proof.Qrpm.Assembly.RepeatScan
public import Proof.Qrpm.Assembly.TrialCross
public import Proof.Quantum.StaticWave.Diagonal
public import Proof.Quantum.StaticWave.Reserve
public import Proof.Quantum.StaticWave.Pass

@[expose] public section

/-!
# Reserves through a repeated scan

On its page (`FixCall`, `RepV`), the actual call (`scanV false`) answers the page digest on every
branch and keeps every memory-blind diagonal mass and the weight exactly (`trial_mass`). Hence:

* `trial_wt`, `trial_predicted`: the branch sums of the weight and of every forecast of
  memory-blind events (`Cut.predicted`) equal their values before the call.
* `trial_repeat_reserve`: a continuation within `reserve (predicted B d n ·) (c · wt) wt k e` on
  every post-state, at the page digest, gives the same reserve before the call.
* `scan_repeat_reserve`: the same for a repeated scan on its page `RepV`, at the transcript of the
  page, for any invariant `I n` kept by every actual call (index `n` raised by `3`) and monotone in
  `n`.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Qrpm.Core Stopped Spec Private
open leanSphincs.QuantumGame.Qrom.Assembly.Trial (dec DSupp Supp DbFree)
open scoped Kronecker ENNReal

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg} (π : Equiv.Perm (X × Z))

local notation "St" => Live.State X Z S M

theorem memBlind_univ : MemBlind (Set.univ : Set St) := fun _ _ _ _ ↦ Iff.rfl

/-- **The weight is kept by a call on its page.** -/
theorem trial_wt (s : X × Z) (q : Ans) (u : X × Z → M → Option X → M) {ρ : SubState (A × St)}
    (hρ : DSupp (FixCall π s q) ρ.matrix) :
    ∑' r₁, ∑' r₂, ∑' r₃, wt (t₃ m₀ π false s u ρ r₁ r₂ r₃) = wt ρ := by
  simp only [← diag_univ]
  exact trial_mass m₀ π s q u memBlind_univ hρ

/-- **Every forecast of memory-blind events is kept by a call on its page.** -/
theorem trial_predicted {V : Type} [Fintype V] [Nonempty V] (B : Multiset V → Set St)
    (hB : ∀ d, MemBlind (B d)) (d : Multiset V) (nf : ℕ) (s : X × Z) (q : Ans)
    (u : X × Z → M → Option X → M) {ρ : SubState (A × St)} (hρ : DSupp (FixCall π s q) ρ.matrix) :
    ∑' r₁, ∑' r₂, ∑' r₃, predicted B d nf (t₃ m₀ π false s u ρ r₁ r₂ r₃) = predicted B d nf ρ := by
  have key : ∀ d' : Multiset V,
      ∑' r₁, ∑' r₂, ∑' r₃, mass (B d') (t₃ m₀ π false s u ρ r₁ r₂ r₃) = mass (B d') ρ :=
    fun d' ↦ by
      simp only [mass_diag]
      exact trial_mass m₀ π s q u (hB d') hρ
  unfold predicted forecast
  calc ∑' r₁, ∑' r₂, ∑' r₃, avg (fun t : Fin nf → V ↦
          mass (B (d + (List.ofFn t : Multiset V))) (t₃ m₀ π false s u ρ r₁ r₂ r₃))
      = avg (fun t : Fin nf → V ↦ ∑' r₁, ∑' r₂, ∑' r₃,
          mass (B (d + (List.ofFn t : Multiset V))) (t₃ m₀ π false s u ρ r₁ r₂ r₃)) := by
        simp only [avg_tsum]
    _ = _ := avg_congr fun t ↦ key _

/-- **A reserve through a call on its page.** -/
theorem trial_repeat_reserve {V : Type} [Fintype V] [Nonempty V] (B : Multiset V → Set St)
    (hB : ∀ d, MemBlind (B d)) (d : Multiset V) (nf : ℕ) (s : X × Z) (q : Ans)
    (u : X × Z → M → Option X → M) {F : HashOutput → SubState (A × St) → ℝ≥0∞}
    (hF : ∀ y, Payoff (F y)) {c k e : ℝ≥0∞} {ρ : SubState (A × St)}
    (hc : ∀ r₁ r₂ r₃, F (outq π s q) (t₃ m₀ π false s u ρ r₁ r₂ r₃) ^ (2⁻¹ : ℝ) ≤
      reserve (predicted B d nf (t₃ m₀ π false s u ρ r₁ r₂ r₃))
        (c * wt (t₃ m₀ π false s u ρ r₁ r₂ r₃)) (wt (t₃ m₀ π false s u ρ r₁ r₂ r₃)) k e)
    (hρ : DSupp (FixCall π s q) ρ.matrix) :
    trial m₀ π false s u F ρ ^ (2⁻¹ : ℝ) ≤ reserve (predicted B d nf ρ) (c * wt ρ) (wt ρ) k e := by
  rw [trial_fixed m₀ π s q u hF hρ]
  refine (reserve_tsum fun r₁ ↦ reserve_tsum fun r₂ ↦ reserve_tsum fun r₃ ↦ hc r₁ r₂ r₃).trans_eq ?_
  simp only [ENNReal.tsum_mul_left]
  rw [trial_predicted m₀ π B hB d nf s q u hρ, trial_wt m₀ π s q u hρ]

variable (inp : Base → GraphSigner.Input) (u : GraphRuntime.Staged.Mark M) (hit : HashOutput → Bool)

/-- **A reserve through a repeated scan on its page**, for an invariant `I n` kept by every actual
call (`n` raised by `3`) and monotone in `n`. -/
theorem scan_repeat_reserve {V : Type} [Fintype V] [Nonempty V] (B : Multiset V → Set St)
    (hB : ∀ d, MemBlind (B d)) (d : Multiset V) (nf : ℕ) (q : Base → Ans) (bs : List Base)
    {G : List (Base × HashOutput) → SubState (A × St) → ℝ≥0∞} (hG : ∀ tr, Payoff (G tr))
    {c k e : ℝ≥0∞} (I : ℕ → SubState (A × St) → Prop)
    (hI : ∀ n s u' (ρ : SubState (A × St)) r₁ r₂ r₃, I n ρ →
      I (n + 3) (t₃ m₀ π false s u' ρ r₁ r₂ r₃))
    (hmono : ∀ n n' (σ : SubState (A × St)), n ≤ n' → I n σ → I n' σ) (n : ℕ)
    (hc : ∀ σ : SubState (A × St), I (n + 3 * bs.length) σ →
      G (grindR hit (yq π inp q) bs) σ ^ (2⁻¹ : ℝ) ≤
        reserve (predicted B d nf σ) (c * wt σ) (wt σ) k e)
    {ρ : SubState (A × St)} (hI₀ : I n ρ) (hρ : DSupp (RepV π inp hit q bs) ρ.matrix) :
    scanV m₀ π inp u hit false bs G ρ ^ (2⁻¹ : ℝ) ≤
      reserve (predicted B d nf ρ) (c * wt ρ) (wt ρ) k e := by
  induction bs generalizing G ρ n with
  | nil => exact hc ρ (by simpa using hI₀)
  | cons b bs ih =>
    show trial m₀ π false (inState (inp b)) (u (inp b)) _ ρ ^ (2⁻¹ : ℝ) ≤ _
    have hE' : DbFree (if hit (yq π inp q b) then Set.univ else RepV (S := S) (M := M) π inp hit q bs) := by
      by_cases h : hit (yq π inp q b) = true
      · simp only [h, ↓reduceIte]
        exact fun _ _ _ _ _ ↦ trivial
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact dbFree_repV π inp hit q bs
    refine trial_repeat_reserve m₀ π B hB d nf (inState (inp b)) (q b) (u (inp b))
      (payoff_scan_step m₀ π inp u hit b bs hG) (fun r₁ r₂ r₃ ↦ ?_)
      (hρ.mono Set.inter_subset_left)
    have hσI := hI n (inState (inp b)) (u (inp b)) ρ r₁ r₂ r₃ hI₀
    have hσD := dsupp_t₃ m₀ π hE' (inState (inp b)) (u (inp b)) (hρ.mono Set.inter_subset_right)
      r₁ r₂ r₃
    change (if hit (yq π inp q b) then G [(b, yq π inp q b)] _ else
      scanV m₀ π inp u hit false bs (fun tr ↦ G ((b, yq π inp q b) :: tr)) _) ^ (2⁻¹ : ℝ) ≤ _
    by_cases h : hit (yq π inp q b) = true
    · simp only [h, ↓reduceIte]
      have e := hc _ (hmono _ _ _ (by simp only [List.length_cons]; omega) hσI)
      rwa [grindR_yq_cons, h, ite_eq_left rfl] at e
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      refine ih (fun tr ↦ hG _) (n + 3) (fun σ' hσ' ↦ ?_) hσI ?_
      · have e := hc σ' (by
          rw [List.length_cons, mul_add, mul_one, ← add_assoc, add_right_comm]
          exact hσ')
        rwa [grindR_yq_cons, ite_eq_right h] at e
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hσD
        exact hσD

end leanSphincs.QuantumGame.Qrpm.Trial
