module

public import Proof.Qrpm.Multi.Meter
public import Proof.Quantum.Multi.Backward
public import Proof.Quantum.Multi.Budgets

@[expose] public section

/-!
# Physical request meter and forecast residuals

Every signing command spends a physical attempt, even a repeat or failure. The pooled forecast
has that many views left. The separate forecast instead tracks `s + 1 - used u` for every user:
`1` means still eligible with no views left, `0` means permanently ineligible. No residual
prevents an actual signing call. At a returning leaf only the selected user must be eligible.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum StaticWave.Cut
open scoped ENNReal

variable {n : ℕ} {J : Type} {T : J → QReg} {D : QReg} {C H Q : Type}

section induction

variable (val : ∀ {A : QReg}, SourceTree n T (QuantumComp₂.Leaf U (Forgery n)) A → C → SubState (A × D) → ℝ≥0∞)
  (layer : LayerMap T D) (iss : IssueMap n D C) (book : MeterBook D C H Q) (c : ℝ≥0∞)
  (cost : Q → TaggedPort n J → ℕ) (eligible allows : (Q → ℕ) → Fin n → Prop)

/-- The compositional laws of the metered induction: terminal, local, whole layer and one
attempt. -/
structure MeterRules : Prop where
  leaf : ∀ {A : QReg} (x : QuantumComp₂.Leaf U (Forgery n) A) g (cl : C) h r cap (ρ : SubState (A × D)),
    eligible cap x.2.1 → book.valid g cl h r cap ρ → val (.pure x) cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g 0 r cap ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl h r cap ρ →
    let d := (LocalSig.Interp.instruments o).frame D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) g cl h r cap (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) g cap (d.post ρ b)) ≤ book.bank g cap ρ
  layer : ∀ {A : QReg} (b : J) (E : QReg) (e : A ≃ T b × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), book.valid g cl (h+1) r cap ρ →
    book.valid g cl h r cap (layer b E e ρ) ∧ book.Grows c g cap ρ (layer b E e ρ)
  request : ∀ {A : QReg} (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) g (cl : C) h r cap
    (ρ : SubState (A × D)), allows cap u → book.valid g cl h (r+1) cap ρ →
    ∀ f : C → Resp → SubState (QReg.of (U × E) × D) → ℝ≥0∞, (∀ c' r', Payoff (f c' r')) →
      (∀ c' r' g' τ, book.valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
        f c' r' τ ^ (2⁻¹ : ℝ) ≤ book.bound c g' h r (ReserveBook.after cost cap (.sign u m)) τ) →
      iss u m E e cl ρ f ^ (2⁻¹ : ℝ) ≤ book.bound c g h (r+1) cap ρ

variable {val layer iss book c cost eligible allows}

/-- **Metered backward induction.** With `h` layers, `r` attempts and capacities `cap` left, the
root of the value is at most `√bank + (verify + h c) √(rate wt) + (fixed + r fee) √wt`. -/
theorem metered_backward (hv : Unfolds val layer iss)
    (rules : MeterRules val layer iss book c cost eligible allows)
    {s : ℕ} (ok : (Fin n → ℕ) → ℕ → (Q → ℕ) → Prop)
    (finish : ∀ {used r cap u}, ok used r cap → used u ≤ s → eligible cap u)
    (next : ∀ {used r cap}, ok used (r+1) cap → ∀ u m, allows cap u ∧
      ok (fun i ↦ used i + atUser i (.sign (J := J) u m)) r
        (ReserveBook.after cost cap (.sign u m)))
    {A : QReg} (x : SourceTree n T (QuantumComp₂.Leaf U (Forgery n)) A) {h r : ℕ}
    {cap : Q → ℕ} (hh : x.IsChargeBound (charge direct) h)
    (hr : x.IsChargeBound (charge signing) r) {used : Fin n → ℕ}
    (hs : TargetBound s used x) (hok : ok used r cap)
    (g : H) (cl : C) (ρ : SubState (A × D)) (hi : book.valid g cl h r cap ρ) :
    val x cl ρ ^ (2⁻¹ : ℝ) ≤ book.bound c g h r cap ρ := by
  induction x using IFreeM.inductionOn generalizing h r cap used g cl with
  | pure A x =>
    rw [TargetBound] at hs
    exact (rules.leaf x g cl h r cap ρ (finish hok hs) hi).trans (book.bound_mono c g (Nat.zero_le h) le_rfl cap ρ)
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hh hr
    rw [TargetBound] at hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,contract⟩ := rules.prim o g cl h r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.prim o k' cl ρ)).trans_le ?_
      refine book.local_step (Y := LocalSig.instruments.next o) c
        ((LocalSig.Interp.instruments o).frame D) contract fun b ↦ ?_
      exact ih (ULift.up b) (hh.2 _) (hr.2 _) (hs _) hok g cl _ (keep b)
    cases i with
    | direct b =>
      obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by have : 1 ≤ h := hh.1; omega⟩
      obtain ⟨keep,grow⟩ := rules.layer b E e g cl h₀ r cap ρ hi
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.direct b E e k' cl ρ)).trans_le ?_
      have hh' := hh.2 (ULift.up ())
      have hr' := hr.2 (ULift.up ())
      change IFreeM.IsChargeBound _ _ (h₀ + 1 - 1) at hh'
      change IFreeM.IsChargeBound _ _ (r - 0) at hr'
      rw [Nat.add_sub_cancel] at hh'
      rw [Nat.sub_zero] at hr'
      exact (ih (ULift.up ()) hh' hr' (hs _) hok g cl _ keep).trans (book.layer_step c grow)
    | sign u m =>
      obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by have : 1 ≤ r := hr.1; omega⟩
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (hv.sign u m E e k' cl ρ)).trans_le ?_
      obtain ⟨permit, hok'⟩ := next hok u m
      refine rules.request u m E e g cl h r₀ cap ρ permit hi _
        (fun c' _ ↦ hv.payoff _ c') fun c' r' g' τ hτ ↦ ?_
      have hh' := hh.2 (ULift.up r')
      have hr' := hr.2 (ULift.up r')
      change IFreeM.IsChargeBound _ _ (h - 0) at hh'
      change IFreeM.IsChargeBound _ _ (r₀ + 1 - 1) at hr'
      rw [Nat.sub_zero] at hh'
      rw [Nat.add_sub_cancel] at hr'
      exact ih (ULift.up r') hh' hr' (hs _) hok' g' c' τ hτ

end induction

/-- The square of a root bound: `√v ≤ e √w` gives `v ≤ e² w`. -/
theorem le_sq_of_root {v e w : ℝ≥0∞} (h : v ^ (2⁻¹ : ℝ) ≤ e * w ^ (2⁻¹ : ℝ)) : v ≤ e ^ 2 * w := by
  rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_two] at h
  exact h

/-! ## Bounded adversaries -/

variable {P : ℕ} {I : Type} {R : I → QReg}
  {val : ∀ {A : QReg}, SourceTree n (Parallel.reg P R) (QuantumComp₂.Leaf U (Forgery n)) A → C →
    SubState (A × D) → ℝ≥0∞} {layer : LayerMap (Parallel.reg P R) D} {iss : IssueMap n D C}
  {c : ℝ≥0∞}

/-- **Pooled capacity.** A bounded adversary with `q` layers at the attempt meter and pooled
capacity `t = min B (n * 2^27)`. -/
theorem metered_pooled (hv : Unfolds val layer iss)
    {pool : MeterBook D C H Unit} (rules : MeterRules val layer iss pool c pooledCost
      (fun _ _ ↦ True) (fun cap _ ↦ 0 < cap ()))
    {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : pool.valid g cl q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ pool.bound c g q (min B (n * 2^27)) (fun _ ↦ min B (n * 2^27)) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules (s := s) (fun _ r cap ↦ cap () = r)
    (fun _ _ ↦ trivial) (fun hc _ _ ↦ ⟨by omega, by
      simp only [ReserveBook.after, pooledCost, signing]
      omega⟩) (a pk) ht.1 ht.2.1 ht.2.2 rfl g cl ρ hi

/-- **Separate capacities.** A bounded adversary with `q` layers at the attempt meter
`t = min B (n * 2^27)` and residual `s+1` encoding eligibility and `s` available views. -/
theorem metered_separate (hv : Unfolds val layer iss)
    {sep : MeterBook D C H (Fin n)} (rules : MeterRules val layer iss sep c separateCost
      (fun cap u ↦ 0 < cap u) (fun _ _ ↦ True))
    {a : Adversary n P R} {q B s : ℕ} (ha : Capped a q B s) (pk : Fin n → PK) (g : H) (cl : C)
    (ρ : SubState (U × D)) (hi : sep.valid g cl q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ) :
    val (a pk) cl ρ ^ (2⁻¹ : ℝ) ≤ sep.bound c g q (min B (n * 2^27)) (fun _ ↦ s + 1) ρ :=
  have ht := ha.tighten pk
  metered_backward hv rules (s := s) (fun used _ cap ↦ ∀ i, cap i = s + 1 - used i)
    (fun {used r cap u} hk hu ↦ by rw [hk]; omega)
    (fun hk u m ↦ ⟨trivial, fun i ↦ by
      simp only [ReserveBook.after, separateCost, hk, Nat.sub_sub]⟩) (a pk) ht.1 ht.2.1 ht.2.2 (fun _ ↦ rfl) g cl ρ hi

end leanSphincs.QuantumGame.Multi.Qrpm
