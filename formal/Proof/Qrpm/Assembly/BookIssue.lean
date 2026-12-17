module

public import Proof.Qrpm.Assembly.BookClear
public import Proof.Qrpm.Assembly.BookFreshRule
public import Proof.Qrpm.Assembly.BookBackward
public import Proof.Qrpm.Assembly.BookAgain

@[expose] public section

/-!
# The request rule of the book

* `fresh_issue`: a fresh request (`mo m = none`) averaged over the new word `w`, through the clear
  projection `FixedSplit.clearOff` of the trial registry. For each `w`, `clear_alternative` gives
  either a projection of weight at most `2^-512`, paid by the fixed amplitude of the bound, or the
  book state, the grade and a fresh window on the projected substate, where `FreshRule` applies;
  projecting lowers the bank and the weight.
* `issue_ruleWith`: the request rule of every `accountWith B price v C room` whose bank event has
  `Laws`, whose price is monotone and whose fresh-request rule holds; `issue_rule` is the scalar
  instance.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M)
  (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

/-- The fixed amplitude is part of every bound. -/
theorem fixed_le_bound {J : QReg} {H : Type} (a : Cut.Account J H) {A : QReg} (h : H) (q s : ℕ)
    (ρ : SubState (A × J)) : a.fixed * Cut.wt ρ ^ (2⁻¹ : ℝ) ≤ a.bound h q s ρ := by
  unfold Cut.Account.bound Cut.reserve
  exact (mul_le_mul' le_self_add le_rfl).trans le_add_self

/-- A projection keeping at most `2^-512` of the weight is paid by the fixed amplitude. -/
theorem tiny_le_bound {J : QReg} {H : Type} (a : Cut.Account J H)
    (ha : ((2 : ℝ≥0∞) ^ 42)⁻¹ ≤ a.fixed) {A : QReg} (h : H) (q s : ℕ) {ρ : SubState (A × J)}
    {v x : ℝ≥0∞} (hv : v ≤ x)
    (hx : x ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ) : v ^ (2⁻¹ : ℝ) ≤ a.bound h q s ρ := by
  refine le_trans ?_ (fixed_le_bound a h q s ρ)
  calc v ^ (2⁻¹ : ℝ) ≤ (((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ) ^ (2⁻¹ : ℝ) :=
        Compare.root_mono (hv.trans hx)
    _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ * Cut.wt ρ ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Curves.root_inv_pow' 256 512 rfl]
    _ ≤ a.fixed * Cut.wt ρ ^ (2⁻¹ : ℝ) := by
        refine mul_le_mul' (le_trans ?_ ha) le_rfl
        exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))

/-- **One word of a fresh request**: from the alternative of `clear_alternative` on the projected
substate `ρ'`, of weight and bank at most those of `ρ`. -/
theorem fresh_oneWith (hp : Prepared π p P T y f t)
    (hfr : FreshRuleWith (M := M) π p P T y f t us m₀ B price v C room)
    {A E : QReg} (m : Req) (e : A ≃ U × E) (w : Word) {j : @Journal p.params} {l : Log}
    {mo : Cut.Memo} {q s : ℕ} {L : List Trial.Call} {n : ℕ} {ρ ρ' : SubState (A × Store p M)}
    (hm : mo m = none)
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo)
    (hsav : Saved π p P T y f j L) (hpages : L.length + (s + 1) * limit p ≤ 2^37)
    (hn : n + room q + calls p (s + 1) ≤ C)
    (k : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞) (hk : ∀ r, Cut.Payoff (k r))
    (hcont : ∀ r (j' : @Journal p.params) (τ : SubState (QReg.of (U × E) × Store p M)),
      ValidAt π p P T y f t C (room q) j' (l ++ [(m,r)]) (Function.update mo m (some w)) s τ →
        k r τ ^ (2⁻¹ : ℝ) ≤ (accountWith (M := M) π p P T y f t B price v C room).bound j' q s τ)
    (hle : Cut.wt ρ' ≤ Cut.wt ρ)
    (hbank : (accountWith (M := M) π p P T y f t B price v C room).bank j (s + 1) ρ' ≤
      (accountWith (M := M) π p P T y f t B price v C room).bank j (s + 1) ρ)
    (halt : Cut.wt ρ' ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ ∨
      ((letI := p.params; State π p P T y f t j.batches L ρ') ∧
        Trial.Graded π p (material p P T) y f n ρ' ∧
        QuerySupportedOn Prod.snd
          (letI := p.params;
            Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
          ρ'.matrix)) :
    (∑' r, k r ((Cut.request (oracle p m₀) (world p T y f) (Pruning.issue π p P T us) m E e w).post
      ρ' r)) ^ (2⁻¹ : ℝ) ≤
        (accountWith (M := M) π p P T y f t B price v C room).bound j q (s + 1) ρ := by
  rcases halt with htiny | ⟨hst', hg', hfresh⟩
  · exact tiny_le_bound (accountWith (M := M) π p P T y f t B price v C room) le_rfl j q (s + 1)
      ((Cut.Payoff.instrument _ k hk).le ρ') htiny
  · have hb := hfr hp m e w k hk j l mo q s L ρ' hm hcont hfit hsav hst' ⟨hpages, n, hn, hg'⟩ hfresh
    exact hb.trans (Cut.reserve_mono hbank (mul_le_mul' le_rfl hle) hle le_rfl le_rfl)

/-- **One word of a fresh request** for the scalar account. -/
theorem fresh_one (hp : Prepared π p P T y f t) (hfr : FreshRule (M := M) π p P T y f t us m₀)
    {A E : QReg} (m : Req) (e : A ≃ U × E) (w : Word) {j : @Journal p.params} {l : Log}
    {mo : Cut.Memo} {q s : ℕ} {L : List Trial.Call} {n : ℕ} {ρ ρ' : SubState (A × Store p M)}
    (hm : mo m = none)
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo)
    (hsav : Saved π p P T y f j L) (hpages : L.length + (s + 1) * limit p ≤ 2^37)
    (hn : n + q + calls p (s + 1) ≤ 2^72)
    (k : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞) (hk : ∀ r, Cut.Payoff (k r))
    (hcont : ∀ r (j' : @Journal p.params) (τ : SubState (QReg.of (U × E) × Store p M)),
      Valid π p P T y f t j' (l ++ [(m,r)]) (Function.update mo m (some w)) q s τ →
        k r τ ^ (2⁻¹ : ℝ) ≤ (account (M := M) π p P T y f t).bound j' q s τ)
    (hle : Cut.wt ρ' ≤ Cut.wt ρ)
    (hbank : (account (M := M) π p P T y f t).bank j (s + 1) ρ' ≤
      (account (M := M) π p P T y f t).bank j (s + 1) ρ)
    (halt : Cut.wt ρ' ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ * Cut.wt ρ ∨
      ((letI := p.params; State π p P T y f t j.batches L ρ') ∧
        Trial.Graded π p (material p P T) y f n ρ' ∧
        QuerySupportedOn Prod.snd
          (letI := p.params;
            Trial.FreshAll (Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
          ρ'.matrix)) :
    (∑' r, k r ((Cut.request (oracle p m₀) (world p T y f) (Pruning.issue π p P T us) m E e w).post
      ρ' r)) ^ (2⁻¹ : ℝ) ≤ (account (M := M) π p P T y f t).bound j q (s + 1) ρ :=
  letI := p.params
  fresh_oneWith π p P T y f t us m₀ _ _ _ _ _ hp hfr m e w hm hfit hsav hpages hn k hk hcont hle
    hbank halt

theorem wt_retain_inst {α : Type} [Fintype α] (i : DecidableEq α) (G : Set α) (ρ : SubState α) :
    Cut.wt (@Cut.retain α _ i G ρ) ≤ Cut.wt ρ := by
  exact @Cut.retain_le α _ i G ρ

/-- Projecting lowers a mass, for any decidability instance of the projection. -/
theorem mass_retain_inst {A : QReg} (i : DecidableEq (A × Store p M)) (B : Set (Store p M))
    (G : Set (A × Store p M)) (ρ : SubState (A × Store p M)) :
    Cut.mass (A := A) B (@Cut.retain _ _ i G ρ) ≤ Cut.mass (A := A) B ρ := by
  rw [Cut.mass_diag (A := A) B (@Cut.retain _ _ i G ρ), Cut.mass_diag (A := A) B ρ,
    @Trial.diag_retain (A × Store p M) _ i _ G ρ]
  exact diagMass_mono Set.inter_subset_left _

/-- Projecting lowers the bank of every `accountWith`. -/
theorem bank_retain_instWith {A : QReg} (i : DecidableEq (A × Store p M)) (j : @Journal p.params)
    (s : ℕ) (G : Set (A × Store p M)) (ρ : SubState (A × Store p M)) :
    (accountWith (M := M) π p P T y f t B price v C room).bank j s (@Cut.retain _ _ i G ρ) ≤
      (accountWith (M := M) π p P T y f t B price v C room).bank j s ρ := by
  let _ := p.params
  exact avg_mono fun _ ↦ mass_retain_inst p i _ G ρ

/-- Projecting lowers the bank. -/
theorem bank_retain_inst {A : QReg} (i : DecidableEq (A × Store p M)) (j : @Journal p.params)
    (s : ℕ) (G : Set (A × Store p M)) (ρ : SubState (A × Store p M)) :
    (account (M := M) π p P T y f t).bank j s (@Cut.retain _ _ i G ρ) ≤
      (account (M := M) π p P T y f t).bank j s ρ :=
  letI := p.params
  bank_retain_instWith π p P T y f t _ _ _ _ _ i j s G ρ

/-- **A fresh request**, averaged over its new word, stays within the bound. -/
theorem fresh_issueWith (hp : Prepared π p P T y f t)
    (hfr : FreshRuleWith (M := M) π p P T y f t us m₀ B price v C room)
    {A E : QReg} (m : Req) (e : A ≃ U × E) (j : @Journal p.params) (l : Log) (mo : Cut.Memo)
    (q s : ℕ) {inst : DecidableEq (A × Store p M)} (ρ : SubState (A × Store p M)) (hs : 1 ≤ s)
    (hv : ValidAt π p P T y f t C (room q) j l mo s ρ) (hm : mo m = none)
    (k : Cut.Memo → Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    (hk : ∀ t' r, Cut.Payoff (k t' r))
    (hcont : ∀ t' r (j' : @Journal p.params) (τ : SubState (QReg.of (U × E) × Store p M)),
      ValidAt π p P T y f t C (room q) j' (l ++ [(m,r)]) t' (s-1) τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤
          (accountWith (M := M) π p P T y f t B price v C room).bound j' q (s-1) τ) :
    (avg fun w : Word ↦ ∑' r, k (Function.update mo m (some w)) r
      ((Cut.request (oracle p m₀) (world p T y f) (Pruning.issue π p P T us) m E e w).post
        (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m w) ρ) r)) ^
          (2⁻¹ : ℝ) ≤
      (accountWith (M := M) π p P T y f t B price v C room).bound j q s ρ := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨hfit, L, hsav, hroom, hst⟩ := hv
  obtain ⟨n, hn, hg⟩ := hroom.space
  refine Curves.root_le_of_le_sq (avg_le fun w ↦ Curves.le_sq_of_root_le ?_)
  exact fresh_oneWith π p P T y f t us m₀ B price v C room hp hfr m e w hm hfit hsav hroom.pages hn
    (fun r ↦ k (Function.update mo m (some w)) r) (fun r ↦ hk _ r)
    (fun r j' σ hσ ↦ hcont _ r j' σ hσ) (wt_retain_inst inst _ ρ)
    (bank_retain_instWith π p P T y f t B price v C room inst j _ _ ρ)
    (clear_alternative (inst := inst) π p P T y f t m w hst hg)

/-- **A fresh request**, averaged over its new word, stays within the bound. -/
theorem fresh_issue (hp : Prepared π p P T y f t) (hfr : FreshRule (M := M) π p P T y f t us m₀)
    {A E : QReg} (m : Req) (e : A ≃ U × E) (j : @Journal p.params) (l : Log) (mo : Cut.Memo)
    (q s : ℕ) {inst : DecidableEq (A × Store p M)} (ρ : SubState (A × Store p M)) (hs : 1 ≤ s)
    (hv : Valid π p P T y f t j l mo q s ρ) (hm : mo m = none)
    (k : Cut.Memo → Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    (hk : ∀ t' r, Cut.Payoff (k t' r))
    (hcont : ∀ t' r (j' : @Journal p.params) (τ : SubState (QReg.of (U × E) × Store p M)),
      Valid π p P T y f t j' (l ++ [(m,r)]) t' q (s-1) τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤ (account (M := M) π p P T y f t).bound j' q (s-1) τ) :
    (avg fun w : Word ↦ ∑' r, k (Function.update mo m (some w)) r
      ((Cut.request (oracle p m₀) (world p T y f) (Pruning.issue π p P T us) m E e w).post
        (@Cut.retain _ _ inst (FixedSplit.clearOff M π p P y f (reg π p P T y t) A m w) ρ) r)) ^
          (2⁻¹ : ℝ) ≤
      (account (M := M) π p P T y f t).bound j q s ρ :=
  letI := p.params
  fresh_issueWith π p P T y f t us m₀ _ _ _ _ _ hp hfr m e j l mo q s ρ hs hv hm k hk hcont

/-- **The request rule of `accountWith B price v C room`** on a prepared world, for bank
laws, monotone price and the fresh-request rule: repeated requests by
`repeat_request`, fresh requests by `fresh_issue` from the fresh-request rule. -/
theorem issue_ruleWith (hp : Prepared π p P T y f t) (hB : Laws (M := M) π p P T y t B)
    (hprice : Base.Domination.Monotone' price)
    (hfr : FreshRuleWith (M := M) π p P T y f t us m₀ B price v C room) :
    letI := p.params
    Cut.IssueRule (oracle p m₀) (world p T y f) (issue π p P T us)
      (FixedSplit.clearOff M π p P y f (reg π p P T y t))
      (bookRWith π p P T y f t B price v C room m₀) := by
  let _ := p.params
  intro A m E e j l mo q s ρ hs hv k hk hcont
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcont
  unfold Cut.Account.bound at hcont ⊢
  unfold bookRWith at hv hcont ⊢
  dsimp only at hv hcont ⊢
  have hc : ∀ t' r (j' : @Journal p.params) (τ : SubState (QReg.of (U × E) × Store p M)),
      ValidAt π p P T y f t C (room q) j' (l ++ [(m,r)]) t' s' τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤
          (accountWith (M := M) π p P T y f t B price v C room).bound j' q s' τ := by
    intro t' r j' τ hτ
    unfold Cut.Account.bound
    exact hcont t' r j' τ hτ
  unfold Cut.issue
  rcases hm : mo m with _ | w
  · dsimp only
    refine le_of_le_of_eq
      (fresh_issueWith π p P T y f t us m₀ B price v C room hp hfr m e j l mo q (s' + 1) ρ
        (by omega) hv hm k hk hc) ?_
    unfold Cut.Account.bound
    rfl
  · dsimp only
    have h := repeat_requestWith π p P T y f t us m₀ m e B price v C room hB hprice hp hv hm
      (fun r ↦ hk mo r)
      (fun r j' σ hσ ↦ hc mo r j' σ hσ)
    unfold Cut.Account.bound at h
    exact h

/-- **The request rule of the book** on a prepared world. -/
theorem issue_rule (hp : Prepared π p P T y f t) (hfr : FreshRule (M := M) π p P T y f t us m₀) :
    letI := p.params
    Cut.IssueRule (oracle p m₀) (world p T y f) (issue π p P T us)
      (FixedSplit.clearOff M π p P y f (reg π p P T y t)) (bookR π p P T y f t m₀) :=
  letI := p.params
  issue_ruleWith π p P T y f t us m₀ _ _ _ _ _ hp (laws_bad π p P T y f t) price_mono hfr

end leanSphincs.QuantumGame.Qrpm.Book
