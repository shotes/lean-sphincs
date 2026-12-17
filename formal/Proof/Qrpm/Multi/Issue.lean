module

public import Proof.Qrpm.Multi.Finish
public import Proof.Qrpm.Multi.ClearCase
public import Proof.Qrpm.Multi.Recording
public import Proof.Qrpm.Multi.GuardUnion
public import Proof.Qrpm.Multi.MemoIssue
public import Proof.Qrpm.Multi.BookPlay
public import Proof.Qrom.Multi.Valuation

@[expose] public section

/-!
# The signing request rule of the joint book

The tagged signer of the joint machine answers a request `(u, m)` with user `u`'s scalar signer
lifted along its lane, memoized by key: on a memo miss it samples a fresh word `z` and projects on
the clear set `clearOffₙ` of the global trial registry, on a hit it reruns the signer at the
memoized word (`issₙ`). Every request, fresh, repeated or failed, consumes one attempt and one unit
of the residual.

* `tiny_le_bookₙ`: a projection keeping at most `2^-512` of the weight is paid by the fixed
  amplitude `2^-42` of the book.
* `fresh_wordₙ`: one word of a memo miss. After the clear alternative (`clear_alternativeJ`) the
  request factors exactly (`request_eqₙ`) into the record port (`Recording`), the joint stopped scan
  of `u`'s window (`scan_bookₙ`: crossings, guards, forecast head, fee `fSign p`) and the lifted
  rest of the signer on each reachable page (`finish_boundₙ`).
* `memo_wordₙ`: a memo hit reruns the saved page (`repeat_scan_bookₙ`, `finish_repeatₙ`); the
  residual is consumed, nothing is disclosed, no fee is paid.
* `request_ruleₙ`: **the signing law `BookRequest` of the joint book** for every forecast with a
  residual map stepping on signing requests; `request_ruleₙ_pool`, `request_ruleₙ_sep` for the
  pooled and separate forecasts.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security Keyed Shared GraphRuntime.Staged DeployTrial Pages _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Sponge.Short _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  StaticWave.Cut
open leanSphincs.QuantumGame.Parallel.Qrpm (increment)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (P : ℕ) (A : Fin n → Word) (w : @World p.params n) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : Fin n → M)

local notation "T" => (@table p.params n w)
local notation "Y" => (@ys p.params n w)
local notation "K" => (@fs p.params n w)
local notation "Reg" => (@gReg p.params n (mats p A T) Y π t)
local notation "I₀" => ((∅ : Finset (@Coord p.params n)), m₀)
local notation "Fz" => (@startHwJ p.params n (mats p A T) Y π K t)

/-- **The issue map of the joint signer**: user `u`'s lifted signer, memoized by key, projected
on the clear set of the global trial registry at a fresh word. -/
noncomputable abbrev issₙ : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n) :=
  letI := p.params
  Shared.keyedIss (oracleₙ p m₀) w (issueAt π p A w us) (clearOffₙ π p A w Reg)

variable {Q : Type} (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)

local notation "Bk" => (bookₙ (M := M) π p A T Y K Fz t Reg P Tp res)

/-- **A projection keeping at most `2^-512` of the weight is paid by the fixed amplitude.** -/
theorem tiny_le_bookₙ (c : ℝ≥0∞) (j : Fin n → @Journal p.params) (h r : ℕ) (cap : Q → ℕ)
    {D : QReg} {ρ : SubState (D × QReg.of (StoreJ p n M))} {v x : ℝ≥0∞} (hv : v ≤ x)
    (hx : x ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ * wt ρ) : v ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j h r cap ρ := by
  rw [bookₙ_bound]
  refine le_trans ?_ le_add_self
  calc v ^ (2⁻¹ : ℝ) ≤ (((2 : ℝ≥0∞) ^ 512)⁻¹ * wt ρ) ^ (2⁻¹ : ℝ) :=
        Compare.root_mono (hv.trans hx)
    _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ * wt ρ ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Curves.root_inv_pow' 256 512 rfl]
    _ ≤ (((2 : ℝ≥0∞) ^ 42)⁻¹ + r * fSign p) * wt ρ ^ (2⁻¹ : ℝ) := by
        refine mul_le_mul' (le_trans ?_ le_self_add) le_rfl
        exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by norm_num))

/-- The record branches of a state carry at most its bound. -/
theorem record_le_bookₙ (c : ℝ≥0∞) (j : Fin n → @Journal p.params) (h r : ℕ) (cap : Q → ℕ)
    {D : QReg} (C : Finset (@Coord p.params n)) {ρ : SubState (D × QReg.of (StoreJ p n M))}
    {G : (Finset (@Coord p.params n) × (Fin n → M)) → ℝ≥0∞}
    (hG : ∀ a, G a ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j h r cap (Trial.join (Trial.rpost I₀ C ρ a))) :
    (∑' a, G a) ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j h r cap ρ := by
  simp only [bookₙ_bound] at hG ⊢
  refine (reserve_tsum hG).trans (reserve_mono
    (tsum_expect_evₙ_join_rpost Tp (res cap) j _ C ρ) ?_ (tsum_wt_join_rpost C ρ) le_rfl le_rfl)
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_wt_join_rpost C ρ)

/-- Projecting lowers the bound, for every decidability instance of the projection. -/
theorem bound_retainₙ (c : ℝ≥0∞) (j : Fin n → @Journal p.params) (h r : ℕ) (cap : Q → ℕ)
    {D : QReg} (inst : DecidableEq (D × QReg.of (StoreJ p n M)))
    (G : Set (D × QReg.of (StoreJ p n M))) (ρ : SubState (D × QReg.of (StoreJ p n M))) :
    (Bk).bound c j h r cap (@Cut.retain _ _ inst G ρ) ≤ (Bk).bound c j h r cap ρ := by
  simp only [bookₙ_bound]
  have hw : wt (@Cut.retain _ _ inst G ρ) ≤ wt ρ := @Cut.retain_le _ _ inst G ρ
  refine reserve_mono (Tapes.expect_mono fun d ↦ ?_) (mul_le_mul' le_rfl hw) hw le_rfl le_rfl
  rw [evₙ_eq, evₙ_eq, Cut.mass_diag, Cut.mass_diag, @Trial.diag_retain _ _ inst _ G ρ]
  exact diagMass_mono Set.inter_subset_left _

variable (cost : Q → TaggedPort n (Fin P → Bool) → ℕ)

/-- **One word of a memo miss**: the projected request of a fresh key is within the bound of the
valid book before it. -/
theorem fresh_wordₙ (hu : UsableAll π p A T Y K t) (hA : Function.Injective A) (hn : n ≤ 2 ^ 40)
    {D E : QReg} (u : Fin n) (m : Req) (e : D ≃ U × E) (j : Fin n → @Journal p.params)
    (cl : CtxJ n) (h r : ℕ) (cap : Q → ℕ) {ρ : SubState (D × QReg.of (StoreJ p n M))}
    (hr : Tp.Allows (res cap) u)
    (hres : res (ReserveBook.after cost cap (.sign u m)) = Tp.step (res cap) u)
    (hv : (Bk).valid j cl h (r + 1) cap ρ) (hm : cl.2 (u, m) = none)
    {f : CtxJ n → Resp → SubState (QReg.of (U × E) × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    (hf : ∀ c' r', Payoff (f c' r'))
    (hk : ∀ c' r' g' τ, (Bk).valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
      f c' r' τ ^ (2⁻¹ : ℝ) ≤
        (Bk).bound (increment P) g' h r (ReserveBook.after cost cap (.sign u m)) τ)
    (z : Word) {inst : DecidableEq (D × QReg.of (StoreJ p n M))} :
    (∑' a, f (cl.1 ++ [(u, m, a)], Function.update cl.2 (u, m) (some z)) a
      ((Keyed.request (oracleₙ p m₀) w (issueAt π p A w us) u m E e z).post
        (@Cut.retain _ _ inst (clearOffₙ π p A w Reg D (u, m) z) ρ) a)) ^ (2⁻¹ : ℝ) ≤
      (Bk).bound (increment P) j h (r + 1) cap ρ := by
  let _ := p.params
  obtain ⟨hfit, L, hsav, ⟨hpages, g, hspace, hg⟩, hst⟩ := hv
  have hF : ∀ a, Payoff (f (cl.1 ++ [(u, m, a)], Function.update cl.2 (u, m) (some z)) a) :=
    fun a ↦ hf _ _
  rcases clear_alternativeJ (inst := inst) hst hg u m z with htiny | ⟨hst', hg', hfr'⟩
  · exact tiny_le_bookₙ π p P A w t Tp res _ j h (r + 1) cap
      ((Payoff.instrument _ _ hF).le _) htiny
  refine le_trans ?_ (bound_retainₙ π p P A w t Tp res (increment P) j h (r + 1) cap inst
    (clearOffₙ π p A w Reg D (u, m) z) ρ)
  refine (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) (request_eqₙ π p A w us m₀ u m z e hF _))).trans ?_
  rw [digestInput_restrict]
  refine record_le_bookₙ π p P A w t m₀ Tp res _ j h (r + 1) cap
    ((schedule p (A u) (table w u)).initial.need.map (lane u).emb) fun a ↦ ?_
  have hfa := freshAll_join_rpost (m₀ := I₀)
    ((schedule p (A u) (table w u)).initial.need.map (lane u).emb) a _ hfr'
  have hsta := hst'.rpost (m₀ := I₀)
    ((schedule p (A u) (table w u)).initial.need.map (lane u).emb) a
  have hga := gradedJ_rpost (m₀ := I₀) hg'
    ((schedule p (A u) (table w u)).initial.need.map (lane u).emb) a
  have hpay : ∀ tr, Payoff fun σ ↦ Trial.vR I₀ (contRₙ π p A w us u m tr)
      (tailFₙ p w m₀ u e fun a' ↦ f (cl.1 ++ [(u, m, a')], Function.update cl.2 (u, m) (some z)) a')
      σ := fun tr ↦ Trial.payoff_vR I₀ _ (payoff_tailFₙ p w m₀ u e hF)
  by_cases hw0 : wt (Trial.join (Trial.rpost I₀
      ((schedule p (A u) (table w u)).initial.need.map (lane u).emb)
      (@Cut.retain _ _ inst (clearOffₙ π p A w Reg D (u, m) z) ρ) a)) = 0
  · refine (Compare.root_mono ((Trial.payoff_scanV I₀ π _ _ _ false _ hpay).le _)).trans ?_
    have h0 : wt (Trial.join (Trial.rpost I₀
        ((schedule p (A u) (table w u)).initial.need.map (lane u).emb)
        (@Cut.retain _ _ inst (clearOffₙ π p A w Reg D (u, m) z) ρ) a)) ^ (2⁻¹ : ℝ) = 0 := by
      rw [hw0, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact (le_of_eq h0).trans zero_le
  have hlim := limit_le p
  exact scan_bookₙ π p A T Y K Fz t Reg P hA (hu.user u).perm (hu.sparseLines u) (hu.user u).thin hn
    (Guards.frozen_grade π p A T Y K t hn) (fun h' x hx ↦ Guards.free_middle hu h' x hx) m₀ us Tp
    res hr hres (increment P) h r m z j L hpay hfa
    (fun b hb ↦ Guards.free_window hu hsta u m _ hfa hw0 b hb) hga (by omega) fun tr σ hr' ↦
      finish_boundₙ (P := P) us m₀ e Tp res hu hf hk hm hfit hsav
        ⟨hpages, g, hspace, hga⟩ hsta hfa hr'

/-- **A memo hit**: the rerun of the saved page is within the bound of the valid book before it. -/
theorem memo_wordₙ (hu : UsableAll π p A T Y K t)
    {D E : QReg} (u : Fin n) (m : Req) (e : D ≃ U × E) (j : Fin n → @Journal p.params)
    (cl : CtxJ n) (h r : ℕ) (cap : Q → ℕ) {ρ : SubState (D × QReg.of (StoreJ p n M))}
    (hr : Tp.Allows (res cap) u)
    (hres : res (ReserveBook.after cost cap (.sign u m)) = Tp.step (res cap) u)
    (hv : (Bk).valid j cl h (r + 1) cap ρ) {z : Word} (hm : cl.2 (u, m) = some z)
    {f : CtxJ n → Resp → SubState (QReg.of (U × E) × QReg.of (StoreJ p n M)) → ℝ≥0∞}
    (hf : ∀ c' r', Payoff (f c' r'))
    (hk : ∀ c' r' g' τ, (Bk).valid g' c' h r (ReserveBook.after cost cap (.sign u m)) τ →
      f c' r' τ ^ (2⁻¹ : ℝ) ≤
        (Bk).bound (increment P) g' h r (ReserveBook.after cost cap (.sign u m)) τ) :
    (∑' a, f (cl.1 ++ [(u, m, a)], cl.2) a
      ((Keyed.request (oracleₙ p m₀) w (issueAt π p A w us) u m E e z).post ρ a)) ^ (2⁻¹ : ℝ) ≤
      (Bk).bound (increment P) j h (r + 1) cap ρ := by
  let _ := p.params
  obtain ⟨hfit, L, hsav, ⟨hpages, g, hspace, hg⟩, hst⟩ := hv
  obtain ⟨pg, hpg, hmsg, hword⟩ := Pages.repeat_page hfit hm
  have hF : ∀ a, Payoff (f (cl.1 ++ [(u, m, a)], cl.2) a) := fun a ↦ hf _ _
  refine (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ)) (request_eqₙ π p A w us m₀ u m z e hF _))).trans ?_
  rw [digestInput_restrict]
  refine le_trans ?_ ((Bk).bound_mono (increment P) j le_rfl (Nat.le_succ r) cap ρ)
  have key : ∀ a, (Trial.scanV I₀ π (Trial.dinp p (A u) (table w u) (ys w u) (fs w) m)
      (liftMark u (us m)) digestLands false (window id (base z) (limit p))
      (fun tr σ ↦ Trial.vR I₀ (contRₙ π p A w us u m tr)
        (tailFₙ p w m₀ u e fun a' ↦ f (cl.1 ++ [(u, m, a')], cl.2) a') σ)
      (Trial.join (Trial.rpost I₀ ((schedule p (A u) (table w u)).initial.need.map (lane u).emb)
        ρ a))) ^ (2⁻¹ : ℝ) ≤ (Bk).bound (increment P) j h r cap
          (Trial.join (Trial.rpost I₀ ((schedule p (A u) (table w u)).initial.need.map
            (lane u).emb) ρ a)) := by
    intro a
    subst hmsg hword
    rw [bookₙ_bound]
    exact repeat_scan_bookₙ π p A T Y K Fz t Reg P m₀ us Tp res hr hres (increment P) h r pg.msg
      hpg (fun tr ↦ Trial.payoff_vR I₀ _ (payoff_tailFₙ p w m₀ u e hF)) (hst.rpost _ a) hsav
      (gradedJ_rpost hg _ a) fun σ hσ hgσ ↦
        finish_repeatₙ (P := P) us m₀ e Tp res hu hf hk hfit hsav hspace hpages hpg rfl hσ hgσ
  exact record_le_bookₙ π p P A w t m₀ Tp res _ j h r cap _ key

/-- **The signing law of the joint book** for every forecast whose residual map steps on signing
requests: fresh keys through the clear projection and the stopped scan, repeated keys through the
saved page, every request consuming one attempt. -/
theorem request_ruleₙ (hu : UsableAll π p A T Y K t) (hA : Function.Injective A) (hn : n ≤ 2 ^ 40)
    (step : ∀ cap u m, res (ReserveBook.after cost cap (.sign u m)) = Tp.step (res cap) u) :
    BookRequest (P := P) (issₙ π p A w t us m₀) (Bk) (increment P) cost
      (fun cap ↦ Tp.Allows (res cap)) := by
  intro D u m E e j cl h r cap ρ allowed hv f hf hk
  let _ := p.params
  change (keyedIssue (Keyed.request (oracleₙ p m₀) w (issueAt π p A w us) u m E e)
    (clearOffₙ π p A w Reg D (u, m)) (u, m) cl.2 ρ
      fun t' a τ ↦ f (cl.1 ++ [(u, m, a)], t') a τ) ^ (2⁻¹ : ℝ) ≤ _
  rcases hz : cl.2 (u, m) with _ | z
  · simp only [keyedIssue, hz]
    refine Curves.root_le_of_le_sq (avg_le fun z ↦ Curves.le_sq_of_root_le ?_)
    exact fresh_wordₙ π p P A w t us m₀ Tp res cost hu hA hn u m e j cl h r cap allowed
      (step cap u m) hv hz hf hk z
  · simp only [keyedIssue, hz]
    exact memo_wordₙ π p P A w t us m₀ Tp res cost hu u m e j cl h r cap allowed
      (step cap u m) hv hz hf hk

/-- **The signing law of the pooled joint book.** -/
theorem request_ruleₙ_pool (hu : UsableAll π p A T Y K t) (hA : Function.Injective A)
    (hn : n ≤ 2 ^ 40) :
    BookRequest (P := P) (issₙ π p A w t us m₀)
      (poolBookₙ (M := M) π p A T Y K Fz t Reg P) (increment P) pooledCost (fun cap _ ↦ 0 < cap ()) :=
  request_ruleₙ π p P A w t us m₀ _ _ _ hu hA hn pooledRes_after

/-- **The signing law of the separate joint book.** -/
theorem request_ruleₙ_sep (hu : UsableAll π p A T Y K t) (hA : Function.Injective A)
    (hn : n ≤ 2 ^ 40) :
    BookRequest (P := P) (issₙ π p A w t us m₀)
      (sepBookₙ (M := M) π p A T Y K Fz t Reg P) (increment P) separateCost (fun _ _ ↦ True) :=
  request_ruleₙ π p P A w t us m₀ _ _ _ hu hA hn separateRes_after

end leanSphincs.QuantumGame.Multi.Qrpm
