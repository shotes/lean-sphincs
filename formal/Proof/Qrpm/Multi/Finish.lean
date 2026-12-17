module

public import Proof.Qrpm.Multi.FinishValid
public import Proof.Qrpm.Multi.TailBank
public import Proof.Qrpm.Multi.TailFrame

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security Keyed Shared GraphRuntime.Staged DeployTrial Pages _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly StaticWave.Cut
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ} {π : Equiv.Perm (X × Z)}
  {p : Profile} {A : Fin n → Word} {w : @World p.params n} {t : SpongeKeys X Z}
  (us : Req → Mark M) (m₀ : Fin n → M) {u : Fin n} {m : Req} {D E : QReg} (e : D ≃ U × E)
  {Q : Type} (Tp : Tapes n (@ForsPrice.View p.params)) (res : (Q → ℕ) → Tp.Res)
  {c : ℝ≥0∞} {r h : ℕ} {cap : Q → ℕ} {j : Fin n → @Journal p.params} {L : List Trial.Call}
  {cl : CtxJ n} {ρ σ : SubState (D × @Storeₙ p.params M n)}
  {F : CtxJ n → Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}

local notation "T" => (@table p.params n w)
local notation "Y" => (@ys p.params n w)
local notation "K" => (@fs p.params n w)
local notation "Reg" => (@gReg p.params n (mats p A T) Y π t)
local notation "I₀" => ((∅ : Finset (@Coord p.params n)), m₀)
local notation "Inp" => Trial.dinp p (A u) (T u) (Y u) K m
local notation "Bk" => (bookₙ (M := M) π p A T Y K (@startHwJ p.params n (mats p A T) Y π K t)
  t Reg P Tp res)

/-- The post-scan signer has a single possible response in a fixed sector. No conditional
normalization of that branch is needed, even at zero weight. -/
theorem finish_eqₙ {G : Resp → SubState (QReg.of (U × E) × @Storeₙ p.params M n) → ℝ≥0∞}
    (hG : ∀ a, Payoff (G a)) (tr : List (Base × HashOutput)) (hf : Inv3 Reg t σ.matrix) :
    letI := p.params
    let o := responseₙ π p A w t u tr
    Trial.vR I₀ (contRₙ π p A w us u m tr) (tailFₙ p w m₀ u e G) σ =
      tailFₙ p w m₀ u e G o (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post σ o) := by
  let _ := p.params
  unfold Trial.vR Trial.val
  apply tsum_eq_single
  intro a ha
  refine le_zero_iff.mp ((payoff_tailFₙ p w m₀ u e hG a).le _ |>.trans ?_)
  have hz : (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post σ a).matrix = 0 :=
    tail_branch_eq_zero (m₀ := m₀) (us := us) (m := m) (selected_sub π p A w u t) tr σ.matrix hf ha
  change wt (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post σ a) ≤ 0
  simp only [wt, hz, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero, le_refl]

private theorem finish_bound_at (hu : UsableAll π p A T Y K t) (hf : ∀ cl' a, Payoff (F cl' a))
    (hcont : ∀ cl' a j' τ, (Bk).valid j' cl' h r cap τ → F cl' a τ ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j' h r cap τ)
    (mo : Memo (Key n)) (tr : List (Base × HashOutput))
    (hfix : Inv3 Reg t σ.matrix)
    (hv : letI := p.params; let o := responseₙ π p A w t u tr
          (Bk).valid j (cl.1 ++ [(u,m,o)],mo) h r cap
            (((oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr)).post σ o)) :
    letI := p.params
    Trial.vR I₀ (contRₙ π p A w us u m tr)
      (tailFₙ p w m₀ u e (fun a ↦ F (cl.1 ++ [(u,m,a)],mo) a)) σ ^ (2⁻¹ : ℝ) ≤
        (Bk).bound c j h r cap σ := by
  let _ := p.params
  let o := responseₙ π p A w t u tr
  let d := (oracleₙ p m₀).run₂ .instruments (contRₙ π p A w us u m tr (B := D))
  have hw : wt (d.post σ o) ≤ wt σ :=
    (le_tsum (fun a ↦ wt (d.post σ a)) o).trans (sumPost d σ)
  have hbank := tail_bank_leₙ (w := w) (P := P) (us := us) (m₀ := m₀) (u := u) (m := m)
    hu Tp res tr σ hfix j cap
  let G := fun a ↦ F (cl.1 ++ [(u,m,a)],mo) a
  have hG : ∀ a, Payoff (G a) := fun a ↦ hf _ _
  rw [finish_eqₙ (w := w) (u := u) (m := m) (π := π) (A := A) (t := t) us m₀ e hG tr hfix]
  have h₁ := tail_frame_leₙ (P := P) (π := π) (A := A) («T» := T) (y := Y) (f := K)
    (t := t) (B := Reg) (F := @startHwJ p.params n (mats p A T) Y π K t)
    p w m₀ u e Tp res hG o c j (cl.1 ++ [(u,m,o)],mo) h r cap (d.post σ o) hv
    (hcont _ o j)
  exact h₁.trans (reserve_mono hbank (mul_le_mul' le_rfl hw) hw le_rfl le_rfl)

/-- A fresh page spends one attempt and may disclose a stopped view, but it pays the
continuation at the new journal before the forecast average is taken. -/
theorem finish_boundₙ (hu : UsableAll π p A T Y K t) (hf : ∀ cl' a, Payoff (F cl' a))
    (hcont : ∀ cl' a j' τ, (Bk).valid j' cl' h r cap τ → F cl' a τ ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j' h r cap τ)
    {z : Word} (hm : cl.2 (u,m) = none)
    (hfit : FitsJ π p A T Y t j cl.1 cl.2) (hsav : SavedJ π p A T Y K j L)
    (hroom : RoomJ π p A T Y K (2^155) (6*P*h) (r+1) L ρ)
    (hst : letI := p.params; StateJ π p A T Y K t Reg (batchesJ j) L ρ)
    (hfresh : letI := p.params; QuerySupportedOn Prod.snd (Trial.FreshAll (Trial.cells Inp
      (window id (base z) (limit p)))) ρ.matrix)
    {tr : List (Base × HashOutput)}
    (hr : letI := p.params; Trial.Reached I₀ π (Guards.first π p A T Y K t)
      (Guards.second π p A T Y K t) (Book.upd π) Inp (liftMark u (us m)) digestLands
      (Book.initialHist π L) (window id (base z) (limit p)) ρ tr σ) :
    letI := p.params
    Trial.vR I₀ (contRₙ π p A w us u m tr)
      (tailFₙ p w m₀ u e (fun a ↦ F (cl.1 ++ [(u,m,a)], Function.update cl.2 (u,m) (some z)) a)) σ
        ^ (2⁻¹ : ℝ) ≤ (Bk).bound c (pushAt j u (page π p (A u) (T u) (Y u) K t m z tr)) h r cap σ := by
  let _ := p.params
  have hv₀ := valid_reached (w := w) (us := us) (m₀ := m₀) (cl := cl) (u := u) (m := m)
    (z := z) (p := p) (A := A) (t := t) (π := π) (j := j) (L := L) (ρ := ρ) (σ := σ)
    (C := 2^155) (c := 6*P*h) (r := r) (tr := tr) hu hm hfit hsav hroom hst hfresh hr
  rcases hv₀ with hz | ⟨hfix,hv⟩
  · let G := fun a ↦ F (cl.1 ++ [(u,m,a)], Function.update cl.2 (u,m) (some z)) a
    have hG : ∀ a, Payoff (G a) := fun a ↦ hf _ _
    refine (Compare.root_mono ((Trial.payoff_vR I₀ (contRₙ π p A w us u m tr)
      (payoff_tailFₙ p w m₀ u e hG)).le σ)).trans ?_
    rw [hz, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact zero_le
  · exact finish_bound_at (cl := cl) (u := u) (m := m) (w := w) us m₀ e Tp res hu hf hcont
      (Function.update cl.2 (u,m) (some z)) tr hfix hv

/-- A replay of a saved page uses its original response, unchanged memo and unchanged
journal. The log still gains one entry, and the remaining attempt budget decreases. -/
theorem finish_repeatₙ (hu : UsableAll π p A T Y K t) (hf : ∀ cl' a, Payoff (F cl' a))
    (hcont : ∀ cl' a j' τ, (Bk).valid j' cl' h r cap τ → F cl' a τ ^ (2⁻¹ : ℝ) ≤ (Bk).bound c j' h r cap τ)
    (hfit : FitsJ π p A T Y t j cl.1 cl.2) (hsav : SavedJ π p A T Y K j L)
    {g : ℕ} (hspace : g + 6*P*h + Book.calls p (r+1) ≤ 2^155)
    (hpages : L.length + (r+1)*limit p ≤ 2^87) {pg : @Page p.params}
    (hpg : letI := p.params; pg ∈ (j u).pages) (hmsg : letI := p.params; pg.msg = m)
    (hσ : letI := p.params; StateJ π p A T Y K t Reg (batchesJ j) L σ)
    (hg : GradedJ π p A T Y K (g + 3*limit p) σ) :
    letI := p.params
    Trial.vR I₀ (contRₙ π p A w us u m pg.scan)
      (tailFₙ p w m₀ u e (fun a ↦ F (cl.1 ++ [(u,m,a)], cl.2) a)) σ ^ (2⁻¹ : ℝ) ≤
        (Bk).bound c j h r cap σ := by
  let _ := p.params
  subst m
  have he := page_eq π p (A u) (T u) (Y u) K t pg (Fitsₙ.pages hfit hpg)
  have hb : pg.batch = issued π p (A u) (T u) (Y u) K t pg.scan :=
    (congrArg Page.batch he).symm
  refine finish_bound_at (cl := cl) (u := u) (w := w) (m := pg.msg) us m₀ e Tp res hu hf hcont
    cl.2 pg.scan hσ.fixed ?_
  refine validJ_tail_to hu.capJ_injective hu.offW_fullJ (selected_sub π p A w u t) pg.scan
    ?_ ?_ hsav ?_ g hspace hσ hg _
  · intro v a
    by_cases hv : v = u
    · subst v
      rw [Function.update_self, ← hb, List.mem_cons]
      exact ⟨Or.inr, fun h ↦ h.elim (fun ha ↦ ha.symm ▸ List.mem_append_left _
        (List.mem_map_of_mem hpg)) id⟩
    · rw [Function.update_of_ne hv]
  · rw [responseₙ_eq, responseR_eq_reply π p (A u) (T u) (Y u) K t pg.msg pg.word, he]
    exact Fitsₙ.reuse hfit hpg
  · rw [Nat.succ_mul] at hpages
    omega

end leanSphincs.QuantumGame.Multi.Qrpm
