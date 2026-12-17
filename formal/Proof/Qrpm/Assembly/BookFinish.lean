module

public import Proof.Qrpm.Assembly.BookMove
public import Proof.Qrpm.Assembly.BookFrames
public import Proof.Qrpm.Assembly.BookInstall
public import Proof.Qrpm.Assembly.DeployBook

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly _root_.Quantum.QuantumRuntime StaticWave.Cut
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M) (m : Req) {A E : QReg} (e : A ≃ U × E)
  {F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞}
  (B : @Journal p.params → Multiset (@ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

local notation "I₀" => ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀)
local notation "Ac" => account (M := M) π p P T y f t
local notation "Aw" => accountWith (M := M) π p P T y f t B price v C room

noncomputable def finish (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞)
    (tr : List (Base × HashOutput)) (ρ : SubState (A × Store p M)) : ℝ≥0∞ :=
  Trial.vR I₀ (realizeT (world p T y f) (Trial.contR π p P T us m tr))
    (Trial.tailF p T y f m₀ e F) ρ

theorem payoff_finish (hF : ∀ r, Payoff (F r)) (tr : List (Base × HashOutput)) :
    Payoff (finish π p P T y f us m₀ m e F tr) :=
  Trial.payoff_val (R := oracle p m₀) (realizeT (world p T y f) (Trial.contR π p P T us m tr))
    (Trial.payoff_tailF p T y f m₀ e hF)

/-- A fixed trial table determines the whole response, even if the scan or WOTS search fails. -/
theorem finish_eq (hF : ∀ r, Payoff (F r)) (tr : List (Base × HashOutput))
    (ρ : SubState (A × Store p M)) (hρ : Inv3 (reg π p P T y t) t ρ.matrix) :
    finish π p P T y f us m₀ m e F tr ρ =
      Trial.tailF p T y f m₀ e F (responseR π p P T y f t tr)
        ((afterScan π p P T y f us m₀ m tr A).post ρ (responseR π p P T y f t tr)) := by
  unfold finish Trial.vR Trial.val
  apply tsum_eq_single
  intro r hr
  refine le_zero_iff.mp ((Trial.payoff_tailF p T y f m₀ e hF r).le _ |>.trans ?_)
  have h := contR_branch_eq_zero π p P T y f us m₀ m t tr (A := A) ρ.matrix hρ hr
  have hz : ((afterScan π p P T y f us m₀ m tr A).post ρ r).matrix = 0 := h
  change wt ((afterScan π p P T y f us m₀ m tr A).post ρ r) ≤ 0
  simp [wt, hz]

/-- The remaining unspent grade after a complete search accommodates the WOTS queries, under
every ceiling `C` and physical allowance `c`. -/
theorem space_finishAt (C n c s : ℕ) (hn : n + c + calls p (s+1) ≤ C) :
    letI := p.params
    n + 3 * limit p + 3 * (numLayers * 2^19) + c + calls p s ≤ C := by
  let _ := p.params
  refine le_trans ?_ hn
  unfold calls
  exact le_of_eq (by ring)

/-- The remaining unspent grade after a complete search accommodates the WOTS queries. -/
theorem space_finish (n q s : ℕ) (hn : n + q + calls p (s+1) ≤ 2^72) :
    letI := p.params
    n + 3 * limit p + 3 * (numLayers * 2^19) + q + calls p s ≤ 2^72 :=
  space_finishAt p (2^72) n q s hn

/-- Both fresh and repeated requests end with exactly this deterministic continuation, for
every account `accountWith B price v C room` with `Laws B`. The journal grows only for fresh
requests. -/
theorem finish_boundWith (hB : Laws (M := M) π p P T y t B)
    (hp : Prepared π p P T y f t) (hF : ∀ r, Payoff (F r))
    {l : Log} {mo : Memo} {n q s : ℕ} (hn : n + room q + calls p (s+1) ≤ C)
    (hcont : ∀ r j σ,
      ValidAt π p P T y f t C (room q) j (l ++ [(m,r)]) mo s (A := QReg.of (U × E)) σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (Aw).bound (A := QReg.of (U × E)) j q s σ)
    {j j' : @Journal p.params} {L : List Trial.Call} {tr : List (Base × HashOutput)}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j'
      (l ++ [(m,responseR π p P T y f t tr)]) mo)
    (hb : letI := p.params; ∀ g, g ∈ DeployTrial.push π p P T y f t j.batches tr ↔ g ∈ j'.batches)
    (hsav : Saved π p P T y f j' L) (hl : L.length + s * limit p ≤ 2^37)
    {ρ : SubState (A × Store p M)} (hs : letI := p.params; State π p P T y f t j.batches L ρ)
    (hg : Trial.Graded π p (material p P T) y f (n + 3 * limit p) ρ) :
    finish π p P T y f us m₀ m e F tr ρ ^ (2⁻¹ : ℝ) ≤ (Aw).bound j' q s ρ := by
  let _ := p.params
  let o := responseR π p P T y f t tr
  let σ := (afterScan π p P T y f us m₀ m tr A).post ρ o
  have hw : wt σ ≤ wt ρ :=
    (le_tsum (fun r ↦ wt ((afterScan π p P T y f us m₀ m tr A).post ρ r)) o).trans (sumPost _ ρ)
  have hbank : (Aw).bank j' s σ ≤ (Aw).bank j' s ρ :=
    avg_mono fun _ : Fin s → ForsPrice.View ↦
      cont_massB π p P T y f t us m₀ m tr (hB.blind j' _) hp ρ hs.fixed
  rw [finish_eq π p P T y f t us m₀ m e hF tr ρ hs.fixed]
  refine le_trans (b := (Aw).bound (A := A) j' q s σ) ?_
    (reserve_mono hbank (mul_le_mul' le_rfl hw) hw le_rfl le_rfl)
  have hσ := (hs.install hp hsav.off us m₀ m tr o).batches hb
  have hgrade := cont_grade π p P T y f us m₀ m tr hg o
  refine tail_reserveB (π := π) (P := P) (T := T) (y := y) (f := f) (t := t) (m₀ := m₀)
    e hF o (B j') j'.seen s ((Aw).rate j' s) ((Aw).verify + q) ((Aw).fixed + s * (Aw).step) ?_ hσ
    hgrade
  exact fun τ hτ hgτ ↦
    hcont o j' τ ⟨hfit, L, hsav, ⟨hl, _, space_finishAt p C n (room q) s hn, hgτ⟩, hτ⟩

/-- Both fresh and repeated requests end with exactly this deterministic continuation.
The journal grows only for fresh requests. The physical batch set is compared extensionally. -/
theorem finish_bound (hp : Prepared π p P T y f t) (hF : ∀ r, Payoff (F r))
    {l : Log} {mo : Memo} {n q s : ℕ} (hn : n + q + calls p (s+1) ≤ 2^72)
    (hcont : ∀ r j σ, Valid π p P T y f t j (l ++ [(m,r)]) mo q s (A := QReg.of (U × E)) σ →
      F r σ ^ (2⁻¹ : ℝ) ≤ (Ac).bound (A := QReg.of (U × E)) j q s σ)
    {j j' : @Journal p.params} {L : List Trial.Call} {tr : List (Base × HashOutput)}
    (hfit : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j'
      (l ++ [(m,responseR π p P T y f t tr)]) mo)
    (hb : letI := p.params; ∀ g, g ∈ DeployTrial.push π p P T y f t j.batches tr ↔ g ∈ j'.batches)
    (hsav : Saved π p P T y f j' L) (hl : L.length + s * limit p ≤ 2^37)
    {ρ : SubState (A × Store p M)} (hs : letI := p.params; State π p P T y f t j.batches L ρ)
    (hg : Trial.Graded π p (material p P T) y f (n + 3 * limit p) ρ) :
    finish π p P T y f us m₀ m e F tr ρ ^ (2⁻¹ : ℝ) ≤ (Ac).bound j' q s ρ :=
  finish_boundWith π p P T y f t us m₀ m e (bad π p P T y f t) _ _ _ id
    (laws_bad π p P T y f t) hp hF hn hcont hfit hb hsav hl hs hg

end leanSphincs.QuantumGame.Qrpm.Book
