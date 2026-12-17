module

public import Proof.Qrpm.Assembly.TrialPublish

@[expose] public section

/-!
# The fresh scan channel of a first request in `Pruning.prunedAt`

For the actual request `Cut.request (oracle p m₀) (world p T y f) (issue π p P T us) m E e w`
and every payoff continuation `F` of its reply:

* `request_eq`: its value is `scanSum false`: the record port of the public data, the stopped
  scan of the window `window id (base w) (scanCutoff p)` of digest calls, the rest of the signer;
* `request_cut`: on `clear` (the state `prunedAt` projects on before a first request), with
  `Thin π` and grade room `2^72`, the fresh `k'` and `h` projections of all scan calls cost at
  most `limit p (2^-216.5 + 2^-217.5)` in amplitude: `scanSum true` is the projected request;
* `request_law`: the projected request has the ideal stopped scan law: against a continuation of
  the transcript bounded by `g tr` times the weight, it is at most `ideal digestLands … g` times
  the weight, with independent uniform digests, rejections continuing, the first landing
  stopping and exhaustion failing;
* `request_bound`: both together, for the actual request.
-/

namespace leanSphincs.QuantumGame.Qrpm.Trial

open Matrix StaticWave StaticWave.Cut StaticWave.GraphSigner _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Live QuantumBridge Qrpm.Core Stopped Spec Private Paths Load
  GraphLabels GraphRuntime.Staged Completeness
open scoped Kronecker ENNReal ComplexOrder Classical

theorem diag_univ_wt {B : Type} [Fintype B] [DecidableEq B] {D : Type} [Fintype D]
    [DecidableEq D] (σ : SubState (B × D)) :
    diagMass {a | a.2 ∈ (Set.univ : Set D)} σ.matrix = wt σ := by
  unfold diagMass wt
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ, Matrix.trace, Complex.re_sum]
  exact (ENNReal.ofReal_sum_of_nonneg fun a _ ↦
    (Complex.nonneg_iff.1 (σ.posSemidef.diag_nonneg (i := a))).1).symm

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (m₀ : M) {A : QReg} (m : Req) (w : Word) {E : QReg} (e : A ≃ U × E)

local notation "Co" => @Paths.Joint.Coord p.params
local notation "St" => Live.State X Z Co M

/-- The framing of the reply, then the continuation `F`. -/
noncomputable def tailF (F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞) (r : Resp)
    (σ : SubState (A × St)) : ℝ≥0∞ :=
  val (runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀))
    (realizeT (Pruning.world p T y f)
      ((QComp.act (A := A) (B := QReg.of (U × E)) (SubInstrument.relabel e)).bind fun _ ↦
        QuantumComp₂.pure r : QComp (Kit (@Values p.params) M) A (QReg.of (U × E)) Resp))
    F σ

theorem payoff_tailF {F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞} (hF : ∀ r, Payoff (F r))
    (r : Resp) : Payoff (tailF p T y f m₀ e F r) :=
  payoff_val (R := runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)) _ hF

/-- The rest of the signer after the scan. -/
noncomputable def contR (tr : List (Base × HashOutput)) : QComp (Kit (@Values p.params) M) A A Resp :=
  letI := p.params
  pubCont (schedule p P T) (material p P T).P (ask π (us m) A) (Option.map encSignature)
    (fun a g ↦ install π p P T A (some (a, g))) (2^19) tr

/-- **The request, scan by scan**, actual (`pr = false`) or with the fresh projections
(`pr = true`). -/
noncomputable def scanSum (pr : Bool) (F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞)
    (ρ : SubState (A × St)) : ℝ≥0∞ :=
  letI := p.params
  ∑' r, scanV ((∅ : Finset Co), m₀) π (dinp p P T y f m) (us m) digestLands pr
    (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
    (fun tr σ ↦ vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f) (contR π p P T us m tr))
      (tailF p T y f m₀ e F) σ)
    (join (rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need ρ r))

/-- **The value of the actual first request** is its scan decomposition. -/
theorem request_eq {F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞} (hF : ∀ r, Payoff (F r))
    (ρ : SubState (A × St)) :
    ∑' r, F r ((Cut.request (Pruning.oracle p m₀) (Pruning.world p T y f)
      (Pruning.issue π p P T us) m E e w).post ρ r) = scanSum π p P T y f us m₀ m w e false F ρ := by
  let _ := p.params
  have ht := payoff_tailF p T y f m₀ e hF
  change val (runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)) (realizeT (Pruning.world p T y f)
    (framed (Pruning.issue π p P T us w) m E e)) F ρ = _
  unfold framed
  rw [realizeT_bind₂]
  refine (val_bind (R := runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)) _ _ hF _).trans ?_
  change vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f) ((schedule p P T).initial.next fun d ↦
    runStage (ask π (us m) A) (contR π p P T us m)
      (search (material p P T).P d (decMessage m) (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p)))))
    (tailF p T y f m₀ e F) ρ = _
  refine (vR_fetch ((∅ : Finset Co), m₀) (Pruning.world p T y f) _ _ ht ρ).trans ?_
  refine tsum_congr fun r ↦ ?_
  exact vR_search ((∅ : Finset Co), m₀) π (Pruning.world p T y f) _ _ _ (us m) _ _ ht _

theorem length_window (b : Base) (n : ℕ) : (window id b n).length = n := by
  simp [window]

theorem scanCutoff_eq : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by
  cases p <;> rfl

/-- **The fresh `k'` and `h` projections of the first request cost at most
`limit p (2^-216.5 + 2^-217.5)` in amplitude**, on the states `prunedAt` projects on, for every
payoff continuation. -/
theorem request_cut (ht : Thin π) {F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) {ρ : SubState (A × St)}
    (hc : QuerySupportedOn id (Pruning.clear π p P y f M A m w) ρ.matrix) {t : ℕ}
    (hg : letI := p.params; QuerySupportedOn
      (fun a ↦ Pruning.grade π (material p P T) y f a.2) (Set.Iic t) ρ.matrix)
    (hroom : t + 3 * limit p ≤ 2^72) :
    (∑' r, F r ((Cut.request (Pruning.oracle p m₀) (Pruning.world p T y f)
      (Pruning.issue π p P T us) m E e w).post ρ r)) ^ (2⁻¹ : ℝ) ≤
      scanSum π p P T y f us m₀ m w e true F ρ ^ (2⁻¹ : ℝ) +
        limit p * (((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)) *
          wt ρ ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  rw [request_eq π p P T y f us m₀ m w e hF ρ]
  have hfresh := clear_freshAll π p P T y f m w hc
  rw [← scanCutoff_eq p] at hfresh
  refine shift_layer (fun r ↦ join (rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need ρ r))
    ((tsum_le_tsum fun r ↦ (wt_join _).le).trans (tsum_wt_rpost ((∅ : Finset Co), m₀) _ ρ)) _ _ _ fun r ↦ ?_
  have h := scan_cut ((∅ : Finset Co), m₀) π (dinp p P T y f m) (us m) digestLands p (material p P T) y f ht
    (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p))
    (G := fun tr σ ↦ vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f) (contR π p P T us m tr))
      (tailF p T y f m₀ e F) σ)
    (fun tr ↦ payoff_vR ((∅ : Finset Co), m₀) _ (payoff_tailF p T y f m₀ e hF))
    (cells_nodup p P T y f m w (by rw [scanCutoff_eq]; cases p <;> decide))
    (supp_join (freshAll_rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need r _ hfresh))
    (grade_join π p (material p P T) y f (grade_rpost ((∅ : Finset Co), m₀) π p (material p P T) y f
      (schedule p P T).initial.need r hg))
    (by rw [length_window, scanCutoff_eq]; exact hroom)
  rw [length_window, scanCutoff_eq] at h
  exact h

/-- **The projected first request has the ideal stopped scan law.** -/
theorem request_law {F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞}
    {g : List (Base × HashOutput) → ℝ≥0∞}
    (hG : ∀ tr σ, vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f) (contR π p P T us m tr))
      (tailF p T y f m₀ e F) σ ≤ g tr * wt σ) {ρ : SubState (A × St)}
    (hc : QuerySupportedOn id (Pruning.clear π p P y f M A m w) ρ.matrix) :
    scanSum π p P T y f us m₀ m w e true F ρ ≤
      (letI := p.params; ideal digestLands (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p)) g) *
        wt ρ := by
  let _ := p.params
  have hfresh := clear_freshAll π p P T y f m w hc
  rw [← scanCutoff_eq p] at hfresh
  unfold scanSum
  calc _ ≤ ∑' r, ideal digestLands (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p)) g *
        wt (join (rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need ρ r)) := by
        refine tsum_le_tsum fun r ↦ ?_
        rw [← diag_univ_wt]
        exact scan_law ((∅ : Finset Co), m₀) π (dinp p P T y f m) (us m) digestLands readStable_univ _
          (fun tr σ ↦ (hG tr σ).trans_eq (by rw [diag_univ_wt]))
          (cells_nodup p P T y f m w (by rw [scanCutoff_eq]; cases p <;> decide))
          (supp_join (freshAll_rpost ((∅ : Finset Co), m₀) (schedule p P T).initial.need r _ hfresh))
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right ((tsum_le_tsum fun r ↦ (wt_join _).le).trans
          (tsum_wt_rpost ((∅ : Finset Co), m₀) _ ρ)) _

/-- **The fresh stopped scan of the actual first request**: against a continuation of the
transcript bounded by `g tr` times the weight, the actual request is within
`limit p (2^-216.5 + 2^-217.5)` in amplitude of the ideal stopped scan law. -/
theorem request_bound (ht : Thin π) {F : Resp → SubState (QReg.of (U × E) × St) → ℝ≥0∞}
    (hF : ∀ r, Payoff (F r)) {g : List (Base × HashOutput) → ℝ≥0∞}
    (hG : ∀ tr σ, vR ((∅ : Finset Co), m₀) (realizeT (Pruning.world p T y f) (contR π p P T us m tr))
      (tailF p T y f m₀ e F) σ ≤ g tr * wt σ) {ρ : SubState (A × St)}
    (hc : QuerySupportedOn id (Pruning.clear π p P y f M A m w) ρ.matrix) {t : ℕ}
    (hg : letI := p.params; QuerySupportedOn
      (fun a ↦ Pruning.grade π (material p P T) y f a.2) (Set.Iic t) ρ.matrix)
    (hroom : t + 3 * limit p ≤ 2^72) :
    (∑' r, F r ((Cut.request (Pruning.oracle p m₀) (Pruning.world p T y f)
      (Pruning.issue π p P T us) m E e w).post ρ r)) ^ (2⁻¹ : ℝ) ≤
      ((letI := p.params; ideal digestLands (window id (base w) (leanSphincs.Quantum.Truncation.scanCutoff p)) g) *
        wt ρ) ^ (2⁻¹ : ℝ) +
        limit p * (((2 : ℝ≥0∞)^433)⁻¹ ^ (2⁻¹ : ℝ) + ((2 : ℝ≥0∞)^435)⁻¹ ^ (2⁻¹ : ℝ)) *
          wt ρ ^ (2⁻¹ : ℝ) :=
  (request_cut π p P T y f us m₀ m w e ht hF hc hg hroom).trans
    (add_le_add (Compare.root_mono (request_law π p P T y f us m₀ m w e hG hc)) le_rfl)

/-- The projection `prunedAt` makes before a first request supports the state on `clear`. -/
theorem retain_clear (ρ : SubState (A × St)) :
    QuerySupportedOn id (Pruning.clear π p P y f M A m w)
      (retain (Pruning.clear π p P y f M A m w) ρ).matrix :=
  supp_retain_self id _ ρ

end leanSphincs.QuantumGame.Qrpm.Trial
