module

public import Proof.Quantum.StaticWave.StoppedPay
public import Proof.Qrom.Assembly.TrialRequest
public import Proof.Qrom.Assembly.Predicted

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open IPFunctor Private Stopped StaticWave GraphSigner Staged QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable (p : Profile) (P : Word) (w : @Staged.World p.params) (m : Req) (u : Word) {A : QReg}

noncomputable def prob (tr : List (Base × HashOutput)) :=
  letI := p.params
  Cut.trajectory digestLands (window id (base u) (limit p)) tr

def readyScan (ρ : SubState (A × (@Rt p.params).D)) :=
  letI := p.params
  ∀ b ∈ window id (base u) (limit p),
    Fresh (cell (par p P (Coordinates.tab w)) (data p P w) (decMessage m) b) ρ.matrix

variable (ρ : SubState (A × (@Rt p.params).D)) (h : readyScan p P w m u ρ)
  (tr : List (Base × HashOutput))

include h in
theorem scan_weight :
    Cut.wt (scanned p P w m u ρ tr) = prob p u tr * Cut.wt ρ := by
  let _ := p.params
  rw [wt_scanned p P w m u ρ h tr, mul_comm (prob p u tr)]
  rfl

include h in
theorem ready_restrict (G : Set (A × (@Rt p.params).D)) :
    readyScan p P w m u (Cut.retain G ρ) := by
  let _ := p.params
  intro b hb
  have hh := h b hb
  unfold Fresh at hh
  exact Cut.retain_supp G hh

theorem scan_payoff {g : SubState (A × (@Rt p.params).D) → ℝ≥0∞} (hg : Cut.Weight _ g) :
    Cut.Weight _ (fun σ ↦ g (scanned p P w m u σ tr)) :=
  (hg.branch (requestScan p P w m u) tr).branch (requestFetch p P w) ()

include h in
/-- A projection is allowed to depend on the entire stopped trajectory.
The probability factor also multiplies its pre-existing event mass. -/
theorem scan_bad (B : Set (@Store p.params))
    {g : SubState (A × (@Rt p.params).D) → ℝ≥0∞} (hg : Cut.Payoff g)
    (ho : g (scanned p P w m u (Cut.retain {a | a.2 ∈ B}ᶜ ρ) tr) = 0) :
    g (scanned p P w m u ρ tr) ≤ prob p u tr * Cut.mass B ρ := by
  rw [Cut.mass_diag (A := A) (S := @Coordinates.Coord p.params) (M := @Selector.Memory p.params) B ρ]
  refine (scan_payoff p P w m u tr hg.weight).from_bad _ ρ ho ?_
  exact (hg.le _).trans_eq (scan_weight _ _ _ _ _ _ (ready_restrict p P w m u ρ h _) _)

theorem indicator_payoff (B : Set (@Store p.params)) :
    Cut.Payoff (fun σ : SubState (A × (@Rt p.params).D) ↦ Cut.mass B σ) := by
  have h₁ : Cut.Payoff (fun σ : SubState (A × (@Rt p.params).D) ↦ Cut.wt σ) :=
    ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩
  have he : (fun σ : SubState (A × (@Rt p.params).D) ↦ Cut.mass B σ) =
      (fun σ ↦ Cut.wt (Cut.retain {a | a.2 ∈ B} σ)) := by
    funext σ
    exact (Cut.mass_diag (A := A) (S := @Coordinates.Coord p.params)
      (M := @Selector.Memory p.params) B σ).trans (Cut.wt_retain _ σ).symm
  rw [he]
  exact h₁.restrict _

include h in
theorem scan_bank (B B' : Multiset (@ForsPrice.View p.params) → Set (@Store p.params))
    (d : Multiset (@ForsPrice.View p.params)) (n : ℕ)
    (ho : ∀ v, Cut.mass (B' v) (scanned p P w m u (Cut.retain {a | a.2 ∈ B v}ᶜ ρ) tr) = 0) :
    Cut.predicted B' d n (scanned p P w m u ρ tr) ≤ prob p u tr * Cut.predicted B d n ρ := by
  unfold Cut.predicted Cut.forecast
  rw [← avg_mul]
  exact avg_mono fun _ ↦ scan_bad p P w m u ρ h tr _ (indicator_payoff p _) (ho _)

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
