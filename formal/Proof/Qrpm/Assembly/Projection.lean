module

public import Proof.Qrpm.Assembly.SingleBound
public import Proof.Quantum.StaticWave.VerifiedBudget

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Compare Pruning
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (us : Req → Mark M)
  (uv : F → GraphKey.Mark M) (m : M) {b : Adversary Ports} {q : ℕ}

private theorem forget (A B : Prop) (t : ℝ≥0∞) : flag A * (flag B * t) ≤ t := by
  by_cases h : A <;> by_cases k : B <;> simp [h, k]

theorem monitored_le_compressed (hb : Bounded b q p.limit) :
    monitored p us uv m b ≤
      (compressedWin p us uv m b ^ (2⁻¹ : ℝ) + Joint.hiddenAmp p q)^2 + ((2 : ℝ≥0∞)^68)⁻¹ := by
  let _ := p.params
  let err (P : Word) π := avg fun w : Joint.World ↦ flag (¬ Joint.enabled π p P w)
  have eq : compressedWin p us uv m b = avg fun P ↦ avg fun π ↦ avg fun R ↦
      avg (Joint.bare π p P R us uv m b) := by
    unfold compressedWin
    rw [avg_prod]
    refine avg_congr fun P ↦ ?_
    rw [avg_comm]
    refine avg_congr fun π ↦ ?_
    refine (Joint.avg_world_assign (fun w ↦ avg fun R ↦ Joint.bare π p P R us uv m b w)).trans ?_
    exact avg_comm (fun w R ↦ Joint.bare π p P R us uv m b w)
  rw [eq, Joint.monitored_eq_world]
  refine le_trans ?_ (add_le_add le_rfl (avg_le (f := fun P ↦ avg (err P)) (Joint.disabled_le p)))
  refine combine _ _ (fun P ↦ avg (err P)) _ fun P ↦ ?_
  refine combine _ _ (err P) _ fun π ↦ ?_
  refine (avg_mono fun w ↦ forget _ _ _).trans ?_
  rw [avg_comm]
  refine le_trans (combine _ _ (fun _ ↦ err P π) _ ?_) (add_le_add le_rfl (avg_const _).le)
  intro R
  exact (avg_mono (Joint.lift_restricted π p P R us uv m b)).trans
    ((avg_add _ _).trans_le (add_le_add (Joint.hybrid π p P R us uv m b hb) le_rfl))

noncomputable def afterCut (q : ℕ) (b : Adversary Ports) : ℝ≥0∞ :=
  (prunedWin p us uv m b ^ (2⁻¹ : ℝ) + scanAmp p q + (2^46)⁻¹ + Joint.hiddenAmp p q)^2 +
    (2^68)⁻¹ + publicLoss p

theorem frozen_le_afterCut (hb : Bounded b q p.limit) :
    avg (frozenWin p b) ≤ afterCut p us uv m q b := by
  have hc := (root_mono (compressed_bound p us uv m hb)).trans (Curves.root_sq_add_le _ _)
  rw [Curves.root_inv_pow' 46 92 rfl] at hc
  exact (frozen_le_monitored p us uv m b).trans (add_le_add
    ((monitored_le_compressed p us uv m hb).trans (add_le_add
      (pow_le_pow_left' (add_le_add hc le_rfl) 2) le_rfl)) le_rfl)

private theorem transfer_cut (hb : Bounded b q p.limit) :
    rpmReduction p q (avg (frozenWin p b)) ≤ rpmReduction p q (afterCut p us uv m q b) := by
  have h := frozen_le_afterCut p us uv m hb
  unfold rpmReduction
  gcongr

theorem rpmWin_to_pruned {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b q p.limit ∧
      rpmWin p a ≤ rpmReduction p q (afterCut p us uv m q b) := by
  obtain ⟨b,hb,h⟩ := rpmWin_to_frozenWin p ha
  exact ⟨b,hb,h.trans (transfer_cut p us uv m hb)⟩

theorem rpmChoiceWin_to_pruned {a : Adversary (fun _ : Unit ↦ Choice.rpmChoiceReg (X × Z))}
    (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b (2*q) p.limit ∧
      Choice.rpmChoiceWin p a ≤ rpmReduction p (2*q) (afterCut p us uv m (2*q) b) := by
  obtain ⟨b,hb,h⟩ := rpmChoiceWin_to_frozenWin p ha
  exact ⟨b,hb,h.trans (transfer_cut p us uv m hb)⟩

/-- The remainder of the event argument may spend a further `24 q / 2^80`
in amplitude, besides the event weight. This does not spend the capacity
load as a factor outside the square root. -/
theorem frozen_of_pruned (h : ∀ q ≤ 2^65, ∀ b : Adversary Ports, Bounded b q p.limit →
    prunedWin p us uv m b ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80) : FrozenEstimate p := by
  intro q hq b hb
  let l := Curves.Qrpm.budget p q
  have hh : 24 * (q : ℝ≥0∞) / 2^80 + 12 * q / 2^80 ≤ l.hidden := by
    change _ ≤ 53 * (q : ℝ≥0∞) / 2^80
    rw [← ENNReal.add_div, ← add_mul]
    gcongr
    norm_num
  have hr : ((2 : ℝ≥0∞)^46)⁻¹ + (2^42)⁻¹ ≤ l.reads := by
    change _ ≤ ((2 : ℝ≥0∞)^40)⁻¹
    ennreal_num
  have he : ((2 : ℝ≥0∞)^68)⁻¹ + publicLoss p ≤ (2^50)⁻¹ := by
    cases p <;> simp only [publicLoss] <;> ennreal_num
  refine (frozen_le_afterCut p us uv m hb).trans ?_
  rw [afterCut, add_assoc, Curves.beforeStatic]
  refine add_le_add (pow_le_pow_left' ?_ 2) he
  refine (add_le_add (add_le_add (add_le_add (h q hq b hb) (scanAmp_le p q)) le_rfl)
    (Joint.hiding_le p q)).trans ?_
  calc
    _ = l.event ^ (2⁻¹ : ℝ) + (24 * q / 2^80 + 12 * q / 2^80) +
        ((2^46)⁻¹ + (2^42)⁻¹) + l.scan := by
      have reorder (a b c d e f : ℝ≥0∞) :
          a + b + c + d + (e + f) = a + (b + e) + (d + f) + c := by ac_rfl
      exact reorder _ _ _ _ _ _
    _ ≤ l.event ^ (2⁻¹ : ℝ) + l.hidden + l.reads + l.scan :=
      add_le_add (add_le_add (add_le_add le_rfl hh) hr) le_rfl
    _ ≤ _ := le_self_add

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
