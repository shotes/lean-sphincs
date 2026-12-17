module

public import Proof.Qrpm.Assembly.ShadowGentle
public import Proof.Qrpm.Assembly.ShadowResidualPlain
public import Proof.Qrpm.Assembly.FixedSplitBound
public import Proof.Qrpm.Assembly.ShadowWorld
public import Proof.Qrpm.Assembly.ShadowPrice
public import Proof.Qrpm.Assembly.GraphSurrogate

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports) {q : ℕ}

noncomputable def sectorPrice (q : ℕ) := ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹)^2

def ApartBoundary : Prop :=
  letI := p.params
  ¬GraphSurrogate.SurrogateHit (material p P T)
    (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y

def Usable (t : SpongeKeys X Z) : Prop :=
  Prepared π p P T y f t ∧ ApartBoundary p P T y

theorem apartBoundary_failure :
    avg (fun y ↦ flag (¬ApartBoundary p P T y)) ≤ (2^140 : ℝ≥0∞)⁻¹ := by
  simp only [ApartBoundary, not_not]
  cases p with
  | standard =>
    let _ := Profile.standard.params
    exact (GraphSurrogate.avg_surrogateHit_standard P T).trans (by ennreal_num)
  | automated =>
    let _ := Profile.automated.params
    exact (GraphSurrogate.avg_surrogateHit_automated P T).le.trans zero_le

noncomputable def exceptional : ℝ≥0∞ :=
  avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
    flag (¬Usable π p P T y f (h,k,k'))) + 2^55 * (limit p * ((2 : ℝ≥0∞)^160)⁻¹)

/-- The sector objective includes the contact payment, not its square root. -/
def Sectors (q : ℕ) : Prop :=
  SectorBound π p P T y f us uv m₀ b (pubA p P T) (pubD p P T y)
    (fun k k' h ↦ Usable π p P T y f (h,k,k')) (fun _ _ _ ↦ sectorPrice p q)
    (residual π p P T y f us uv m₀ b)

theorem split_paid (h : Sectors π p P T y f us uv m₀ b q) :
    prunedAt π p P T y f us uv m₀ b ≤ sectorPrice p q + exceptional π p P T y f +
      residual π p P T y f us uv m₀ b (clear π p P y f M) (entry π p P T y f m₀) := by
  let _ := p.params
  refine (prunedAt_le_static π p P T y f us uv m₀ b
    (fun k k' h ↦ Usable π p P T y f (h,k,k')) (fun _ _ _ ha ↦ ha.1.ok)
    (fun _ _ _ ↦ sectorPrice p q)
    (residual π p P T y f us uv m₀ b)
    (fun B G hp hg ρ hρ ↦ (residual_split_reg π p P T y f us uv m₀ b B hp G hg ρ hρ).symm.le)
    (fun B ↦ residual_thin π p P T y f us uv m₀ b (Clean π p P y f B) _)
    h).trans_eq ?_
  simp only [avg_add, avg_const, exceptional]
  rw [add_comm _ (sectorPrice p q), add_assoc (sectorPrice p q)]

theorem avg_exceptional :
    (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦ exceptional π p w.1 w.2 y f) ≤
      ((2 : ℝ≥0∞)^61)⁻¹ := by
  simp only [exceptional, avg_add, avg_const]
  refine (add_le_add ?_ le_rfl).trans (b :=
    ((2 : ℝ≥0∞)^62)⁻¹ + (2^140)⁻¹ + 2^55 * (limit p * (2^160 : ℝ≥0∞)⁻¹)) ?_
  · have he (π : Equiv.Perm (X × Z)) (P : Word) (T : Table) (y : @Round p.params → X)
        (f : JointKey) (k k' : X → Z) (h : Z → X) :
        flag (¬Usable π p P T y f (h,k,k')) ≤
        flag (¬Prepared π p P T y f (h,k,k')) + flag (¬ApartBoundary p P T y) := by
      exact (flag_mono fun hn ↦ not_and_or.mp hn).trans (flag_or_le _ _)
    let _ := p.params
    refine (avg_mono fun (w : Word × Table) ↦ avg_mono fun (π : Equiv.Perm (X × Z)) ↦
      avg_mono fun (y : Round → X) ↦ avg_mono fun (f : JointKey) ↦ avg_mono fun (k : X → Z) ↦
      avg_mono fun (k' : X → Z) ↦ avg_mono fun (h : Z → X) ↦ he π w.1 w.2 y f k k' h).trans ?_
    simp only [avg_add, avg_const]
    exact add_le_add (prepared_bad p) (avg_le fun w ↦ apartBoundary_failure p w.1 w.2)
  have h : (limit p : ℝ≥0∞) ≤ 2^20 := by
    exact_mod_cast (show limit p ≤ 2^20 by cases p <;> simp [limit])
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' h le_rfl))).trans ?_
  ennreal_num

/-- A bad world pays its full mass. A ready world compares contacts against the
unprojected game, so no hypothesis on the adversary's final state is needed. -/
theorem at_le (hb : Bounded b q p.limit) (hs : Sectors π p P T y f us uv m₀ b q) :
    prunedAt π p P T y f us uv m₀ b ≤
      (uncutContact π p P T y f us uv m₀ b ^ (2⁻¹ : ℝ) +
        (p.limit * Grades.priorRate (108*q + 2^53) (limit p)) ^ (2⁻¹ : ℝ))^2 +
      (sectorPrice p q + exceptional π p P T y f) := by
  by_cases h : Ready π p P T y f
  · have hr := residual_gentle π p P T y f us uv m₀ b h.load hb
    rw [residual_univ_entry] at hr
    rw [add_comm]
    exact (split_paid π p P T y f us uv m₀ b hs).trans
      (add_le_add le_rfl (Curves.le_sq_of_root_le hr))
  · rw [prunedAt_eq]
    refine (prunedWith_le_wt π p P T y f us uv m₀ b _ _).trans ((wt_le_one _).trans
      (le_add_left (le_add_left (le_add_right ?_))))
    exact one_le_avg_of_bad _ fun k ↦ one_le_avg_of_bad _ fun k' ↦ one_le_avg_of_bad _ fun a ↦
      (flag_true (fun hp : Usable π p P T y f (a,k,k') ↦ h hp.1.toReady)).symm.le

theorem aggregate (hb : Bounded b q p.limit)
    (hs : ∀ π P T y f, Sectors π p P T y f us uv m₀ b q) :
    prunedWin p us uv m₀ b ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80 := by
  let W (w : Word × Table) π y f := uncutContact π p w.1 w.2 y f us uv m₀ b
  let E (w : Word × Table) π y f := sectorPrice p q + exceptional π p w.1 w.2 y f
  let δ := (p.limit * Grades.priorRate (108*q + 2^53) (limit p)) ^ (2⁻¹ : ℝ)
  apply Room.shadow_event_root_le
  rw [add_comm]
  have hc := avg_uncutContact_le p us uv m₀ b hb
  have he : (avg fun w ↦ avg fun π ↦ avg fun y ↦ avg (E w π y)) ≤ sectorPrice p q + (2^61)⁻¹ := by
    simp only [E, avg_add, avg_const]
    exact add_le_add le_rfl (avg_exceptional p)
  refine le_trans ?_ (add_le_add (pow_le_pow_left' (add_le_add hc (le_refl δ)) 2) he)
  refine combine _ _ _ _ fun w ↦ ?_
  refine combine _ _ _ _ fun π ↦ ?_
  refine combine _ _ _ _ fun y ↦ ?_
  exact combine _ (W w π y) (E w π y) δ fun f ↦
    at_le π p w.1 w.2 y f us uv m₀ b hb (hs _ _ _ _ _)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
