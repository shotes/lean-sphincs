module

public import Proof.Qrpm.Parallel.Sector

@[expose] public section

/-!
# The static split with sparse lines, and the pruned estimate

`flag ¬(Usable ∧ SparseLines) ≤ flag ¬Prepared + flag ¬ApartBoundary +
flag (PermGood π 18 ∧ ¬SparseLines)`; the last summand is averaged in the original uniform
permutation world, without conditioning. A bad world pays its full mass; a ready world pays the
sector, its exceptional mass and the clean contact residual, compared against the uncut residual
with the cut estimate `S`. Averaging gives `pruned ≤ (C + S)^2 + (G + 2^-61 + e)`, where `C`
bounds the root of the uncut contact.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (Pw : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : QuantumGame.Adversary Ports)

/-- **The pointwise split** of the exceptional projections. -/
theorem flag_not_splitUsable_le (t : SpongeKeys X Z) :
    flag (¬SplitUsable π p Pw T y f t) ≤ flag (¬Prepared π p Pw T y f t) +
      flag (¬ApartBoundary p Pw T y) + flag (PermGood π 18 ∧ ¬Short.SparseLines π) := by
  refine (flag_mono fun hn ↦ ?_).trans
    ((flag_or_le _ _).trans (add_le_add (flag_or_le _ _) le_rfl))
  by_cases hp : Prepared π p Pw T y f t
  · by_cases ha : ApartBoundary p Pw T y
    · exact Or.inr ⟨hp.perm, fun hs ↦ hn ⟨⟨hp, ha⟩, hs⟩⟩
    · exact Or.inl (Or.inr ha)
  · exact Or.inl (Or.inl hp)

/-- **The exceptional average**: `2^-62` unprepared, `2^-140` surrogate hits and `2^55 L u`
are at most `2^-61`; the dense permutations add `e`. -/
theorem avg_splitExceptional {e : ℝ≥0∞}
    (hs : avg (fun π : Equiv.Perm (X × Z) ↦ flag (PermGood π 18 ∧ ¬Short.SparseLines π)) ≤ e) :
    (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦
      splitExceptional π p w.1 w.2 y f) ≤ ((2 : ℝ≥0∞)^61)⁻¹ + e := by
  simp only [splitExceptional, avg_add, avg_const]
  refine (add_le_add ?_ le_rfl).trans (b :=
    ((2 : ℝ≥0∞)^62)⁻¹ + (2^140)⁻¹ + e + 2^55 * (limit p * (2^160 : ℝ≥0∞)⁻¹)) ?_
  · let _ := p.params
    refine (avg_mono fun (w : Word × Table) ↦ avg_mono fun (π : Equiv.Perm (X × Z)) ↦
      avg_mono fun (y : Round → X) ↦ avg_mono fun (f : JointKey) ↦ avg_mono fun (k : X → Z) ↦
      avg_mono fun (k' : X → Z) ↦ avg_mono fun (h : Z → X) ↦
        flag_not_splitUsable_le π p w.1 w.2 y f (h,k,k')).trans ?_
    simp only [avg_add, avg_const]
    exact add_le_add (add_le_add (prepared_bad p) (avg_le fun w ↦ apartBoundary_failure p w.1 w.2))
      hs
  have h : (limit p : ℝ≥0∞) ≤ 2^20 := by
    exact_mod_cast (show limit p ≤ 2^20 by cases p <;> simp [limit])
  calc
    _ = (((2 : ℝ≥0∞)^62)⁻¹ + (2^140)⁻¹ + 2^55 * (limit p * (2^160 : ℝ≥0∞)⁻¹)) + e := by ring
    _ ≤ _ := by
      refine add_le_add ((add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' h le_rfl))).trans ?_)
        le_rfl
      ennreal_num

/-- **The uncut contact at scalar work `W`**, without resampling the assignment or the world:
`(6 W + Kp) u` with `Kp = graphReads p`. -/
theorem avg_uncutContact_le_work {W : ℕ} (hb : QuantumGame.Bounded b W p.limit) :
    (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦
      uncutContact π p w.1 w.2 y f us uv m₀ b) ≤
      (6 * W + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  let _ := p.params
  refine le_of_eq_of_le ?_ (Joint.avg_contactWeight_le_all p us uv m₀ b hb)
  rw [avg_prod]
  refine avg_congr fun P ↦ ?_
  rw [avg_comm]
  refine avg_congr fun π ↦ ?_
  rw [avg_comm (f := fun (R : Bases) w ↦ Joint.contactWeight π p P R us uv m₀ b w)]
  exact Joint.avg_world_assign fun w ↦ avg fun R ↦ Joint.contactWeight π p P R us uv m₀ b w

/-- **A single world.** A world that is not ready pays its full mass; a ready one pays the sector
`G`, its exceptional mass and the clean residual, compared with the uncut one at cost `S`. -/
theorem splitAt_le {G S : ℝ≥0∞}
    (hr : Good π p Pw T y f →
      residual π p Pw T y f us uv m₀ b (clear π p Pw y f M) (entry π p Pw T y f m₀) ^ (2⁻¹ : ℝ) ≤
        residual π p Pw T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p Pw T y f m₀) ^
          (2⁻¹ : ℝ) + S)
    (hs : SplitSectors π p Pw T y f us uv m₀ b G) :
    prunedAt π p Pw T y f us uv m₀ b ≤
      (uncutContact π p Pw T y f us uv m₀ b ^ (2⁻¹ : ℝ) + S)^2 +
        (G + splitExceptional π p Pw T y f) := by
  by_cases h : Ready π p Pw T y f
  · have hr := hr h.load
    rw [residual_univ_entry] at hr
    rw [add_comm]
    exact (split_paid π p Pw T y f us uv m₀ b hs).trans
      (add_le_add le_rfl (Curves.le_sq_of_root_le hr))
  · rw [prunedAt_eq]
    refine (prunedWith_le_wt π p Pw T y f us uv m₀ b _ _).trans ((wt_le_one _).trans
      (le_add_left (le_add_left (le_add_right ?_))))
    exact one_le_avg_of_bad _ fun k ↦ one_le_avg_of_bad _ fun k' ↦ one_le_avg_of_bad _ fun a ↦
      (flag_true (fun hp : SplitUsable π p Pw T y f (a,k,k') ↦ h hp.1.1.toReady)).symm.le

/-- **The pruned estimate before rounding**:
`pruned ≤ (C + S)^2 + (G + (2^-61 + e))`, for the cut estimate `S` on ready worlds, the sector
price `G`, the contact root `C` and the dense-permutation mass `e`. -/
theorem splitWin_le {G S C e : ℝ≥0∞}
    (hr : ∀ π Pw T y f, Good π p Pw T y f →
      residual π p Pw T y f us uv m₀ b (clear π p Pw y f M) (entry π p Pw T y f m₀) ^ (2⁻¹ : ℝ) ≤
        residual π p Pw T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p Pw T y f m₀) ^
          (2⁻¹ : ℝ) + S)
    (hs : ∀ π Pw T y f, SplitSectors π p Pw T y f us uv m₀ b G)
    (hc : (avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦
      uncutContact π p w.1 w.2 y f us uv m₀ b) ^ (2⁻¹ : ℝ) ≤ C)
    (he : avg (fun π : Equiv.Perm (X × Z) ↦ flag (PermGood π 18 ∧ ¬Short.SparseLines π)) ≤ e) :
    prunedWin p us uv m₀ b ≤ (C + S)^2 + (G + (((2 : ℝ≥0∞)^61)⁻¹ + e)) := by
  let W (w : Word × Table) π y f := uncutContact π p w.1 w.2 y f us uv m₀ b
  let E (w : Word × Table) π y f := G + splitExceptional π p w.1 w.2 y f
  have hE : (avg fun w ↦ avg fun π ↦ avg fun y ↦ avg (E w π y)) ≤ G + ((2^61)⁻¹ + e) := by
    simp only [E, avg_add, avg_const]
    exact add_le_add le_rfl (avg_splitExceptional p he)
  refine le_trans ?_ (add_le_add (pow_le_pow_left' (add_le_add hc (le_refl S)) 2) hE)
  refine Pruning.combine _ _ _ _ fun w ↦ ?_
  refine Pruning.combine _ _ _ _ fun π ↦ ?_
  refine Pruning.combine _ _ _ _ fun y ↦ ?_
  exact Pruning.combine _ (W w π y) (E w π y) S fun f ↦
    splitAt_le π p w.1 w.2 y f us uv m₀ b (hr _ _ _ _ _) (hs _ _ _ _ _)

end leanSphincs.QuantumGame.Parallel.Qrpm
