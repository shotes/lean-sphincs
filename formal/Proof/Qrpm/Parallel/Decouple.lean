module

public import Proof.Qrpm.Decouple
public import Proof.Qrpm.Parallel.Reprogram
public import Proof.Quantum.Games.Instances

@[expose] public section

/-!
# Both P1 hops against a parallel adversary, at the original permutation

The two hops of the scalar proof (`Qrpm.shake`, `Qrpm.prf`) are repeated with the parallel
coupling `reprogram`: the same SHAKE sources, PRF sources, fits, collision charges, supports and
reference histories, with one bidirectional permutation shared by every lane of every layer. The
SHAKE hop keeps `SK.prf` hidden; only the second hop exposes the PRF heads. Each hop costs
`cost P q s δ + √β`, so the layer term is `2 q √(P δ)`, not `2 P q √δ`.

The game itself is the public parallel game, `sampledWin_eq` writes it as the average over the
original permutation and the seed.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private Compare QuantumBridge QuantumGame.Qrpm
open scoped ENNReal

variable {P : ℕ}

/-- The real game, averaged over the original permutation and then the seed. -/
noncomputable def originalWin (p : Profile) (a : Adversary P Ports) : ℝ≥0∞ :=
  avg fun σ ↦ avg fun s ↦ win (act P (rpmAction σ)) (rpmHonest p s σ) a

/-- After the SHAKE hop: visible rates conditioned on, PRF key still private. -/
noncomputable def middleWin (p : Profile) (a : Adversary P Ports) : ℝ≥0∞ :=
  avg fun w ↦ avg fun T ↦ avg fun k ↦ avg fun π ↦
    win (act P (rpmAction π)) (middle p (publicH π) w k T) a

/-- After the PRF hop: the detached private game, at the same permutation in every lane. -/
noncomputable def privateWin (p : Profile) (a : Adversary P Ports) : ℝ≥0∞ :=
  avg fun w ↦ avg fun T ↦ avg fun R ↦ avg fun π ↦
    win (act P (rpmAction π)) (detached p (publicH π) w T R) a

/-- The P1 loss of both hops. -/
noncomputable def loss (P q s : ℕ) : ℝ≥0∞ :=
  (cost P q s prfHit + prfBad ^ (2⁻¹ : ℝ)) + (cost P q s shakeHit + shakeBad ^ (2⁻¹ : ℝ))

theorem sampledWin_eq (p : Profile) (a : Adversary P Ports) :
    sampledWin (uniform PermWorld) (fun w ↦ oracle P (rpmAction w.1)) (permHonest p) a =
      originalWin p a := by
  rw [sampledWin, sampledWin_uniform, avg_prod]
  simp only [permHonest, schemeAt_eq, originalWin, win, oracle]

theorem middleWin_eq (p : Profile) (a : Adversary P Ports) :
    middleWin p a = avg fun r ↦ avg fun π ↦ win (act P (rpmAction π)) (extracted p r π) a := by
  refine Eq.symm ((avg_material (fun w k T ↦ avg fun π ↦
    win (act P (rpmAction π)) (middle p (publicH π) w k T) a)).trans ?_)
  exact avg_congr fun w ↦ avg_comm _

variable (p : Profile) {q s : ℕ} {a : Adversary P Ports}

/-- The SHAKE hop: all rates are conditioned on, the PRF key stays private. -/
theorem shake (ha : Bounded a q s) :
    originalWin p a ^ (2⁻¹ : ℝ) ≤ middleWin p a ^ (2⁻¹ : ℝ) + cost P q s shakeHit +
      shakeBad ^ (2⁻¹ : ℝ) := by
  rw [originalWin, avg_comm, middleWin_eq]
  exact reprogram rateEquiv (shakeSource p) (rpmHonest p) (extracted p) ha
    (β := shakeBad) (δ := shakeHit) (shake_unique p) (shake_agree p) (shake_collision p)
    (shake_support p) (fun r ↦ histories p (keyP (r none)) (keyK (r none)) (streams r) none)

/-- The PRF hop: only the first 160 bits of each result are exposed, inverse queries must hit an
unexposed 1440-bit tail. -/
theorem prf (ha : Bounded a q s) :
    middleWin p a ^ (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) +
      (cost P q s prfHit + prfBad ^ (2⁻¹ : ℝ)) := by
  refine avg_shift _ _ _ fun w ↦ avg_shift _ _ _ fun T ↦ ?_
  rw [← add_assoc]
  exact reprogram headEquiv (prfSource w) (fun k π ↦ middle p (publicH π) w k T)
    (fun R π ↦ detached p (publicH π) w T R) ha (β := prfBad) (δ := prfHit)
    (prf_unique w) (prf_agree p w T) (prf_collision w) (prf_support w)
    (fun R ↦ histories p w zeros T (some R))

/-- **Both hops.** The public parallel game at the original permutation, against the detached
private game with the same parallel adversary. -/
theorem decouple (ha : Bounded a q s) :
    sampledWin (uniform PermWorld) (fun w ↦ oracle P (rpmAction w.1)) (permHonest p) a ^
        (2⁻¹ : ℝ) ≤ privateWin p a ^ (2⁻¹ : ℝ) + loss P q s := by
  rw [sampledWin_eq, loss, ← add_assoc, ← add_assoc]
  exact (shake p ha).trans (add_le_add (add_le_add (prf p ha) le_rfl) le_rfl)

end leanSphincs.QuantumGame.Parallel.Qrpm
