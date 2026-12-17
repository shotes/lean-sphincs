module

public import Proof.Quantum.StaticWave.Reduce
public import Proof.Quantum.Budget.Game

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave

open Spec Private Compare QuantumBridge Wots
open scoped ENNReal

variable (p : Profile)

/-- The required internal estimates are on *successful, fresh* outputs only. Each graph
experiment retains both static guards, and is weighted rather than conditioned on them. -/
def RankedEstimate : Prop :=
  ∀ q ≤ 2^65, ∀ b : Adversary Qrom.OnlyH, Bounded b q p.limit →
    Qrom.Graph.rankedWin p b ≤ Curves.beforeStatic (Curves.Qrom.budget p q) ((2^71)⁻¹)

def FrozenEstimate : Prop :=
  ∀ q ≤ 2^65, ∀ b : Adversary Qrpm.Ports, Bounded b q p.limit →
    avg (Qrpm.Load.frozenWin p b) ≤ Curves.beforeStatic (Curves.Qrpm.budget p q) ((2^50)⁻¹)

theorem romReduction_le (h : RankedEstimate p) {q : ℕ} (hq : q ≤ 2^65)
    {b : Adversary Qrom.OnlyH} (hb : Bounded b q p.limit) :
    romReduction p q (Qrom.Graph.rankedWin p b) ≤ Curves.Qrom.curve p q := by
  rw [Curves.Qrom.curve_eq p hq]
  exact pow_le_pow_left' (add_le_add (root_mono
    ((add_le_add (add_le_add (h q hq b hb) le_rfl) le_rfl).trans (Curves.qrom_static p q))) le_rfl) 2

theorem rpmReduction_le (h : FrozenEstimate p) {q : ℕ} (hq : q ≤ 2^65)
    {b : Adversary Qrpm.Ports} (hb : Bounded b q p.limit) :
    rpmReduction p q (avg (Qrpm.Load.frozenWin p b)) ≤ Curves.Qrpm.curve p q := by
  have hv : avg (Qrpm.Load.frozenWin p b) + (2^358)⁻¹ + (2^79)⁻¹ + (2^240)⁻¹ ≤
      Curves.beforeStatic (Curves.Qrpm.budget p q) ((2^48)⁻¹) := by
    refine (add_le_add (add_le_add (add_le_add (h q hq b hb) le_rfl) le_rfl) le_rfl).trans ?_
    unfold Curves.beforeStatic
    simp only [add_assoc]
    have hm : ((2 : ℝ≥0∞)^358)⁻¹ ≤ (2^79)⁻¹ := by gcongr <;> norm_num
    exact add_le_add le_rfl ((add_le_add le_rfl (add_le_add hm le_rfl)).trans (by ennreal_num))
  rw [Curves.Qrpm.curve_eq p hq]
  exact pow_le_pow_left' (add_le_add (root_mono
    ((add_le_add (add_le_add hv le_rfl) le_rfl).trans (Curves.qrpm_static p q))) le_rfl) 2

theorem secure_of_ranked {D : Type} [Fintype D] [DecidableEq D] (enc : Bytes → D)
    (hinj : Set.InjOn enc {m | m.length ≤ 842}) (h : RankedEstimate p) :
    Secure (uniform (HashWorld D)) quantumHashes (hashHonest enc p) p.limit (Curves.Qrom.curve p) := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  rw [sampledWin_qrom]
  by_cases hq : q ≤ 2^65
  · obtain ⟨b, hb, hwin⟩ := romAt_to_rankedWin p enc hinj ha
    exact hwin.trans (romReduction_le p h hq hb)
  · rw [Curves.Qrom.curve, ite_eq_right hq]
    exact avg_le fun _ ↦ avg_le fun _ ↦ avg_le fun _ ↦ win_le_one ..

theorem secure_of_frozen (h : FrozenEstimate p) :
    Secure (uniform PermWorld) quantumPermutation (permHonest p) p.limit (Curves.Qrpm.curve p) := by
  apply QuantumGame.Secure.of_bounded
  intro q a ha
  rw [sampledWin_qrpm, permutationWin_eq]
  by_cases hq : q ≤ 2^65
  · obtain ⟨b, hb, hwin⟩ := rpmWin_to_frozenWin p ha
    exact hwin.trans (rpmReduction_le p h hq hb)
  · rw [Curves.Qrpm.curve, ite_eq_right hq]
    exact avg_le fun _ ↦ avg_le fun _ ↦ win_le_one ..

end leanSphincs.QuantumGame.StaticWave
