module

public import Proof.Qrpm.Multi.Instances
public import Proof.Qrom.Multi.Static
public import Proof.Quantum.StaticWave.WotsExposed
public import Proof.Qrpm.Assembly.GraphRuntime

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge Spec Private StaticWave StaticWave.Wots
  QuantumGame.Qrpm Paths Ranked
open scoped ENNReal

variable {n : ℕ} (p : Profile)

/-- Fix only the independent key material. The root used by the signer still depends on σ. -/
theorem window_marginal (a : Word) (t : Table) :
    avg (fun σ : Permutation ↦ flag (¬Good p (publicH σ) a t)) ≤ windowLoss p := by
  cases p
  · let := SampleableType.ofFintype Permutation
    rw [avg_flag_eq]
    have hr := leanSphincs.Quantum.Windows.qrpm_window_cutoff_rootOf (P := a.toList) (by simp [N])
      (fun σ ↦ Stopped.root .standard (publicH σ) a t)
      (fun σ ↦ StaticWave.length_root .standard (publicH_length σ) a t)
    refine le_trans ?_ hr.le
    exact prEvent_mono _ _ _ fun σ hσ hw ↦ hσ ((windowHit_congr fun _ ↦ rfl).mpr hw)
  · simp only [flag_false (not_not.mpr (good_automated _ _ _))]
    rw [avg_const]
    exact zero_le

variable (A : Fin n → Word) (T : Fin n → Table)

/-- All keys share the same permutation. No conditioning on the other keys' good events. -/
theorem exposed_union :
    (avg fun σ : Permutation ↦ ∑ u, failFlag p (publicH σ) (A u) (T u)) ≤
      n * (qrpmWotsLoss p + windowLoss p) := by
  rw [Multi.Qrom.avg_sum_fin]
  calc _ ≤ ∑ _ : Fin n, (qrpmWotsLoss p + windowLoss p) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simp only [failFlag]
          rw [avg_add, add_comm]
          exact add_le_add (qrpm_avg_bad_le_exposed p (A u) (T u)) (window_marginal p (A u) (T u))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {J : Type} {Rg : J → QReg} (O : Permutation → QuantumRuntime (directSpec Rg))
  (b : TaggedAdversary n Rg)

noncomputable def detachedValue (σ : Permutation) : ℝ≥0∞ :=
  avg fun R : Fin n → Bases ↦ winOf (O σ) (detachedₙ p (publicH σ) A T R) b

noncomputable def cappedValue (σ : Permutation) : ℝ≥0∞ :=
  avg fun R : Fin n → Bases ↦ winOf (O σ) (revealₙ p T (cappedₙ p (publicH σ) A T R)) b

theorem cappedValue_le (σ : Permutation) : cappedValue p A T O b σ ≤ 1 :=
  avg_le fun _ ↦ winOf_le_one' _ _ _

theorem detached_le_capped :
    avg (detachedValue p A T O b) ≤ avg (cappedValue p A T O (forgetₙ p b)) +
      n * (qrpmWotsLoss p + windowLoss p) := by
  refine le_trans ?_ (add_le_add le_rfl (exposed_union p A T))
  rw [← avg_add]
  refine avg_mono fun σ ↦ ?_
  by_cases hg : GoodAll p (publicH σ) A T
  · refine le_trans (le_of_eq (avg_congr fun R ↦ ?_)) le_self_add
    rw [winOf_revealₙ, cappedₙ_eq_detachedₙ p (publicH_length σ) hg]
  · exact (avg_le fun _ ↦ winOf_le_one' _ _ _).trans ((one_le_sum_failFlag p hg).trans le_add_self)

/-- Change variables once for the entire game. Keep the field-separation indicator outside. -/
noncomputable def spongeValue : ℝ≥0∞ :=
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
    cappedValue p A T O b (sigmaOf (spongePerm (h,k,k') π))

theorem detached_le_sponge :
    flag (Function.Injective A) * avg (detachedValue p A T O b) ≤
      flag (Function.Injective A) * spongeValue p A T O (forgetₙ p b) +
        n * (qrpmWotsLoss p + windowLoss p) := by
  let _ := p.params
  by_cases hi : Function.Injective A
  · rw [flag_true hi, one_mul, one_mul, spongeValue, ← avg_perm]
    exact detached_le_capped p A T O b
  · rw [flag_false hi, zero_mul]
    exact zero_le

end leanSphincs.QuantumGame.Multi.Qrpm
