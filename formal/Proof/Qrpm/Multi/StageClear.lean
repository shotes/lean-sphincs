module

public import Proof.Qrpm.Multi.Stages
public import Proof.Qrpm.Multi.RegFree
public import Proof.Qrpm.Multi.FixedSplit
public import Proof.Qrpm.Multi.Arithmetic

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core Load FixedSplit GraphRuntime.Staged Spec Private StaticWave
  Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
open scoped Classical ENNReal

variable {n P : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word}
  {T : Fin n → Table} {y : Fin n → @Round p.params → X} {f : JointKey}
  {a : ↥(@stageR₁ p.params n (mats p A T) y) → Z}
  {b : ↥(@stageR₂ p.params n (mats p A T) y π a) → Z}

/-- Any usable completion suffices: the middle rates depend only on the first cut. -/
theorem clean_middle (hg : good2 π p A T y f a) (κ : Keyed.Key n) (w : Word) :
    letI := p.params
    CleanK π p A (worldOf p T y f) (stageB2 (mats p A T) y π a) κ w := by
  let _ := p.params
  obtain ⟨k,k',h,hu,ha⟩ := hg
  have he : a = aRes (stageR₁ (mats p A T) y) k := funext fun x ↦ (ha _ x.2).symm
  subst a
  unfold CleanK worldOf
  simp only [ys_assign, fs_assign, stageB2, stageR₂_aRes]
  intro d _
  refine ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun hm ↦ ?_⟩
  obtain ⟨q,hq,hx⟩ := Finset.mem_image.mp hm
  exact hu.digK' ⟨q,hq,(κ.1,d),hx⟩

/-- At a completed sector, excluding just its caps is equivalent to excluding the entire
registry. The first rates are disjoint by their encodings, the middle rates by preparation. -/
theorem clear_stage_eq {M : Type} [Fintype M] [DecidableEq M]
    (hg : good2 π p A T y f a) (b : ↥(@stageR₂ p.params n (mats p A T) y π a) → Z) :
    letI := p.params
    clearOffₙ (M := M) π p A (worldOf p T y f) (stageB3 (mats p A T) y π a b) =
      clearOffₙ (M := M) π p A (worldOf p T y f) (stageAll (mats p A T) y π a b) := by
  let _ := p.params
  funext D κ w
  ext x
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hh d hd
    exact ⟨(hh d hd).1,
      (cleanK_gRates π p A (worldOf p T y f) (mats p A T) y κ w d hd).2.1,
      (clean_middle hg κ w d hd).2.2⟩
  · intro hh d hd
    exact ⟨(hh d hd).1, Finset.notMem_empty _, Finset.notMem_empty _⟩

variable {M : Type} [Fintype M] [DecidableEq M] (us : Req → Mark M) (m₀ : Fin n → M)
  (adv : Multi.Adversary n P Parallel.Rpm)

/-- A fresh keyed request can be weakened to empty exactly when a digest meets one of the
trial caps. The amortized load estimate charges all keys together. -/
theorem charge_caps (hg : good3 π p A T y f a b) (ρ : SubState (U × @Storeₙ p.params M n)) :
    letI := p.params
    let w := worldOf p T y f
    prunedWithₙ π p A w us m₀ adv (clearAt π p A w) ρ ≤
      prunedWithₙ π p A w us m₀ adv (clearOffₙ π p A w (stageB3 (mats p A T) y π a b)) ρ +
        1024 * trialBound n * limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ * Cut.wt ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  obtain ⟨_,_,_,hu,_,_⟩ := hg
  let w := worldOf p T y f
  let R := stageB3 (mats p A T) y π a b
  have hc : R.1.card ≤ n * 2^50 := by
    refine Finset.card_image_le.trans ?_
    rw [card_gTrials]
    exact Nat.mul_le_mul_left _ (card_trials_le p)
  refine prunedK_clear_count id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w)
    Multi.Shared.Won (clearAt π p A w) (clearOffₙ π p A w R) R.1 (limit p)
    MeasurableSpace.measurableSet_top ?_ hu.digest hc (userAt π p A w adv) ρ
  intro D κ z hz
  apply Eq.symm
  apply clearOffₙ_of_clean
  unfold CleanK w worldOf
  simp only [ys_assign, fs_assign]
  exact fun d hd ↦ ⟨fun hm ↦ hz ⟨d, hd, hm⟩, Finset.notMem_empty _, Finset.notMem_empty _⟩

end leanSphincs.QuantumGame.Multi.Qrpm
