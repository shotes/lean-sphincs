module

public import Proof.Qrpm.Multi.StageGame
public import Proof.Qrpm.Multi.Comparison

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge StaticWave
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n B P q : ℕ} (p : Profile) (us : Req → Mark M)
  (m₀ : Fin n → M) (b : Multi.Adversary n P Parallel.Rpm)

/-- Only the enabled, usable sectors need a book. This statement is deliberately homogeneous
in the sector state: it also applies to a sector of zero trace. -/
def Pays (π : Equiv.Perm (X × Z)) (A : Fin n → Word) (T : Fin n → Table)
    (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (c : ℝ≥0∞) : Prop :=
  letI := p.params
  let w := worldOf p T y f
  let G := clearOffₙ (M := M) π p A w (regJ π p A T y t)
  let ρ := startJ π p A T y f t m₀
  prunedWithₙ π p A w us m₀ b G ρ ≤ c * Cut.wt ρ +
    contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G ρ

theorem game_sector {π : Equiv.Perm (X × Z)} {A : Fin n → Word} {T : Fin n → Table}
    {y : Fin n → @Round p.params → X} {f : JointKey} {c : ℝ≥0∞}
    (hp : ∀ t, UsableAll π p A T y f t → enabledₙ π p A (worldOf p T y f) →
      Pays p us m₀ b π A T y f t c) :
    letI := p.params
    (gameStages π p A T y f us m₀ b).SectorBound
      (fun k k' h ↦ UsableAll π p A T y f (h,k,k') ∧ enabledₙ π p A (worldOf p T y f) ∧ True)
      (fun _ _ _ ↦ c) := by
  let _ := p.params
  intro k k' h hu
  let D := mats p A T
  let a := aRes (stageR₁ D y) k
  let z := bRes (stageR₁ D y) (stageR₂ D y π) a k'
  have h₁ : good1 π p A T y f := ⟨k,k',h,hu.1⟩
  have h₂ : good2 π p A T y f a := ⟨k,k',h,hu.1,fun _ _ ↦ rfl⟩
  have h₃ : good3 π p A T y f a z := ⟨k,k',h,hu.1,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  let st := gameStages π p A T y f us m₀ b
  refine le_trans ?_ (add_le_add (mul_le_mul' le_rfl
    (st.wt3 h₁ a h₂ z h₃ (cRes (stageR₁ D y) (stageR₂ D y π) (stageR₃ D y π) a z h))) le_rfl)
  dsimp only [st, gameStages, D, a, z]
  have he := cut_stages_res (M := D) (y := y) (π := π) h k k' (entryAt π p A (worldOf p T y f) m₀)
  dsimp only at he
  rw [he, clear_stage_eq h₂ z, stageAll_res (M := D) (y := y) (π := π) h k k']
  exact hp _ hu.1 hu.2.1

theorem split_of_pays (hp : ∀ T A y π f, Function.Injective A → CutGood p A T y π f →
    ∀ t, UsableAll π p A T y f t → enabledₙ π p A (worldOf p T y f) →
      Pays p us m₀ b π A T y f t (bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2)) :
    PaidSplit p n B P q us m₀ b := by
  let _ := p.params
  intro T A y π f hA hc
  have hs := game_sector p us m₀ b (hp T A y π f hA hc)
  have h := Stages.le_avg hs (fun h₁ k k' d hu ↦ hbad1 h₁ k k' d hu.1)
    (fun k h₂ k' d hu ↦ hbad2 k h₂ k' d hu.1) (fun k k' h₃ d hu ↦ hbad3 k k' h₃ d hu.1)
  have hh := le_sector_exceptional (π := π) (p := p) (A := A) (Tb := T) (y := y) (f := f)
    (en := enabledₙ π p A (worldOf p T y f)) (fun _ _ _ ↦ True)
    (fun _ _ _ ↦ bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2) h
  refine hh.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine avg_mono fun _ ↦ avg_mono fun _ ↦ avg_mono fun _ ↦ ?_
  rw [flag, ite_eq_right (not_not.mpr trivial), zero_add]

end leanSphincs.QuantumGame.Multi.Qrpm
