module

public import Proof.Qrpm.Multi.StageClear
public import Proof.Qrpm.Multi.StageCuts

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm FixedSplit Paths Spec Private StaticWave StaticWave.Triple QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n : ℕ} {π : Equiv.Perm (X × Z)}
  {p : Profile} {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X}
  {f : JointKey} {a : ↥(@stageR₁ p.params n (mats p A T) y) → Z}
  {b : ↥(@stageR₂ p.params n (mats p A T) y π a) → Z}

private theorem pathOff_world {B : Registry X Z}
    (h : letI := p.params; ∀ i, PathOff B (mats p A T i) π (y i) f) :
    PathOffₙ π p A (worldOf p T y f) B := by
  let _ := p.params
  simp only [PathOffₙ, worldOf, table_assign, ys_assign, fs_assign]
  exact h

theorem off_first (hg : good1 π p A T y f) :
    letI := p.params; PathOffₙ π p A (worldOf p T y f) (stageB1 (mats p A T) y) :=
  pathOff_world (pathOff_stage1 hg)

theorem off_second (hg : good2 π p A T y f a) :
    letI := p.params; PathOffₙ π p A (worldOf p T y f) (stageB2 (mats p A T) y π a) :=
  pathOff_world (pathOff_stage2 hg)

theorem off_third (hg : good3 π p A T y f a b) :
    letI := p.params; PathOffₙ π p A (worldOf p T y f) (stageB3 (mats p A T) y π a b) :=
  pathOff_world (pathOff_stage3 hg)

/-- Compute each weight at the *original* setup by composing the cuts. In particular this
does not assume uniform independent rows after conditioning on the preceding outcomes. -/
theorem entry_sector_bound (m₀ : Fin n → M) {B : Registry X Z} {w : @World p.params n}
    (hp : PathOffₙ π p A w B) (t : SpongeKeys X Z) :
    letI := p.params
    Cut.wt (Sector.ecut (secSet3 (JMem n (Coord n) M) B t) (entryAt π p A w m₀)) ≤ regWeight B := by
  let _ := p.params
  exact wt_ecut_after_le (∅,m₀) B (regCharge B) (regCharge_off B) t (setupPrefix π p A w)
    (setupPrefix_reg_free hp)

theorem off_pair (h₁ : good1 π p A T y f) (h₂ : good2 π p A T y f a) :
    letI := p.params
    PathOffₙ π p A (worldOf p T y f) (∅, stageR₁ (mats p A T) y, stageR₂ (mats p A T) y π a) := by
  let _ := p.params
  exact fun i r ↦ ⟨Finset.notMem_empty _, (off_first h₁ i r).2.1, (off_second h₂ i r).2.2⟩

theorem off_all (h₁ : good1 π p A T y f) (h₂ : good2 π p A T y f a) (h₃ : good3 π p A T y f a b) :
    letI := p.params
    PathOffₙ π p A (worldOf p T y f) (stageAll (mats p A T) y π a b) := by
  let _ := p.params
  exact fun i r ↦ ⟨(off_third h₃ i r).1, (off_pair h₁ h₂ i r).2⟩

end leanSphincs.QuantumGame.Multi.Qrpm
