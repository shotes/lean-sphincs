module

public import Proof.Qrpm.Assembly.PathsRounds
public import Proof.Qrpm.Assembly.Window
public import Proof.Quantum.StaticWave.Composition

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec QuantumBridge Private Stopped StaticWave MeasureTheory _root_.Quantum
open scoped ENNReal

abbrev Sample := (Word × Table) × SpongeKeys X Z × Equiv.Perm (X × Z)

local instance sampleFintype : Fintype Sample :=
  instFintypeProd (Word × Table) (SpongeKeys X Z × Equiv.Perm (X × Z))

def perm (θ : Sample) := Paths.sigmaOf (spongePerm θ.2.1 θ.2.2)

def sampledRoot (p : Profile) (θ : Sample) := root p (publicH (perm θ)) θ.1.1 θ.1.2

/-- The static loads at the actual root of the sampled key. This root depends on `π`, `k` and
`k'`, so no union over roots bounds the failure of `HStatic18` here; `LoadConcrete.irregular_le`
rewrites the root to the structural outputs first. -/
def regular (p : Profile) (θ : Sample) : Prop :=
  HStatic18 θ.1.1.toList (sampledRoot p θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2 ∧
  SelfLoad36 θ.1.1.toList (sampledRoot p θ) θ.2.1.2.1 θ.2.1.2.2 θ.2.2

noncomputable def mass (p : Profile) (a : Adversary Ports) (θ : Sample) : ℝ≥0∞ :=
  avg fun R : Bases ↦ classifiedMass p θ.1.1 θ.1.2 R (unitaryOracle (rpmAction (perm θ))) a
    (publicH (perm θ))

theorem events_eq (p : Profile) (a : Adversary Ports) : qrpmEvents p a = avg (mass p a) := by
  let _ := p.params
  unfold qrpmEvents
  rw [avg_prod (mass p a), avg_prod (T := Word) (S := Table)]
  refine avg_congr fun P ↦ avg_congr fun T ↦ ?_
  let f := fun σ : Permutation ↦ avg fun R : Bases ↦
    classifiedMass p P T R (unitaryOracle (rpmAction σ)) a (publicH σ)
  exact calc
    avg f = avg (fun φ : Equiv.Perm (X × Z) ↦ f (Paths.sigmaOf φ)) :=
      (avg_equiv keccakStateEquiv.permCongr.symm f).symm
    _ = _ := (Paths.avg_fst_perm (fun φ ↦ f (Paths.sigmaOf φ))).symm.trans
      (Paths.avg_spongePerm (fun φ ↦ f (Paths.sigmaOf φ))).symm

theorem mass_le (p : Profile) (a : Adversary Ports) (θ : Sample) : mass p a θ ≤ 1 := by
  let : MeasurableSpace Output := ⊤
  refine avg_le fun R ↦ ?_
  unfold classifiedMass
  exact (measure_mono (Set.subset_univ _)).trans
    (show IsSubprobabilityMeasure (lawOf (unitaryOracle (rpmAction (perm θ)))
      (Surrogates.reveal p θ.1.2 (capped p (publicH (perm θ)) θ.1.1 θ.1.2 R)) a)
      from by unfold lawOf; infer_instance).1

/-- The indicator is on the *original* transformed sample. Nothing here
resamples `π` conditionally on its root, or assumes the root is independent. -/
noncomputable def loaded (p : Profile) (a : Adversary Ports) : ℝ≥0∞ :=
  avg fun θ ↦ flag (regular p θ) * mass p a θ

end leanSphincs.QuantumGame.Qrpm.Load
