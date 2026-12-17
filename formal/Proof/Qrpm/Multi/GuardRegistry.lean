module

public import Proof.Qrpm.Multi.Guards
public import Proof.Qrpm.Multi.Registry

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open QuantumGame.Qrpm Paths Core Spec Private QuantumBridge _root_.Quantum _root_.Quantum.Sponge

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- The simultaneous ledger covers the middle rates and output capacities of every trial. -/
theorem guard_trials (h : Book.Hist) :
    letI := p.params
    (gReg (mats p A T) y π t).2.2 ⊆ guardX π p A T y f t h ∧
    (gReg (mats p A T) y π t).1 ⊆ guardZ π p A T y f t h := by
  let _ := p.params
  constructor
  · intro x hx
    obtain ⟨⟨i,k⟩,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,mem_gTrials.mp hk,rfl⟩⟩))
  · intro z hz
    obtain ⟨⟨i,k⟩,hk,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨k,mem_gTrials.mp hk,rfl⟩⟩))

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
