module

public import Proof.Qrpm.Multi.Prepared
public import Proof.Qrpm.Multi.Hardware

@[expose] public section

/-!
# The prepared world against the shared frozen register

On the joint skeleton `GoodF` of a prepared world (`UsableAll`):

* `UsableAll.capJ_injective`: the capacities of the structural rows of all users are distinct, the
  joint injection needed for the shared frozen register `Pages.fullJ`;
* `UsableAll.offW_fullJ`: no trial cell of any user (the global registry `gReg` of the triple) is a
  frozen structural cell of any user. The `k` cells by injective static entering rates, the `k'`
  cells by distinct middle rates of the forest edges, the `h` cells by distinct capacities: trials
  and rounds of different users are compared exactly as within one user.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security Paths FixedTrial
  SkeletonMixed Spec Private GraphRuntime.Staged
open _root_.Quantum _root_.Quantum.Sponge

variable {n : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word} {T : Fin n → Table}
  {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}

/-- **The structural capacities of all users are distinct** in a prepared world. -/
theorem UsableAll.capJ_injective (h : UsableAll π p A T y f t) :
    Function.Injective (Pages.capJ π p A T y f) := by
  let _ := p.params
  intro q q' e
  have := h.forest.2.capacity (a₁ := some (q.1, .inl q.2)) (a₂ := some (q'.1, .inl q'.2)) e
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at this
  exact Prod.ext this.1 this.2

/-- **No trial cell of any user is a frozen structural cell of any user.** -/
theorem UsableAll.offW_fullJ (h : UsableAll π p A T y f t) :
    letI := p.params
    DeployTrial.OffW (gReg (mats p A T) y π t) (Pages.fullJ π p A T y f) := by
  let _ := p.params
  have hs := h.forest.2
  have hx := h.forest.1
  refine ⟨fun z hz ↦ ?_, fun x hx' ↦ ?_, fun x hx' ↦ ?_⟩
  · cases hv : (Pages.fullJ π p A T y f).1 z with
    | none => rfl
    | some v =>
      obtain ⟨q, rfl, -⟩ := Pages.fullJ_h_witness hv
      obtain ⟨iq, hiq, e⟩ := mem_image.1 hz
      have hq : iq.2 ∈ trials := mem_gTrials.1 hiq
      have := hs.capacity (a₁ := some (iq.1, .inr ⟨iq.2, hq⟩)) (a₂ := some (q.1, .inl q.2)) e
      simp at this
  · have hn : ¬∃ i, ((Pruning.Deploy.full π p (A i) (T i) (y i) f).2.1 x).isSome := by
      rintro ⟨i, hi⟩
      obtain ⟨r, hr⟩ := (Joint.frozen_k_isSome _ π (y i) f x).1 hi
      obtain ⟨iq, hiq, e⟩ := mem_image.1 hx'
      have hq : iq.2 ∈ trials := mem_gTrials.1 hiq
      have := hx (a₁ := (iq.1, .inr ⟨iq.2, hq⟩)) (a₂ := (i, .inl r)) (e.trans hr.symm)
      simp at this
    simp only [Pages.fullJ, hn, ite_false]
  · have hn : ¬∃ i, ((Pruning.Deploy.full π p (A i) (T i) (y i) f).2.2 x).isSome := by
      rintro ⟨i, hi⟩
      obtain ⟨r, hr⟩ := (Joint.frozen_k'_isSome _ π (y i) f x).1 hi
      obtain ⟨iq, hiq, e⟩ := mem_image.1 hx'
      have hq : iq.2 ∈ trials := mem_gTrials.1 hiq
      rw [gXi_eq_cross (f := f) (k' := t.2.2) iq hq] at e
      have hm : (midAt (mats p A T i) π (y i) f r).1 =
          (Skeleton.cross (xF (mats p A T) y) prevF π (aF (mats p A T) y π f t.2.1)
            (capF (mats p A T) y π f t.2.1 t.2.2) ((i, .inl r), prevF (i, .inl r))).1 := by
        rw [Skeleton.cross_edge, midAt_eq]
        rfl
      have := hs.middle (e.trans (hr.symm.trans hm))
      simp at this
    simp only [Pages.fullJ, hn, ite_false]

end leanSphincs.QuantumGame.Multi.Qrpm
