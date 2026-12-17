module

public import Proof.Qrpm.Assembly.EventFresh
public import Proof.Qrpm.Assembly.EligiblePerm

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Skeleton

open _root_.Quantum _root_.Quantum.Sponge

variable {I X Z : Type} [AddCommGroup Z] (x : I → X) (prev : I → Option I)
  (π : Equiv.Perm (X × Z)) (a c : I → Z)

/-- A node's capacity, with the extra argument `none` denoting the sponge root. -/
def capOf : Option I → Z
  | none => 0
  | some i => c i

/-- `a i` is the input capacity of the *honest* edge, not the mask.
The second index ranges over all possible parents, even the wrong ones. -/
def cross (e : I × Option I) : X × Z :=
  π (x e.1, capOf c e.2 + (a e.1 - capOf c (prev e.1)))

theorem cross_edge (i : I) : cross x prev π a c (i,prev i) = π (x i,a i) := by
  simp only [cross, add_sub_cancel]

structure Separated : Prop where
  capacity : Function.Injective (capOf c)
  middle : Function.Injective (fun e ↦ (cross x prev π a c e).1)

/-- Subtable of the static rows. No values of `h` are prescribed. -/
structure Rows (D : Dbs X Z) : Prop where
  k : ∀ u v, D.k u = some v → ∃ i, u = x i ∧ v = a i - capOf c (prev i)
  k' : ∀ u v, D.k' u = some v → ∃ i, u = (π (x i,a i)).1 ∧ v = c i - (π (x i,a i)).2

variable {x prev π a c} {D : Dbs X Z}
  {path : Option I → List X} (hn : path none = [])
  (hp : ∀ i, path (some i) = path (prev i) ++ [x i])
  (hg : Separated x prev π a c) (hr : Rows x prev π a c D)

include hg hr in
theorem one {u ξ : X} {v b z : Z} {p : Option I} (hk : D.k u = some v)
    (he : π (u,capOf c p + v) = (ξ,z)) (hk' : D.k' ξ = some b) :
    ∃ i, p = prev i ∧ u = x i ∧ z + b = capOf c (some i) := by
  obtain ⟨i,rfl,rfl⟩ := hr.k _ _ hk
  obtain ⟨j,hj,hb⟩ := hr.k' _ _ hk'
  have h : (i,p) = (j,prev j) := hg.middle ((congrArg Prod.fst he).trans
    (hj.trans (congrArg Prod.fst (cross_edge x prev π a c j)).symm))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rw [← cross_edge x prev π a c i] at hb
  change cross x prev π a c (i,prev i) = (ξ,z) at he
  refine ⟨i,rfl,rfl,?_⟩
  rw [hb, he]; exact add_sub_cancel _ _

include hg hr hp hn in
theorem tail {t : List X} {z : Z} (ht : IsTail π D t z) :
    ∃ i, z = capOf c i ∧ t = path i := by
  induction ht with
  | nil => exact ⟨none,rfl,hn.symm⟩
  | snoc _ hk he hk' ih =>
    obtain ⟨i,rfl,rfl⟩ := ih
    obtain ⟨j,rfl,rfl,h⟩ := one hg hr hk he hk'
    exact ⟨some j,h,(hp j).symm⟩

include hg hr hp hn in
theorem pair {s : X × Z} (hs : s ∈ IP π D) : ∃ e, cross x prev π a c e = s := by
  obtain ⟨u,z,v,⟨_,ht⟩,hk,rfl⟩ := hs
  obtain ⟨i,rfl,_⟩ := tail hn hp hg hr ht
  obtain ⟨j,rfl,rfl⟩ := hr.k _ _ hk
  exact ⟨(j,i),rfl⟩

include hg hr hp hn in
theorem good : _root_.Quantum.Sponge.Good π D := by
  constructor
  · intro z t t' ht ht'
    obtain ⟨i,h,rfl⟩ := tail hn hp hg hr ht
    obtain ⟨j,h',rfl⟩ := tail hn hp hg hr ht'
    exact congrArg path (hg.capacity (h.symm.trans h'))
  · intro s hs t ht he
    obtain ⟨i,rfl⟩ := pair hn hp hg hr hs
    obtain ⟨j,rfl⟩ := pair hn hp hg hr ht
    exact congrArg _ (hg.middle he)

section reach
variable [AddCommGroup X] {Y : Type} {out : X → Y}

include hg hr hp hn in
theorem reaches {t : List X} {y : Y} (h : Reaches π D out t y) : ∃ i, t = path (some i) := by
  obtain ⟨_,_,_,⟨t₀,_,_,_,_,_,rfl,ht,hk,he,hk',_⟩,_⟩ := h
  obtain ⟨i,rfl,rfl⟩ := tail hn hp hg hr ht
  obtain ⟨j,rfl,rfl,_⟩ := one hg hr hk he hk'
  exact ⟨j,(hp j).symm⟩

include hg hr hp hn in
theorem not_bad (tgt : List X → Option Y) (ht : ∀ i, tgt (path (some i)) = none) :
    D ∉ TargetBad π out tgt := by
  refine not_mem_targetBad_iff.mpr ⟨good hn hp hg hr,?_⟩
  intro t y hy h
  obtain ⟨i,rfl⟩ := reaches hn hp hg hr h
  rw [ht] at hy
  cases hy

end reach
end leanSphincs.QuantumGame.Qrpm.Skeleton
