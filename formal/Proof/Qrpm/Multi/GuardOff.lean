module

public import Proof.Qrpm.Multi.Hardware
public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Multi.Monitored
public import Proof.Qrpm.Assembly.BookReached

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner
  QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey)

/-- The book and the stopped exposure law use exactly the same partial triple. -/
theorem frozenJ_eq_fullJ (hi : Function.Injective (Pages.capJ π p A T y f)) :
    @frozenJ p.params n (mats p A T) π y f = Pages.fullJ π p A T y f := by
  let _ := p.params
  have hp := progOf_frozenJ (mats p A T) π y (f := f) hi
  refine Prod.ext rfl (Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_))
  · unfold Pages.fullJ
    dsimp only
    split
    · rename_i he
      obtain ⟨i, hi'⟩ := he
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi'
      obtain ⟨_,_,rfl⟩ := Joint.frozen_k_witness (material p (A i) (T i)) π (y i) f hv
      exact hp i (.programK x _) hv
    · rename_i he
      refine frozenJ_k_none _ _ _ _ fun u hu ↦ he ⟨u.1, ?_⟩
      exact (Joint.frozen_k_isSome _ _ _ _ _).mpr ⟨u.2,hu⟩
  · unfold Pages.fullJ
    dsimp only
    split
    · rename_i he
      obtain ⟨i, hi'⟩ := he
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hi'
      obtain ⟨_,_,rfl⟩ := Joint.frozen_k'_witness (material p (A i) (T i)) π (y i) f hv
      exact hp i (.programK' x _) hv
    · rename_i he
      refine frozenJ_k'_none _ _ _ _ fun u hu ↦ he ⟨u.1, ?_⟩
      exact (Joint.frozen_k'_isSome _ _ _ _ _).mpr ⟨u.2,hu⟩

namespace Guards

/-- Initial rows were all installed; a one-block private row is disjoint from every digest,
including a digest for a different key. -/
theorem free_input {W : Hw X Z} {bs : Fin n → List (@Batch p.params)}
    (hs : Pages.SafeJ π p A T y f bs W) (hb : ∀ i, none ∈ bs i)
    (i : Fin n) (m : Req) (b : Base)
    (hfree : W.2.1 (Trial.inState (Trial.dinp p (A i) (T i) (y i) f m b)).1 = none) :
    (Pages.fullJ π p A T y f).2.1 (Trial.inState (Trial.dinp p (A i) (T i) (y i) f m b)).1 = none := by
  let _ := p.params
  unfold Pages.fullJ
  dsimp only
  refine ite_eq_right ?_
  rintro ⟨j,hj⟩
  rw [Pages.frozen_k_freeJ hs hb j i m b hfree] at hj
  cases hj

variable (t : SpongeKeys X Z) (h : Book.Hist)

theorem free_rate {x : X} (hx : x ∉ guardX π p A T y f t h) :
    (Pages.fullJ π p A T y f).2.2 x = none := by
  let _ := p.params
  unfold Pages.fullJ
  dsimp only
  refine ite_eq_right ?_
  rintro ⟨i,hi⟩
  obtain ⟨r,hr⟩ := (Joint.frozen_k'_isSome (material p (A i) (T i)) π (y i) f x).mp hi
  exact hx (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩⟩)))

theorem free_cap {z : Z} (hz : z ∉ guardZ π p A T y f t h) :
    (Pages.fullJ π p A T y f).1 z = none := by
  let _ := p.params
  by_contra hn
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨q,hq,-⟩ := Pages.fullJ_h_witness hv
  exact hz (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨q.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨q.2,Finset.mem_univ _,hq⟩⟩)))

end Guards
end leanSphincs.QuantumGame.Multi.Qrpm
