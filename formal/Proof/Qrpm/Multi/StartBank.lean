module

public import Proof.Qrpm.Multi.Bank
public import Proof.Qrpm.Multi.SkeletonStart
public import Proof.Qrpm.Multi.Prepared
public import Proof.Qrpm.Multi.Entry

@[expose] public section

/-!
# Zero initial bank on the actual joint start sector

The frozen register of the joint book is the start hardware of the whole forest,
`startHwJ (mats p A Tb) y π f t`: the structural rows of all users (`frozenJ`) over the static
trial rows of the global registry (`gStatic`). On a prepared world (`UsableAll`):

* the joint skeleton `GoodF` separates the forest of all users' rounds and trials, so the start
  hardware reaches only honest paths (`union_not_bad_startJ`);
* live databases supported on the registry cells add nothing to it (`hwView_startJ_of_sub`);
* every user's digest parameter is apart from the multi-round addresses (`Ready.apart`).

Hence (`not_mem_bookBad7ₙ_start`) a store whose live databases sit on the registry cells is outside
the joint short event `B7` at every journal vector, every completed disclosure vector, every
hardwired register and every memory, and (`evₙ_start_eq_zero`) a substate supported on such stores
has zero bank for every forecast; `evₙ_entry_eq_zero` instantiates it at the compressed sector
entry `startJ`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut
open Spec Private StaticWave leanSphincs.QuantumGame.Qrpm leanSphincs.Security
  leanSphincs.Security.Graph Concrete
open leanSphincs.QuantumGame.Qrpm.Paths (Round)
open scoped ENNReal Classical

section start

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {Tb : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}
  {f : Paths.JointKey} {t : SpongeKeys QuantumBridge.X QuantumBridge.Z}

/-- Live databases supported on the cells of the global trial registry. -/
def OnRegistry (p : Profile) (A : Fin n → Word) (Tb : Fin n → Table)
    (y : Fin n → @Round p.params → QuantumBridge.X)
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z))
    (t : SpongeKeys QuantumBridge.X QuantumBridge.Z) (D : DbReg QuantumBridge.X QuantumBridge.Z) :
    Prop :=
  letI := p.params
  (∀ z, (D.1 z).isSome → z ∈ gCaps (mats p A Tb) y π t.2.1 t.2.2) ∧
    (∀ x, (D.2.1 x).isSome → x ∈ gRates (mats p A Tb) y) ∧
    ∀ x, (D.2.2 x).isSome → x ∈ gXis (mats p A Tb) y π t.2.1

/-- **The start hardware carries no target vanishing on the joint skeleton**: on a prepared world,
below live databases on the registry cells, the union is outside every target event vanishing on
the honest prefixes and static trials of all users. -/
theorem union_startHwJ_not_bad (hU : UsableAll π p A Tb y f t)
    {D : DbReg QuantumBridge.X QuantumBridge.Z} (hD : OnRegistry p A Tb y π t D) :
    letI := p.params
    ∀ (Y : Type) (out : QuantumBridge.X → Y) (tgt : List QuantumBridge.X → Option Y),
      (∀ (j : Fin n) (s : Position) (k : ℕ),
        tgt ((GraphTarget.honTail (matOf p A Tb j) (y j) s).take k) = none) →
      (∀ (j : Fin n) (q : OtsKey × ℕ), q ∈ FixedTrial.trials →
        tgt [FixedTrial.trialRate (parOf p A Tb j) (dataOf p A Tb y j) q.1 q.2] = none) →
      union (startHwJ (mats p A Tb) y π f t) D ∉ TargetBad π out tgt := by
  let _ := p.params
  intro Y out tgt hs ht
  obtain ⟨h1, h2, h3⟩ := hD
  refine union_not_bad_startJ (T := t.2.1) (T' := t.2.2) t.1 hU.forest.2
    (hwView_startJ_of_sub t.1 h1 h2 h3) out tgt fun u ↦ ?_
  obtain ⟨i, r | q⟩ := u
  · have e : pathF (mats p A Tb) y (some (i, .inl r)) =
        (GraphTarget.honTail (matOf p A Tb i) (y i) r.1.1).take (r.1.2.val + 1) :=
      SkeletonMixed.pathIn_eq_take (mats p A Tb i) (y i) r
    rw [e]
    exact hs i r.1.1 _
  · exact ht i q.1 q.2

/-- **The actual start sector is outside `B7`**: on a prepared world with distinct public words,
a store whose live databases sit on the registry cells is outside the joint short event read
through the start hardware, at every journal vector, disclosure vector, hardwired register and
memory. -/
theorem not_mem_bookBad7ₙ_start (hA : Function.Injective A) (hU : UsableAll π p A Tb y f t)
    {D : DbReg QuantumBridge.X QuantumBridge.Z} (hD : OnRegistry p A Tb y π t D)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params))
    (W : Hw QuantumBridge.X QuantumBridge.Z) (m : M) :
    (D, W, m) ∉ bookBad7ₙ (M := M) π p A Tb y
      (letI := p.params; startHwJ (mats p A Tb) y π f t) t j d :=
  not_mem_bad7ₙ_of_static hA (fun i ↦ (hU.user i).apart) (union_startHwJ_not_bad hU hD) _ _ d W m

/-- **Zero initial bank on the actual start sector**: on a prepared world with distinct public
words, a substate of the common store whose every diagonal support element has its live databases
on the registry cells has zero bank `evₙ` through the start hardware, at every journal vector and
every completed disclosure vector (so for every forecast). -/
theorem evₙ_start_eq_zero (hA : Function.Injective A) (hU : UsableAll π p A Tb y f t)
    {B : QReg} {ρ : SubState (B × QReg.of (StoreJ p n M))}
    (hρ : ∀ a, ρ.matrix a a ≠ 0 → OnRegistry p A Tb y π t a.2.1)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    evₙ π p A Tb y (letI := p.params; startHwJ (mats p A Tb) y π f t) t j d ρ = 0 :=
  evₙ_eq_zero_of_static hA (fun i ↦ (hU.user i).apart)
    (fun a ha ↦ union_startHwJ_not_bad hU (hρ a ha)) j d

/-- **Zero bank at the compressed sector entry** `startJ` (`Entry`): its states keep every live
database on the registry cells, so on a prepared world with distinct public words and injective
joint structural capacities the bank through the start hardware vanishes at every journal vector
and every completed disclosure vector. -/
theorem evₙ_entry_eq_zero (hA : Function.Injective A) (hU : UsableAll π p A Tb y f t)
    (hi : Function.Injective (Pages.capJ π p A Tb y f)) (m₀ : Fin n → M)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    evₙ π p A Tb y (letI := p.params; startHwJ (mats p A Tb) y π f t) t j d
      (B := leanSphincs.QuantumGame.U) (startJ π p A Tb y f t m₀) = 0 :=
  evₙ_start_eq_zero hA hU (fun a ha ↦ startJ_onRegistry hi a ha) j d

end start

end leanSphincs.QuantumGame.Multi.Qrpm

end
