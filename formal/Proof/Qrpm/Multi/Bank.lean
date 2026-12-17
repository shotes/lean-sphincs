module

public import Proof.Qrpm.Multi.ShortEvent
public import Proof.Qrpm.Multi.Coordinates
public import Proof.Qrom.Multi.Journal
public import Proof.Quantum.Multi.Layer

@[expose] public section

/-!
# The bank event of the joint book

The bank of the multi-user book is the mass of **one** joint short event `B7` on the common
store `Reg X Z (Coord n) (Fin n → M)` (live databases, one shared hardwired register, one
disclosed set of global coordinates and one inner memory per user): `bookBad7ₙ π p A T y F t j d`
at the journals `j : Fin n → Journal` (their visited pairs exempt) and the completed disclosure
vector `d`, read on the union of the frozen register `F` and the live databases.

* `evₙ`: the event family `j d ↦ mass (bookBad7ₙ … j d)` (`Multi.massEv`);
* `evₙ_mono`: inflation in every user's completed disclosure, hence a monotone payoff of the
  forecast (`Tapes`);
* `evₙ_anti_pages`: journals with more pages exempt more pairs, a smaller bank (page
  antitonicity, used to compare a child event to its parent at the same completion);
* `evₙ_frame`: a framed local instrument contracts the event at every completion;
* `evₙ_blind`: the event ignores the actual hardwired cells and the marks;
* `evₙ_eq_zero`, `evₙ_eq_zero_of_static`: zero mass on a register sector outside the event, in
  particular (at injective words and apart parameters) on states whose union carries no
  target vanishing on the joint skeleton of honest prefixes and static trials — for **every**
  disclosure vector, i.e. a zero initial bank for every forecast.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short StaticWave.Cut
open Spec Private StaticWave leanSphincs.QuantumGame.Qrpm leanSphincs.Security
  leanSphincs.Security.Graph Concrete
open leanSphincs.QuantumGame.Qrpm.Paths (Round)
open scoped ENNReal Classical

/-- The global coordinates of a profile are finite. -/
noncomputable instance coordFintypeP (p : Profile) (n : ℕ) : Fintype (@Coord p.params n) :=
  letI := p.params
  inferInstance

section bank

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → QuantumBridge.X)
  (F : Hw QuantumBridge.X QuantumBridge.Z) (t : SpongeKeys QuantumBridge.X QuantumBridge.Z)

/-- The common store of `n` users: global coordinates and a vector of inner memories. -/
abbrev StoreJ (p : Profile) (n : ℕ) (M : Type) : Type :=
  Reg QuantumBridge.X QuantumBridge.Z (@Coord p.params n) (Fin n → M)

/-- **The bank event family**: the mass of the joint short event `B7` of the journals at the
completed disclosure vector. -/
noncomputable def evₙ : (Fin n → @Journal p.params) →
    (Fin n → Multiset (@ForsPrice.View p.params)) →
    ∀ {B : QReg}, SubState (B × QReg.of (StoreJ p n M)) → ℝ≥0∞ :=
  massEv fun j d ↦ bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d

variable {π p A T y F t}

theorem evₙ_eq {B : QReg} (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (ρ : SubState (B × QReg.of (StoreJ p n M))) :
    evₙ π p A T y F t j d ρ =
      mass (bookBad7ₙ (M := Finset (@Coord p.params n) × (Fin n → M)) π p A T y F t j d) ρ :=
  rfl

/-- **Inflation**: the event is monotone in every user's completed disclosure. -/
theorem evₙ_mono {B : QReg} (j : Fin n → @Journal p.params)
    (ρ : SubState (B × QReg.of (StoreJ p n M))) :
    Monotone fun d ↦ evₙ π p A T y F t j d ρ (M := M) := fun _ _ h ↦ by
  let _ := p.params
  exact mass_subset _ ρ (shadow7ₙ_mono fun i ↦ h i)

/-- **Page antitonicity**: journals with more pages, a smaller event at the same completion. -/
theorem evₙ_anti_pages {B : QReg} {j j' : Fin n → @Journal p.params}
    (h : ∀ i, letI := p.params; (j i).pages ⊆ (j' i).pages)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (ρ : SubState (B × QReg.of (StoreJ p n M))) :
    evₙ π p A T y F t j' d ρ ≤ evₙ π p A T y F t j d ρ :=
  mass_subset _ ρ (bookBad7ₙ_anti_pages h)

/-- **Local instruments** contract the event at every completion. -/
theorem evₙ_frame {B : QReg} (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (ρ : SubState (B × QReg.of (StoreJ p n M)))
    (o : LocalSig.instruments.{0}.Op B) :
    (∑' b, evₙ π p A T y F t j d (B := LocalSig.instruments.next o b)
      (((LocalSig.Interp.instruments o).frame (QReg.of (StoreJ p n M))).post ρ b)) ≤
      evₙ π p A T y F t j d ρ :=
  mass_frame _ ρ o

/-- **Blind** to the actual hardwired cells and the marks. -/
theorem evₙ_blind (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params))
    {D : DbReg QuantumBridge.X QuantumBridge.Z} {W W' : Hw QuantumBridge.X QuantumBridge.Z}
    {m m' : Finset (@Coord p.params n) × (Fin n → M)} :
    (D, W, m) ∈ bookBad7ₙ π p A T y F t j d ↔ (D, W', m') ∈ bookBad7ₙ π p A T y F t j d :=
  Iff.rfl

/-- **Zero mass off the event**: a state whose diagonal support avoids the event at every
completion has zero mass at every completion. -/
theorem evₙ_eq_zero {B : QReg} {ρ : SubState (B × QReg.of (StoreJ p n M))}
    (j : Fin n → @Journal p.params)
    (h : ∀ a, ρ.matrix a a ≠ 0 → ∀ d, a.2 ∉ bookBad7ₙ π p A T y F t j d)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) : evₙ π p A T y F t j d ρ = 0 :=
  mass_off _ ρ fun a ha ↦ h a ha d

/-- **Zero initial bank at the joint skeleton.** At injective public words and apart digest
parameters, a state whose every diagonal support element has a union carrying no target vanishing
on the honest prefixes and static trials of all users has zero mass at every journal vector and
every completion, whatever the hardwired cells and marks. -/
theorem evₙ_eq_zero_of_static (hA : Function.Injective A)
    (hP : ∀ i, letI := p.params; MixedTarget.ParamApart (parOf p A T i))
    {B : QReg} {ρ : SubState (B × QReg.of (StoreJ p n M))}
    (hU : ∀ a, ρ.matrix a a ≠ 0 → letI := p.params
      ∀ (Y : Type) (out : QuantumBridge.X → Y) (tgt : List QuantumBridge.X → Option Y),
        (∀ (j : Fin n) (s : Position) (k : ℕ),
          tgt ((GraphTarget.honTail (matOf p A T j) (y j) s).take k) = none) →
        (∀ (j : Fin n) (q : OtsKey × ℕ), q ∈ FixedTrial.trials →
          tgt [FixedTrial.trialRate (parOf p A T j) (dataOf p A T y j) q.1 q.2] = none) →
        union F a.2.1 ∉ TargetBad π out tgt)
    (j : Fin n → @Journal p.params) (d : Fin n → Multiset (@ForsPrice.View p.params)) :
    evₙ π p A T y F t j d ρ = 0 :=
  evₙ_eq_zero j (fun a ha d ↦ by
    obtain ⟨b, D, W, m⟩ := a
    exact not_mem_bad7ₙ_of_static hA hP (hU _ ha) _ _ d W m) d

end bank

end leanSphincs.QuantumGame.Multi.Qrpm

end
