module

public import Proof.Quantum.Hybrid.Grade.ProgramErase
public import Proof.Quantum.Hybrid.Grade.RecordPorts

@[expose] public section

open Matrix
open scoped Kronecker

universe w

namespace Quantum.Xmss.Assembly

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid

/-! ## Sequencing, substitution and transport -/

section shape

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- `DropsTo` for substitutions whose commands drop. -/
theorem dropsTo_substitute (L : Hw X Z) {spec₀ : QuantumOracleSpec.{0, 0}}
    {σ₁ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwSpec X Z M))}
    {σ₂ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))}
    (h : ∀ A c, DropsTo L (σ₁ A c) (σ₂ A c)) {Ω : QReg → Type} {A : QReg}
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀) Ω A) :
    DropsTo L (x.substitute σ₁) (x.substitute σ₂) := by
  induction x using IPFunctor.IFreeM.inductionOn with
  | pure _ y => exact DropsTo.pure y
  | liftBind A c next ih =>
    rw [IPFunctor.IFreeM.substitute_liftBind, IPFunctor.IFreeM.substitute_liftBind]
    refine DropsTo.bind (h A c) fun u ans ↦ ?_
    obtain ⟨b, hb⟩ := ans
    subst hb
    exact ih b

end shape

def keepMem {M V : Type} (m : M) (_ : Option V) : M := m

/-! ## Programs with record calls -/

section drop

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {M : Type}

variable (S) in
/-- **`DropRec S x y`**: the program `x` over `recHwSpec` (memory `Finset S × M`) is `y` over
`hwSpec` with memory `Unit`, with record calls inserted (each followed by the relabelling `e`
back to the register before the call), its reads updating the memory arbitrarily where `y`'s keep
it, and its continuations after a read depending on the read value only. -/
inductive DropRec {Ω : QReg → Type w} : {A : QReg} →
    QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A →
      QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A → Prop
  | pure {A : QReg} (y : Ω A) : DropRec (QuantumComp.pure y) (QuantumComp.pure y)
  | prim {A : QReg} (o : LocalSig.instruments.{0}.Op A)
      {k : (b : LocalSig.instruments.{0}.Outcome o) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (LocalSig.instruments.next o b)}
      {k' : (b : LocalSig.instruments.{0}.Outcome o) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω (LocalSig.instruments.next o b)}
      (h : ∀ b, DropRec (k b) (k' b)) :
      DropRec (QuantumComp.primBind o k) (QuantumComp.primBind o k')
  | sponge {A : QReg} (i : SpongePort) (E : QReg)
      (ℓ : A ≃ (hwSpec X Z Unit).In (.inl (.inl i)) × E)
      {k : (recHwSpec X Z S M).Result (.inl (.inl (.inl i))) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (QReg.of ((recHwSpec X Z S M).Out (.inl (.inl (.inl i))) × E))}
      {k' : (hwSpec X Z Unit).Result (.inl (.inl i)) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω
          (QReg.of ((hwSpec X Z Unit).Out (.inl (.inl i)) × E))}
      (h : ∀ r, DropRec (k r) (k' r)) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M) (.inl (.inl (.inl i))) E ℓ k)
        (QuantumComp.queryBind (spec := hwSpec X Z Unit) (.inl (.inl i)) E ℓ k')
  | readH {A : QReg} (z : Z) (upd : Finset S × M → Option X → Finset S × M) (E : QReg)
      (ℓ : A ≃ (hwSpec X Z Unit).In (.inl (.inr (.readH z keepMem))) × E)
      {k : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readH z upd)))) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (QReg.of ((recHwSpec X Z S M).Out (.inl (.inl (.inr (.readH z upd)))) × E))}
      {k' : (hwSpec X Z Unit).Result (.inl (.inr (.readH z keepMem))) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω
          (QReg.of ((hwSpec X Z Unit).Out (.inl (.inr (.readH z keepMem))) × E))}
      (h : ∀ (o : Option X) (p : Finset S × M), DropRec (k (o, p)) (k' (o, ()))) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M)
          (.inl (.inl (.inr (.readH z upd)))) E ℓ k)
        (QuantumComp.queryBind (spec := hwSpec X Z Unit) (.inl (.inr (.readH z keepMem))) E ℓ k')
  | readK {A : QReg} (x : X) (upd : Finset S × M → Option Z → Finset S × M) (E : QReg)
      (ℓ : A ≃ (hwSpec X Z Unit).In (.inl (.inr (.readK x keepMem))) × E)
      {k : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK x upd)))) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (QReg.of ((recHwSpec X Z S M).Out (.inl (.inl (.inr (.readK x upd)))) × E))}
      {k' : (hwSpec X Z Unit).Result (.inl (.inr (.readK x keepMem))) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω
          (QReg.of ((hwSpec X Z Unit).Out (.inl (.inr (.readK x keepMem))) × E))}
      (h : ∀ (o : Option Z) (p : Finset S × M), DropRec (k (o, p)) (k' (o, ()))) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M)
          (.inl (.inl (.inr (.readK x upd)))) E ℓ k)
        (QuantumComp.queryBind (spec := hwSpec X Z Unit) (.inl (.inr (.readK x keepMem))) E ℓ k')
  | readK' {A : QReg} (x : X) (upd : Finset S × M → Option Z → Finset S × M) (E : QReg)
      (ℓ : A ≃ (hwSpec X Z Unit).In (.inl (.inr (.readK' x keepMem))) × E)
      {k : (recHwSpec X Z S M).Result (.inl (.inl (.inr (.readK' x upd)))) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (QReg.of ((recHwSpec X Z S M).Out (.inl (.inl (.inr (.readK' x upd)))) × E))}
      {k' : (hwSpec X Z Unit).Result (.inl (.inr (.readK' x keepMem))) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω
          (QReg.of ((hwSpec X Z Unit).Out (.inl (.inr (.readK' x keepMem))) × E))}
      (h : ∀ (o : Option Z) (p : Finset S × M), DropRec (k (o, p)) (k' (o, ()))) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M)
          (.inl (.inl (.inr (.readK' x upd)))) E ℓ k)
        (QuantumComp.queryBind (spec := hwSpec X Z Unit) (.inl (.inr (.readK' x keepMem))) E ℓ k')
  | prog {A : QReg} (c : HwProg X Z) (E : QReg) (ℓ : A ≃ (hwSpec X Z Unit).In (.inr c) × E)
      {k : (recHwSpec X Z S M).Result (.inl (.inr c)) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω
          (QReg.of ((recHwSpec X Z S M).Out (.inl (.inr c)) × E))}
      {k' : (hwSpec X Z Unit).Result (.inr c) →
        QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω
          (QReg.of ((hwSpec X Z Unit).Out (.inr c) × E))}
      (h : ∀ r, DropRec (k r) (k' r)) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M) (.inl (.inr c)) E ℓ k)
        (QuantumComp.queryBind (spec := hwSpec X Z Unit) (.inr c) E ℓ k')
  | record {A : QReg} (T : Finset S) (E : QReg)
      (ℓ : A ≃ (recHwSpec X Z S M).In (.inr T) × E)
      (e : (recHwSpec X Z S M).Out (.inr T) × E ≃ A) (he : ∀ a, e (ℓ a) = a)
      {k : (recHwSpec X Z S M).Result (.inr T) →
        QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A}
      {y : QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A}
      (h : ∀ r, DropRec (k r) y) :
      DropRec (QuantumComp.queryBind (spec := recHwSpec X Z S M) (.inr T) E ℓ fun r ↦
        QuantumComp.primBind (L := LocalSig.instruments.{0})
          ⟨Unit, fun _ ↦ A, SubInstrument.relabel e⟩ fun _ ↦ k r) y

/-- `DropRec` is compatible with sequencing. -/
theorem DropRec.bind {Ω Ω' : QReg → Type w} {A : QReg}
    {x : QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω A}
    {y : QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A} (h : DropRec S x y)
    {k : ∀ u, Ω u → QuantumComp LocalSig.instruments.{0} (recHwSpec X Z S M) Ω' u}
    {k' : ∀ u, Ω u → QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω' u}
    (hk : ∀ u l, DropRec S (k u l) (k' u l)) : DropRec S (x.bind k) (y.bind k') := by
  induction h with
  | pure y => exact hk _ y
  | prim o _ ih => exact DropRec.prim o ih
  | sponge i E ℓ _ ih => exact DropRec.sponge i E ℓ ih
  | @readH _ z upd E ℓ k₀ k₀' _ ih =>
    exact DropRec.readH (S := S) z upd E ℓ (k := fun r ↦ (k₀ r).bind k)
      (k' := fun r ↦ (k₀' r).bind k') ih
  | @readK _ x upd E ℓ k₀ k₀' _ ih =>
    exact DropRec.readK (S := S) x upd E ℓ (k := fun r ↦ (k₀ r).bind k)
      (k' := fun r ↦ (k₀' r).bind k') ih
  | @readK' _ x upd E ℓ k₀ k₀' _ ih =>
    exact DropRec.readK' (S := S) x upd E ℓ (k := fun r ↦ (k₀ r).bind k)
      (k' := fun r ↦ (k₀' r).bind k') ih
  | prog c E ℓ _ ih => exact DropRec.prog c E ℓ ih
  | record T E ℓ e he _ ih => exact DropRec.record T E ℓ e he ih

/-- `DropRec` is compatible with sequencing of programs on a fixed final register. -/
theorem DropRec.bind₂ {A B C : QReg} {α β : Type}
    {x : QComp (recHwSpec X Z S M) A B α} {y : QComp (hwSpec X Z Unit) A B α}
    (h : DropRec S x y) {k : α → QComp (recHwSpec X Z S M) B C β}
    {k' : α → QComp (hwSpec X Z Unit) B C β} (hk : ∀ a, DropRec S (k a) (k' a)) :
    DropRec S (x.bind k) (y.bind k') :=
  DropRec.bind h (by rintro u ⟨rfl, a⟩; exact hk a)

end drop

section shape2

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {S : Type}
  {M : Type}

/-- `DropRec` for substitutions whose commands drop. -/
theorem dropRec_substitute {spec₀ : QuantumOracleSpec.{0, 0}}
    {σ₁ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (recHwSpec X Z S M))}
    {σ₂ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwSpec X Z Unit))}
    (h : ∀ A c, DropRec S (σ₁ A c) (σ₂ A c)) {Ω : QReg → Type} {A : QReg}
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀) Ω A) :
    DropRec S (x.substitute σ₁) (x.substitute σ₂) := by
  induction x using IPFunctor.IFreeM.inductionOn with
  | pure _ y => exact DropRec.pure y
  | liftBind A c next ih =>
    rw [IPFunctor.IFreeM.substitute_liftBind, IPFunctor.IFreeM.substitute_liftBind]
    refine DropRec.bind (h A c) fun u ans ↦ ?_
    obtain ⟨b, hb⟩ := ans
    subst hb
    exact ih b

/-- Substituting twice is substituting the substituted commands. -/
theorem substitute_substitute {I : Type*} {P Q R : IPFunctor.Endo I}
    (σ : IPFunctor.CommandSubstitution P Q) (τ : IPFunctor.CommandSubstitution Q R)
    {Ω : I → Type*} {s : I} (x : IPFunctor.IFreeM P Ω s) :
    (x.substitute σ).substitute τ = x.substitute fun s a ↦ (σ s a).substitute τ := by
  induction x using IPFunctor.IFreeM.inductionOn with
  | pure _ _ => rfl
  | liftBind s a next ih =>
    rw [IPFunctor.IFreeM.substitute_liftBind, IPFunctor.IFreeM.substitute_liftBind,
      IPFunctor.IFreeM.substitute_bind]
    congr 1
    funext t ans
    obtain ⟨b, hb⟩ := ans
    subst hb
    exact ih b

universe u v

variable {D : S → Type} {good : LazyProg X Z S D → Prop}

theorem realizeT_bind {Λ : LocalSig.{u, v}} {Ω Ω' : QReg → Type} {A : QReg}
    (val : (s : S) → D s) (x : QuantumComp Λ (tmplSpec X Z S D M good) Ω A)
    (g : ∀ u, Ω u → QuantumComp Λ (tmplSpec X Z S D M good) Ω' u) :
    realizeT val (x.bind g) = (realizeT val x).bind fun u a ↦ realizeT val (g u a) := by
  have h := IPFunctor.IFreeM.substitute_bind (tmplLens (good := good) (M := M) val).toSubstitution
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor Λ (tmplSpec X Z S D M good)) Ω A) g
  simp only [IPFunctor.IFreeM.substitute_toSubstitution] at h
  exact h

theorem realizeT_bind₂ {A B C : QReg} {α β : Type} (val : (s : S) → D s)
    (x : QComp (tmplSpec X Z S D M good) A B α) (k : α → QComp (tmplSpec X Z S D M good) B C β) :
    realizeT val (x.bind k) = QuantumComp₂.bind (realizeT val x) fun a ↦ realizeT val (k a) := by
  refine (realizeT_bind (Λ := LocalSig.instruments) val x _).trans ?_
  congr 1
  funext u p
  rcases p with ⟨rfl, a⟩
  rfl

theorem realizeT_substitute {spec₀ : QuantumOracleSpec.{0, 0}} (v : (s : S) → D s)
    (σ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (tmplSpec X Z S D M good)))
    {Ω : QReg → Type} {A : QReg}
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀) Ω A) :
    realizeT v (x.substitute σ) = x.substitute fun A c ↦ realizeT v (σ A c) := by
  simp only [realizeT, ← IPFunctor.IFreeM.substitute_toSubstitution]
  exact substitute_substitute _ _ x

theorem dropRec_realizeT_bind {Ω Ω' : QReg → Type} {A : QReg} (v : (s : S) → D s)
    {x : QuantumComp LocalSig.instruments.{0} (tmplSpec X Z S D M good) Ω A}
    {y : QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω A}
    (h : DropRec S (realizeT v x) y)
    {g : ∀ u, Ω u → QuantumComp LocalSig.instruments.{0} (tmplSpec X Z S D M good) Ω' u}
    {k : ∀ u, Ω u → QuantumComp LocalSig.instruments.{0} (hwSpec X Z Unit) Ω' u}
    (hk : ∀ u a, DropRec S (realizeT v (g u a)) (k u a)) :
    DropRec S (realizeT v (x.bind g)) (y.bind k) := by
  rw [realizeT_bind]
  exact DropRec.bind h hk

theorem dropRec_realizeT_substitute {spec₀ : QuantumOracleSpec.{0, 0}} (v : (s : S) → D s)
    {σ₁ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (tmplSpec X Z S D M good))}
    {σ₂ : IPFunctor.CommandSubstitution (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀)
      (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwSpec X Z Unit))}
    (h : ∀ A c, DropRec S (realizeT v (σ₁ A c)) (σ₂ A c)) {Ω : QReg → Type} {A : QReg}
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec₀) Ω A) :
    DropRec S (realizeT v (x.substitute σ₁)) (x.substitute σ₂) := by
  rw [realizeT_substitute]
  exact dropRec_substitute h x

theorem dropRec_realizeT_act_bind {A B C : QReg} {α β : Type} (v : (s : S) → D s)
    (p : SubInstrument A B α) {k : α → QComp (tmplSpec X Z S D M good) B C β}
    {k' : α → QComp (hwSpec X Z Unit) B C β} (h : ∀ a, DropRec S (realizeT v (k a)) (k' a)) :
    DropRec S (realizeT v ((QComp.act p).bind k)) ((QComp.act p).bind k') :=
  DropRec.prim (o := (⟨α, fun _ ↦ B, p⟩ : LocalSig.instruments.{0}.Op A)) h

theorem readLift_bind₂ {A B C : QReg} {α β : Type} (x : QComp (hwReadSpec X Z M) A B α)
    (k : α → QComp (hwReadSpec X Z M) B C β) :
    readLiftQ good (x.bind k) =
      QuantumComp₂.bind (readLiftQ good x) fun a ↦ readLiftQ good (k a) := by
  have h := IPFunctor.IFreeM.substitute_bind (readLens (S := S) (D := D) good).toSubstitution
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z M))
      (QuantumComp₂.Leaf B α) A) (fun _ p ↦ p.casesOn fun h a ↦ h ▸ k a)
  simp only [IPFunctor.IFreeM.substitute_toSubstitution] at h
  refine h.trans ?_
  congr 1
  funext u p
  rcases p with ⟨rfl, a⟩
  rfl

/-- A program over `hwReadSpec` with memory `Unit` as one over `hwSpec`, fixed final register. -/
def liftReadC {A B : QReg} {α : Type} (y : QComp (hwReadSpec X Z Unit) A B α) :
    QComp (hwSpec X Z Unit) A B α :=
  liftReadProg y

theorem liftReadProg_bind₂ {A B C : QReg} {α β : Type} (x : QComp (hwReadSpec X Z Unit) A B α)
    (k : α → QComp (hwReadSpec X Z Unit) B C β) :
    liftReadC (x.bind k) = QuantumComp₂.bind (liftReadC x) fun a ↦ liftReadC (k a) := by
  have h := IPFunctor.IFreeM.substitute_bind (liftReadLens (X := X) (Z := Z) (M := Unit)).toSubstitution
    (x : IPFunctor.IFreeM (QuantumComp.toIPFunctor LocalSig.instruments.{0} (hwReadSpec X Z Unit))
      (QuantumComp₂.Leaf B α) A) (fun _ p ↦ p.casesOn fun h a ↦ h ▸ k a)
  simp only [IPFunctor.IFreeM.substitute_toSubstitution] at h
  refine h.trans ?_
  congr 1
  funext u p
  rcases p with ⟨rfl, a⟩
  rfl

variable (good) in
/-- **A read program with memory `M` and one with memory `Unit` that read alike**: the template
lift of the first, realized at `v`, drops to the second. -/
abbrev ReadsRel (v : (s : S) → D s) {B C : QReg} {α : Type} (x : QComp (hwReadSpec X Z M) B C α)
    (y : QComp (hwReadSpec X Z Unit) B C α) : Prop :=
  DropRec S (realizeT v (readLiftQ good x)) (liftReadC y)

theorem readsRel_pure (v : (s : S) → D s) {B : QReg} {α : Type} (a : α) :
    ReadsRel good v (QuantumComp₂.pure a : QComp (hwReadSpec X Z M) B B α) (QuantumComp₂.pure a) :=
  DropRec.pure _

theorem ReadsRel.bind {v : (s : S) → D s} {A B C : QReg} {α β : Type}
    {x : QComp (hwReadSpec X Z M) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : ReadsRel good v x y) {k : α → QComp (hwReadSpec X Z M) B C β}
    {k' : α → QComp (hwReadSpec X Z Unit) B C β} (hk : ∀ a, ReadsRel good v (k a) (k' a)) :
    ReadsRel good v (x.bind k) (y.bind k') := by
  unfold ReadsRel
  rw [readLift_bind₂, realizeT_bind₂, liftReadProg_bind₂]
  exact DropRec.bind₂ h hk

theorem ReadsRel.map {v : (s : S) → D s} {A B : QReg} {α β : Type}
    {x : QComp (hwReadSpec X Z M) A B α} {y : QComp (hwReadSpec X Z Unit) A B α}
    (h : ReadsRel good v x y) (f : α → β) : ReadsRel good v (x.map f) (y.map f) := by
  rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.map_eq_bind_pure]
  exact h.bind fun a ↦ readsRel_pure v (f a)

theorem readsRel_act_bind (v : (s : S) → D s) {A B C : QReg} {α β : Type}
    (p : SubInstrument A B α) {k : α → QComp (hwReadSpec X Z M) B C β}
    {k' : α → QComp (hwReadSpec X Z Unit) B C β} (h : ∀ a, ReadsRel good v (k a) (k' a)) :
    ReadsRel good v ((QComp.act p).bind k) ((QComp.act p).bind k') :=
  DropRec.prim (o := (⟨α, fun _ ↦ B, p⟩ : LocalSig.instruments.{0}.Op A)) h

/-- A program over the sponge ports, lifted to the read ports at memories `M` and `Unit`. -/
theorem dropRec_readLift_liftOrdinary (v : (s : S) → D s) {Ω : QReg → Type} {A : QReg}
    (z : QuantumComp LocalSig.instruments.{0} (spongeSpec X Z) Ω A) :
    DropRec S (realizeT v (readLift good (z.liftOrdinary (t := hwReadCmdSpec X Z M))))
      (liftReadProg (z.liftOrdinary (t := hwReadCmdSpec X Z Unit))) := by
  induction z using QuantumComp.inductionOn with
  | pure _ y => exact DropRec.pure y
  | primBind _ o k ih => exact DropRec.prim o ih
  | queryBind _ i E ℓ k ih => exact DropRec.sponge i E ℓ ih

end shape2

end Quantum.Xmss.Assembly
