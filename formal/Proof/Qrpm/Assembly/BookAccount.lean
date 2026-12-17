module

public import Proof.Qrpm.Assembly.BookState
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.DeploySafe
public import Proof.Quantum.StaticWave.AwardInteraction

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {A : QReg}

/-- The classical evidence `L` is private to a branch: it is not an additional
oracle. No absence of live contacts with the hidden part of the graph is assumed. -/
structure State (bs : List (@Batch p.params)) (L : List Trial.Call)
    (ρ : SubState (A × Store p M)) : Prop where
  safe : Supp {s | Deploy.Safe π p P T y f bs s} ρ.matrix
  total : DSupp {s | NoBotDb s.1} ρ.matrix
  fixed : Inv3 (reg π p P T y t) t ρ.matrix
  reads : DSupp (Trial.PageD π L) ρ.matrix

/-- A book state under the ceiling `C` with `c` further physical calls and `s` signing paths. -/
structure ValidAt (C c : ℕ) (j : @Journal p.params) (l : Log) (mo : Cut.Memo) (s : ℕ)
    (ρ : SubState (A × Store p M)) : Prop where
  fits : letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo
  live : letI := p.params; ∃ L : List Trial.Call, Saved π p P T y f j L ∧
    RoomAt π p P T y f C c s L ρ ∧ State π p P T y f t j.batches L ρ

/-- The scalar book state: ceiling `2^72`, one physical call per remaining query. -/
abbrev Valid (j : @Journal p.params) (l : Log) (mo : Cut.Memo) (q s : ℕ)
    (ρ : SubState (A × Store p M)) : Prop :=
  ValidAt π p P T y f t (2^72) q j l mo s ρ

theorem Valid.fits {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {q s : ℕ}
    {ρ : SubState (A × Store p M)} (h : Valid π p P T y f t j l mo q s ρ) :
    letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo :=
  ValidAt.fits h

theorem Valid.live {j : @Journal p.params} {l : Log} {mo : Cut.Memo} {q s : ℕ}
    {ρ : SubState (A × Store p M)} (h : Valid π p P T y f t j l mo q s ρ) :
    letI := p.params; ∃ L : List Trial.Call, Saved π p P T y f j L ∧
      RoomFor π p P T y f q s L ρ ∧ State π p P T y f t j.batches L ρ :=
  ValidAt.live h

/-- **Laws of a shadow event** used by the book: monotone under filling missing rows,
blind to the hardwire and the marks, and invariant on the fixed trial registry. -/
structure Blind (E : Set (Store p M)) : Prop where
  up : ∀ {D D' : DbReg X Z} {W W' : Hw X Z} {a a' : Finset (@Joint.Coord p.params) × M},
    Qrom.Assembly.Deploy.Within D D' → (D, W, a) ∈ E → (D', W', a') ∈ E
  reg : ∀ {D D' : DbReg X Z} {W : Hw X Z} {a : Finset (@Joint.Coord p.params) × M},
    (letI := p.params; ∀ z ∉ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2,
      D.1 z = D'.1 z) →
    (letI := p.params; ∀ x ∉ SkeletonMixed.trialRates (material p P T) y, D.2.1 x = D'.2.1 x) →
    (letI := p.params; ∀ x ∉ SkeletonMixed.trialXis (material p P T) y π t.2.1,
      D.2.2 x = D'.2.2 x) →
    ((D, W, a) ∈ E ↔ (D', W, a) ∈ E)

section blind

variable {π p P T y t}

/-- A blind event ignores the hardwire and the marks. -/
theorem Blind.hw {E : Set (Store p M)} (h : Blind (M := M) π p P T y t E) {D : DbReg X Z}
    {W W' : Hw X Z} {a a' : Finset (@Joint.Coord p.params) × M} :
    (D, W, a) ∈ E ↔ (D, W', a') ∈ E :=
  ⟨h.up ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩,
    h.up ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩⟩

/-- A blind event depends on the databases only. -/
theorem Blind.db {E : Set (Store p M)} (h : Blind (M := M) π p P T y t E) {s s' : Store p M}
    (e : s'.1 = s.1) (hs : s' ∈ E) : s ∈ E := by
  obtain ⟨D, W, a⟩ := s
  obtain ⟨D', W', a'⟩ := s'
  change D' = D at e
  subst e
  exact h.up ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩ hs

end blind

/-- **Laws of a journal-indexed bank event**: each slice is `Blind`, more disclosed views give
a larger event and more journal pages a smaller one. -/
structure Laws (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) →
    Set (Store p M)) : Prop where
  blind : ∀ j d, Blind (M := M) π p P T y t (B j d)
  mono : ∀ j {d d'}, d ≤ d' → B j d ⊆ B j d'
  anti : ∀ {j j' : @Journal p.params} d, (letI := p.params; j.pages ⊆ j'.pages) → B j' d ⊆ B j d

/-- **The book account** over a bank event `B`, a forecast price, a verifier coefficient `v`, a
grade ceiling `C` and the physical room `room q` of `q` remaining queries. -/
noncomputable def accountWith
    (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (price : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ)
    (room : ℕ → ℕ) : Cut.Account (QReg.of (Store p M)) (@Journal p.params) :=
  letI := p.params
  { valid := fun j l mo q s ρ ↦ ValidAt π p P T y f t C (room q) j l mo s ρ
    bank := fun j s ρ ↦ Cut.predicted (B j) j.seen s ρ
    rate := fun j s ↦ Cut.forecast price j.seen s
    verify := v
    fixed := (2^42)⁻¹
    step := (2^60)⁻¹ }

/-- The scalar account. -/
noncomputable def account : Cut.Account (QReg.of (Store p M)) (@Journal p.params) :=
  letI := p.params
  accountWith π p P T y f t (bad π p P T y f t)
    (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) (2^12) (2^72) id

end leanSphincs.QuantumGame.Qrpm.Book
