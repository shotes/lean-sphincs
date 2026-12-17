module

public import Proof.Qrpm.Assembly.JudgePaid
public import Proof.Qrpm.Assembly.ShadowLedger

@[expose] public section

/-!
# The paid part of the QRPM judge against the book event

`paid_le_of`: at memory-keeping verifier marks, the paid part is bounded by
`reserve (mass B ρ) (6 ε · wt ρ) (wt ρ) 2¹² 2⁻⁴²` for an arbitrary terminal event `B` with upward
closed slices and the fresh bound `ε` below `N + 1` entries, from grade at most `t`,
`t + 3 · 920 ≤ N`, if the judge's leaves are held against `B ∪ contactJ`.
`paid_le`: the instance at the book event `Book.bad π p P T y f t j d`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
  _root_.Quantum.QuantumRuntime Qrom.Assembly.JudgeLeaf FixedSplit
open scoped Classical ENNReal Kronecker ComplexOrder

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (m₀ : M)

/-- **The paid part against an arbitrary terminal event.** -/
theorem paid_le_of (B : Set (Store p M)) (hup : ∀ W m, UpClosed (slice B W m)) {N t : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (htN : t + 3 * 920 ≤ N) (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (I : Store p M → Prop) (o : Output)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (B ∪ contactJ (M := M) π p P T y f) Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix) :
    letI := p.params
    paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass B ρ) (6 * ε * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12) ((2 ^ 42)⁻¹) :=
  judge_credit π p P T y f m₀ o B (contactJ (M := M) π p P T y f) hup hεtop hε htN Inv I hx ρ hs
    hg

/-- **The paid part against the book event.** -/
theorem paid_le (hπ : PermGood π 18) (t : SpongeKeys X Z) (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params))
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop) (I : Store p M → Prop)
    (o : Output)
    (hx : letI := p.params
      Held (T := recSpec (@Paths.Joint.Coord p.params) M)
        (LeafGoodD (Book.bad (M := M) π p P T y f t j d ∪ contactJ (M := M) π p P T y f)
          Inv I Won 920 920 920)
        (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [])
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ (Inv s.2 ∧ I s)}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic (2 ^ 72)) ρ.matrix) :
    letI := p.params
    paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
      Cut.reserve (Cut.mass (Book.bad (M := M) π p P T y f t j d) ρ)
        (6 * Event.qrpmRate (2 ^ 79 + (2 ^ 79 - 1)) d * Cut.wt ρ) (Cut.wt ρ) (2 ^ 12)
        ((2 ^ 42)⁻¹) :=
  paid_le_shadow π p P T y f m₀ hπ Inv I o hx ρ hs hg

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
