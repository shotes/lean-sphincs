module

public import Proof.Qrpm.Assembly.ShadowClose
public import Proof.Qrpm.Parallel.Ledger
public import Proof.Qrpm.Parallel.SparseDef

@[expose] public section

/-!
# Static sectors with sparse lines

The scalar `ShadowAggregate` pays every world that is not `Usable` at full mass and assumes the
sector bound on the remaining trial projections `t = (h, k, k')`. Here the sector assumption is
only needed when moreover the permutation has sparse lines (`SparseLines`). The price `G` of a
sector is a parameter; at width `P` and depth `q` the Book play gives `bookPrice p P q`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge DeployTrial
open scoped ENNReal Classical

/-- The pointwise Book price of a sector, the square of the ledger row `bookRow`,
`(6 q √P √(6 (u + priceBound p + 2^-168)) + 2^-33)^2`. -/
noncomputable def bookPrice (p : Profile) (P q : ℕ) : ℝ≥0∞ := bookRow p P q ^ 2

section sector

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (Pw : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : QuantumGame.Adversary Ports)

/-- A usable trial projection of a permutation with sparse lines. -/
def SplitUsable (t : SpongeKeys X Z) : Prop :=
  Usable π p Pw T y f t ∧ _root_.Quantum.Sponge.Short.SparseLines π

/-- The full mass of the projections that are not `SplitUsable`, and the static surcharge. -/
noncomputable def splitExceptional : ℝ≥0∞ :=
  avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
    flag (¬SplitUsable π p Pw T y f (h,k,k'))) + 2^55 * (limit p * ((2 : ℝ≥0∞)^160)⁻¹)

/-- **The sector assumption** at price `G`, only on `SplitUsable` projections. The objective
includes the contact residual, not its square root. -/
def SplitSectors (G : ℝ≥0∞) : Prop :=
  SectorBound π p Pw T y f us uv m₀ b (pubA p Pw T) (pubD p Pw T y)
    (fun k k' h ↦ SplitUsable π p Pw T y f (h,k,k')) (fun _ _ _ ↦ G)
    (residual π p Pw T y f us uv m₀ b)

/-- The sector mass, the exceptional mass and the clean contact residual. -/
theorem split_paid {G : ℝ≥0∞} (h : SplitSectors π p Pw T y f us uv m₀ b G) :
    prunedAt π p Pw T y f us uv m₀ b ≤ G + splitExceptional π p Pw T y f +
      residual π p Pw T y f us uv m₀ b (clear π p Pw y f M) (entry π p Pw T y f m₀) := by
  let _ := p.params
  refine (prunedAt_le_static π p Pw T y f us uv m₀ b
    (fun k k' h ↦ SplitUsable π p Pw T y f (h,k,k')) (fun _ _ _ ha ↦ ha.1.1.ok)
    (fun _ _ _ ↦ G)
    (residual π p Pw T y f us uv m₀ b)
    (fun B G hp hg ρ hρ ↦ (residual_split_reg π p Pw T y f us uv m₀ b B hp G hg ρ hρ).symm.le)
    (fun B ↦ residual_thin π p Pw T y f us uv m₀ b (Clean π p Pw y f B) _)
    h).trans_eq ?_
  simp only [avg_add, avg_const, splitExceptional]
  rw [add_comm _ G, add_assoc G]

end sector

variable (p : Profile) (b : QuantumGame.Adversary Ports)

/-- **The per-sector award bound of the book at price `G`**, the conclusion of the Book play, at
every `SplitUsable` static sector, for the memory-keeping marks. -/
def SplitPlay (G : ℝ≥0∞) : Prop :=
  ∀ (π : Equiv.Perm (X × Z)) (Pw : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
    (t : SpongeKeys X Z), SplitUsable π p Pw T y f t →
    letI := p.params
    Cut.award id (Pruning.oracle p ()) (world p T y f) (issue π p Pw T keepUs)
        (FixedSplit.clearOff Unit π p Pw y f (DeployTrial.reg π p Pw T y t))
        (paid π p Pw T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ()) (user π p Pw T y b)
        (fun _ ↦ none) (Book.start π p Pw T y f t ()) ≤
      G * Cut.wt (Book.start π p Pw T y f t ())

/-- **The sector assumption from the book.** -/
theorem splitSectors_of_play {G : ℝ≥0∞} (hplay : SplitPlay p b G) (π : Equiv.Perm (X × Z))
    (Pw : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) :
    SplitSectors π p Pw T y f keepUs keepUv () b G := by
  let _ := p.params
  refine sectorBound_of_reg π p Pw T y f keepUs keepUv () b
    (fun k k' h ↦ SplitUsable π p Pw T y f (h, k, k')) (fun _ _ _ ha ↦ ha.1.1.ok)
    (fun _ _ _ ↦ G) (residual π p Pw T y f keepUs keepUv () b)
    fun k k' h hu ↦ ?_
  refine (prunedWith_le_paid_add π p Pw T y f keepUs keepUv () b _ _).trans
    (add_le_add ?_ le_rfl)
  exact hplay π Pw T y f (h, k, k') hu

end leanSphincs.QuantumGame.Parallel.Qrpm
