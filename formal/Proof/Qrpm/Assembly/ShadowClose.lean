module

public import Proof.Qrpm.Assembly.ShadowAggregate
public import Proof.Qrpm.Assembly.FixedSplitPrepared
public import Proof.Qrpm.Assembly.BookBackward

@[expose] public section

/-!
# Closing the QRPM shadow aggregation from the book

For the memory `M := Unit` (`m₀ := ()`), the signer marks keeping the memory and the
memory-keeping verifier marks (`keepMark`):

* `sectors_of_play`: the per-sector award bound of the book (the conclusion of `Book.play`) at
  every usable static sector gives the sector assumption `Sectors` (via
  `FixedSplit.sectorBound_of_reg` and `prunedWith_le_paid_add`);
* `pruned_of_play`: hence the root of the pruned game is at most the root of the event budget plus
  `24 q / 2^80` (`aggregate`);
* `pruned_of_rules`: the same from the `leaf` and `requestStep` rules of the book account in every
  usable world (`Book.play`), for `q ≤ 2^65`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge FixedSplit
  Security _root_.Quantum _root_.Quantum.Sponge DeployTrial
open scoped ENNReal Classical

variable (p : Profile) (b : Adversary Ports) {q : ℕ}

/-- The signer marks keeping the memory. -/
def keepUs : Req → Mark Unit := fun _ _ _ m _ ↦ m

/-- The verifier marks keeping the memory. -/
def keepUv : F → GraphKey.Mark Unit := fun _ ↦ keepMark

/-- **The per-sector award bound of the book**, the conclusion of `Book.play`, at every usable
static sector. -/
def PlayBound (q : ℕ) : Prop :=
  ∀ (π : Equiv.Perm (X × Z)) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
    (t : SpongeKeys X Z), Usable π p P T y f t →
    letI := p.params
    Cut.award id (oracle p ()) (world p T y f) (issue π p P T keepUs)
        (FixedSplit.clearOff Unit π p P y f (reg π p P T y t))
        (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ()) (user π p P T y b)
        (fun _ ↦ none) (Book.start π p P T y f t ()) ≤
      sectorPrice p q * Cut.wt (Book.start π p P T y f t ())

/-- **The sector assumption from the book.** -/
theorem sectors_of_play (hplay : PlayBound p b q) (π : Equiv.Perm (X × Z)) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) :
    Sectors π p P T y f keepUs keepUv () b q := by
  let _ := p.params
  refine sectorBound_of_reg π p P T y f keepUs keepUv () b
    (fun k k' h ↦ Usable π p P T y f (h, k, k')) (fun _ _ _ ha ↦ ha.1.ok)
    (fun _ _ _ ↦ sectorPrice p q) (residual π p P T y f keepUs keepUv () b)
    fun k k' h hu ↦ ?_
  refine (prunedWith_le_paid_add π p P T y f keepUs keepUv () b _ _).trans
    (add_le_add ?_ le_rfl)
  exact hplay π P T y f (h, k, k') hu

/-- **The QRPM pruned game from the book's per-sector bound.** -/
theorem pruned_of_play (hb : Bounded b q p.limit) (hplay : PlayBound p b q) :
    prunedWin p keepUs keepUv () b ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80 :=
  aggregate p keepUs keepUv () b hb fun π P T y f ↦ sectors_of_play p b hplay π P T y f

/-- **The QRPM pruned game from the rules of the book account** in every usable world. -/
theorem pruned_of_rules (hq : q ≤ 2^65) (hb : Bounded b q p.limit)
    (leaf : ∀ (π : Equiv.Perm (X × Z)) (P : Word) (T : Table) (y : @Round p.params → X)
      (f : JointKey) (t : SpongeKeys X Z), Usable π p P T y f t →
      ∀ (o : Output) h mo q s (ρ : SubState (U × Store p Unit)),
        (Book.account (M := Unit) π p P T y f t).valid h o.2 mo q s ρ →
        paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) () o ρ ^ (2⁻¹ : ℝ) ≤
          (Book.account (M := Unit) π p P T y f t).bound h q s ρ)
    (req : ∀ (π : Equiv.Perm (X × Z)) (P : Word) (T : Table) (y : @Round p.params → X)
      (f : JointKey) (t : SpongeKeys X Z), Usable π p P T y f t →
      letI := p.params
      Cut.IssueRule (oracle p ()) (world p T y f) (issue π p P T keepUs)
        (FixedSplit.clearOff Unit π p P y f (reg π p P T y t)) (Book.bookR π p P T y f t ())) :
    prunedWin p keepUs keepUv () b ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80 :=
  pruned_of_play p b hb fun π P T y f t hu ↦
    Book.play π p P T y f t () keepUs b hu.1 hq hb (leaf π P T y f t hu) (req π P T y f t hu)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

end
