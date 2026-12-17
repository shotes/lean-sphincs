module

public import Proof.Qrpm.Assembly.BookAccess
public import Proof.Qrpm.Assembly.BookEntryValid
public import Proof.Qrpm.Assembly.ShadowPrice
public import Proof.Qrpm.Assembly.JudgePaid
public import Proof.Qrpm.Assembly.PrunedBound
public import Proof.Qrpm.Assembly.FixedSplitQrpm

@[expose] public section

/-!
# The backward bound of the QRPM book

`play`: in a prepared world, for a bounded adversary with `q ≤ 2^65`, the award of the paid
effect at the clean clears of the trial registry, from the entry state `Book.start`, is at most
`((budget p q).fresh + 2^-33)^2` times its weight, given the `leaf` and `requestStep` rules of the
book account (`Cut.table_bound`, with `prim_rule`, `oracle_rule`, `start_valid`, `start_bank` and
`Room.initial_room_reserve`).
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Book

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)
  (us : Req → Mark M) (b : Adversary Ports)

/-- `account` over the register `(oracle p m₀).D` of the runtime (the same carrier as
`Store p M`), as `Cut.IssueRule` and `Cut.AwardRules` require. -/
noncomputable def bookR : Cut.Account (oracle (M := M) p m₀).D (@Journal p.params) where
  valid h l mo q s ρ := (account (M := M) π p P T y f t).valid h l mo q s ρ
  bank h s ρ := (account (M := M) π p P T y f t).bank h s ρ
  rate := (account (M := M) π p P T y f t).rate
  verify := (account (M := M) π p P T y f t).verify
  fixed := (account (M := M) π p P T y f t).fixed
  step := (account (M := M) π p P T y f t).step

/-- The initial bound of the book is the initial QRPM reserve. -/
theorem start_bound (hprep : Prepared π p P T y f t) (q : ℕ) :
    (account (M := M) π p P T y f t).bound (A := U) (@Journal.start p.params) (6 * q) p.limit
      (start π p P T y f t m₀) ≤
      ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹) * Cut.wt (start π p P T y f t m₀) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  unfold Cut.Account.bound
  rw [start_bank π p P T y f t m₀ hprep]
  have h := Room.initial_room_reserve p q (Cut.wt (start π p P T y f t m₀ (M := M)))
  push_cast
  exact h

/-- **The backward bound of the book** from the `leaf` and `requestStep` rules. -/
theorem play (hprep : Prepared π p P T y f t) {q : ℕ} (hq : q ≤ 2^65)
    (hb : Bounded b q p.limit)
    (leaf : ∀ (o : Output) h mo q s (ρ : SubState (U × Store p M)),
      (account (M := M) π p P T y f t).valid h o.2 mo q s ρ →
      paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀ o ρ ^ (2⁻¹ : ℝ) ≤
        (account (M := M) π p P T y f t).bound h q s ρ)
    (req : letI := p.params; Cut.IssueRule (oracle p m₀) (world p T y f) (issue π p P T us)
      (FixedSplit.clearOff M π p P y f (reg π p P T y t)) (bookR π p P T y f t m₀)) :
    letI := p.params
    Cut.award id (oracle p m₀) (world p T y f) (issue π p P T us)
        (FixedSplit.clearOff M π p P y f (reg π p P T y t))
        (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀) (user π p P T y b)
        (fun _ ↦ none) (start π p P T y f t m₀) ≤
      ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹) ^ 2 * Cut.wt (start π p P T y f t m₀) := by
  let _ := p.params
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  have hb' := bounded_simulate π hb pk
  have rules : letI := p.params; Cut.AwardRules id (oracle p m₀) (world p T y f)
      (issue π p P T us) (FixedSplit.clearOff M π p P y f (reg π p P T y t))
      (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) m₀)
      (bookR π p P T y f t m₀) := by
    refine ⟨paid_payoff π p P T y f _ m₀, ?_, ?_, ?_, req⟩
    · intro o h mo q s ρ hv
      unfold Cut.Account.bound
      unfold bookR at hv ⊢
      dsimp only at hv ⊢
      have := leaf o h mo q s ρ hv
      unfold Cut.Account.bound at this
      exact this
    · intro A o h l mo q s ρ hv
      unfold bookR at hv ⊢
      dsimp only at hv ⊢
      exact prim_rule π p P T y f t (∅, m₀) o h l mo q s ρ hv
    · intro A i E e h l mo q s ρ hq hv
      unfold bookR at hv ⊢
      dsimp only at hv ⊢
      exact oracle_rule π p P T y f t (∅, m₀) hprep id i E e h l mo q s ρ hq hv
  have hv : (bookR π p P T y f t m₀).valid (A := U) (@Journal.start p.params) [] (fun _ ↦ none)
      (6 * q) p.limit (start π p P T y f t m₀) := by
    unfold bookR
    dsimp only
    exact start_valid π p P T y f t m₀ hprep hq
  have hc : (bookR π p P T y f t m₀).bound (A := U) (@Journal.start p.params) (6 * q) p.limit
      (start π p P T y f t m₀) ≤
      ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹) * Cut.wt (start π p P T y f t m₀) ^ (2⁻¹ : ℝ) := by
    have := start_bound π p P T y f t m₀ hprep q
    unfold Cut.Account.bound at this ⊢
    unfold bookR
    dsimp only
    exact this
  have h := Cut.table_bound rules ((simCompiler π).compile b pk) hb'.1 hb'.2
    (@Journal.start p.params) [] (fun _ ↦ none) (start π p P T y f t m₀)
    hv hc
  unfold user
  rw [logged_eq]
  exact h

end leanSphincs.QuantumGame.Qrpm.Book
