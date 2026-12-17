module

public import Proof.Qrpm.Parallel.Initial
public import Proof.Qrpm.Parallel.Issue
public import Proof.Qrpm.Parallel.Leaf
public import Proof.Qrpm.Parallel.Sector

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open QuantumGame.Qrpm Paths Core GraphLabels Load Spec Private Stopped StaticWave
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (N : ℕ)

/-- A grouped exposure is assessed at each reachable book state. It does not compare
an arbitrary scalar adversary with a parallel one. -/
def CompiledBank : Prop :=
  letI := p.params
  ∀ {A : QReg} (i : Fin N → Bool) (E : QReg) (e : A ≃ Parallel.reg N Rpm i × E)
    (j : Journal) (s : ℕ) (ρ : SubState (A × Store p Unit)) (n : ℕ),
    n + 6*N ≤ ceiling → Trial.Graded π p (material p P T) y f n ρ →
    let σ := Cut.flow id (Pruning.oracle p ()) (Cut.compiledMacro id (simCompiler π) i E e) ρ ()
    Cut.predicted (Short.bad7 π p P T y f t j) j.seen s σ ^ (2⁻¹ : ℝ) ≤
      Cut.predicted (Short.bad7 π p P T y f t j) j.seen s ρ ^ (2⁻¹ : ℝ) +
        increment N * (Cut.forecast Book.price6 j.seen s * Cut.wt ρ) ^ (2⁻¹ : ℝ)

theorem rules (hu : SplitUsable π p P T y f t) (h : CompiledBank π p P T y f t N) :
    letI := p.params
    Cut.BlockRules id (Pruning.oracle p ()) (world p T y f) (Pruning.issue π p P T keepUs)
      (FixedSplit.clearOff Unit π p P y f (DeployTrial.reg π p P T y t))
      (bookR6 π p P T y f t (2^12) id ())
      (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ())
      (simCompiler π) N (6*N) (increment N) := by
  let _ := p.params
  refine ⟨paid_payoff π p P T y f _ (), ?_, ?_, ?_, ?_⟩
  · intro o j mo k s ρ hv
    exact Book.leaf6 π p P T y f t () hu.1.1 hu.2 hu.1.2
      (v := 2^12 + k * increment N) le_self_add (fun q ↦ 6*N*k + q) o j mo 0 s ρ hv
  · intro A o j l mo q s ρ hv
    change Book.ValidAt π p P T y f t ceiling q j l mo s ρ at hv
    exact ⟨fun b ↦ Book.valid_primAt o hv b,
      Cut.predicted_frame (Short.bad7 π p P T y f t j) j.seen s ρ o⟩
  · intro A i E e j l mo q s ρ hv
    change Book.ValidAt π p P T y f t ceiling (q+6*N) j l mo s ρ at hv
    refine ⟨Book.valid_macro6 () i E e ρ hv, ?_⟩
    obtain ⟨_, _, ⟨_, n, hn, hg⟩, _⟩ := hv.live
    exact h i E e j s ρ n (by omega) hg
  · intro k
    apply Cut.IssueRule.issueAt_room
    exact issue_rule7 π p P T y f t keepUs () (2^12 + k * increment N) (fun q ↦ 6*N*k + q)
      hu.1.1 hu.2

/-- A prepared sector pays the book row once against its actual subnormalised weight. -/
theorem sector_award (hu : SplitUsable π p P T y f t) (h : CompiledBank π p P T y f t N)
    {a : Adversary N Rpm} {q : ℕ} (hw : N*q ≤ 2^151) (ha : Bounded a q p.limit) :
    letI := p.params
    Cut.award id (Pruning.oracle p ()) (world p T y f) (Pruning.issue π p P T keepUs)
      (FixedSplit.clearOff Unit π p P y f (DeployTrial.reg π p P T y t))
      (paid π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark Unit)) ())
      (user π p P T y (serial N a)) (fun _ ↦ none) (Book.start π p P T y f t ()) ≤
        bookPrice p N q * Cut.wt (Book.start π p P T y f t ()) := by
  let _ := p.params
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  refine Cut.sim_serial_award π (rules π p P T y f t N hu h) ha pk Journal.start
    (fun _ ↦ none) (Book.start π p P T y f t ()) (Book.start_valid6 () hu.1.1 hw)
    (e := bookRow p N q) ?_
  erw [Cut.Account.shift_bound_zero (A := U)]
  exact (Cut.reserve_mono (Book.start_bank6 () hu.1.1 Journal.start 0 p.limit).le
    le_rfl le_rfl le_rfl le_rfl).trans (Book.initial6 p N q _)

end leanSphincs.QuantumGame.Parallel.Qrpm
