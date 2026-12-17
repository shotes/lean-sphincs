module

public import Proof.Qrpm.Multi.SectorGame
public import Proof.Qrpm.Multi.SectorAward

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths GraphRuntime.Staged Spec Private QuantumBridge Shared
  _root_.Quantum _root_.Quantum.Sponge
open Parallel.Qrpm (increment)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n B P q : ℕ} {π : Equiv.Perm (X × Z)}
  {p : Profile} {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → X}
  {f : JointKey} {t : SpongeKeys X Z} (us : Req → Mark M) (m₀ : Fin n → M)

/-- Both forecasts use the same clear projection, valuation and residual. The policy only
changes the number of future observations available in the continuation. -/
def Issues (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (w : @World p.params n)
    (t : SpongeKeys X Z) (P : ℕ) : Prop :=
  letI := p.params
  let F := startHwJ (mats p A (table w)) (ys w) π (fs w) t
  let R := gReg (mats p A (table w)) (ys w) π t
  let iss : IssueMap n (QReg.of (StoreJ p n M)) (CtxJ n) :=
    keyedIss (oracleₙ p m₀) w (issueAt π p A w us) (clearOffₙ π p A w R)
  BookRequest (P := P) iss (poolBookₙ π p A (table w) (ys w) (fs w) F t R P)
    (increment P) pooledCost (fun cap _ ↦ 0 < cap ()) ∧
  BookRequest (P := P) iss (sepBookₙ π p A (table w) (ys w) (fs w) F t R P)
    (increment P) separateCost (fun _ _ ↦ True)

theorem pays_of_issues {b : Multi.Adversary n P Parallel.Rpm} (hb : Capped b q B p.limit)
    (hA : Function.Injective A) (h₀ : 0 < n) (hn : n ≤ 2^40) (hw : P*q ≤ 2^151)
    (hu : UsableAll π p A T y f t) (he : enabledₙ π p A (worldOf p T y f))
    (hi : Issues us m₀ π p A (worldOf p T y f) t P) :
    Pays p us m₀ b π A T y f t (bankAmp P q (attempts p n B) (forecastPrice p n B) (fSign p) ^ 2) := by
  let _ := p.params
  unfold Issues at hi
  simp only [worldOf, table_assign, ys_assign, fs_assign] at hi
  exact sector_award us m₀ hb hA h₀ hn hw hu he
    (clearOffₙ π p A (worldOf p T y f) (regJ π p A T y t)) hi.1 hi.2

end leanSphincs.QuantumGame.Multi.Qrpm
