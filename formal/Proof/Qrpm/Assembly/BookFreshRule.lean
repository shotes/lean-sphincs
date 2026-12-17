module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

/-!
# The fresh-request rule of the book

`FreshRule`: on a prepared world, a fresh request (`mo m = none`) of a valid book whose window of
`w` is fresh in the projected substate `ρ` stays within the bound, provided its continuation does
with the memo updated at `m`. It is the hypothesis of `Book.issue_rule` for fresh requests.
-/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M)
  (B : @Journal p.params → Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
  (price : Multiset (@Security.ForsPrice.View p.params) → ℝ≥0∞) (v : ℝ≥0∞) (C : ℕ) (room : ℕ → ℕ)

/-- **The fresh-request rule** of `accountWith B price v C room`: the request of a fresh message
`m` with word `w`, on a substate
`ρ` (in use: projected by the clear family) with the book state, room for one more signature and
the window of `w` fresh, stays within the bound of the remaining budget. -/
def FreshRuleWith : Prop :=
  Prepared π p P T y f t →
  ∀ {A E : QReg} (m : Req) (e : A ≃ U × E) (w : Word)
    (F : Resp → SubState (QReg.of (U × E) × Store p M) → ℝ≥0∞), (∀ r, Cut.Payoff (F r)) →
    ∀ (j : @Journal p.params) (l : Log) (mo : Cut.Memo) (q s : ℕ) (L : List Trial.Call)
      (ρ : SubState (A × Store p M)), mo m = none →
    (∀ r (j' : @Journal p.params) (σ : SubState (QReg.of (U × E) × Store p M)),
      ValidAt π p P T y f t C (room q) j' (l ++ [(m,r)]) (Function.update mo m (some w)) s σ →
        F r σ ^ (2⁻¹ : ℝ) ≤ (accountWith (M := M) π p P T y f t B price v C room).bound j' q s σ) →
    (letI := p.params; Journal.Fits (valid π p P T y t) (reply p P T y) j l mo) →
    Saved π p P T y f j L →
    (letI := p.params; State π p P T y f t j.batches L ρ) →
    RoomAt π p P T y f C (room q) (s+1) L ρ →
    QuerySupportedOn Prod.snd
      (Trial.FreshAll (S := @Joint.Coord p.params) (M := M)
        (letI := p.params; Trial.cells (Trial.dinp p P T y f m) (window id (base w) (limit p))))
      ρ.matrix →
    (∑' r, F r ((Cut.request (oracle p m₀) (world p T y f) (Pruning.issue π p P T us) m E e w).post
      ρ r)) ^ (2⁻¹ : ℝ) ≤ (accountWith (M := M) π p P T y f t B price v C room).bound j q (s+1) ρ

/-- **The fresh-request rule** of the scalar account. -/
def FreshRule : Prop :=
  letI := p.params
  FreshRuleWith π p P T y f t us m₀ (bad π p P T y f t)
    (fun d ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d) (2^12) (2^72) id

end leanSphincs.QuantumGame.Qrpm.Book
