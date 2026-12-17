module

public import Proof.Qrpm.Assembly.BookAccess
public import Proof.Qrpm.Assembly.BookMove
public import Proof.Qrpm.Parallel.ShortEvent
public import Proof.Qrpm.Parallel.Reserve

@[expose] public section

/-!
# The parallel book account

The book account `Book.accountWith` instantiated at the short ledger event `bad7`, the forecast
price `Book.price6` of §5.4, the grade ceiling `2^155`, an arbitrary verifier coefficient `v` and an
arbitrary physical room `room`. The induction on the remaining source rounds chooses `v` and
`room`; the request rules hold for all of them.

* `laws_bad7`: `bad7` satisfies the laws of a bank event (`Book.Laws`).
* `account6`, `bookR6`: the account, and the same over the register of the comparison runtime.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm Paths Core Spec Private StaticWave QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
open GraphRuntime.Staged.Pruning (Store)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)

/-- The grade ceiling of the parallel book. -/
abbrev ceiling : ℕ := 2^155

/-- **`bad7` satisfies the laws of a bank event**: upward closure under filling rows and
blindness to the hardwire and marks, invariance on the fixed registry, inflation in the
disclosure and shrinking with more journal pages. -/
theorem laws_bad7 : Book.Laws (M := M) π p P T y t (bad7 (M := M) π p P T y f t) where
  blind _ _ :=
    { up := fun h hd ↦ letI := p.params
        KeyBad7.mono (Event.extendsAll_union _ h.1 h.2.1 h.2.2) hd
      reg := fun h1 h2 h3 ↦ mem_bad7_congr_reg h1 h2 h3 }
  mono _ _ _ h := bad7_mono h
  anti _ h := bad7_anti_pages h

/-- **The parallel book account** at verifier coefficient `v` and physical room `room`. -/
noncomputable def account6 (v : ℝ≥0∞) (room : ℕ → ℕ) :
    Cut.Account (QReg.of (Store p M)) (@Journal p.params) :=
  letI := p.params
  Book.accountWith π p P T y f t (bad7 (M := M) π p P T y f t) Book.price6 v ceiling room

/-- `account6` over the register of the comparison runtime `(GraphRuntime.Staged.Pruning.oracle p m₀).D`. -/
noncomputable def bookR6 (v : ℝ≥0∞) (room : ℕ → ℕ) (m₀ : M) :
    Cut.Account (GraphRuntime.Staged.Pruning.oracle (M := M) p m₀).D (@Journal p.params) :=
  letI := p.params
  Book.bookRWith π p P T y f t (bad7 (M := M) π p P T y f t) Book.price6 v ceiling room m₀

end leanSphincs.QuantumGame.Parallel.Qrpm
