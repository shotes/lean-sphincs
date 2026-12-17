module

public import Proof.Qrpm.Assembly.BookEntry
public import Proof.Qrpm.Assembly.BookAccount

@[expose] public section

/-!
# The entry state is a valid book state

`start_valid`: the entry state `Book.start` (the setup state cut by the static trial sector) is a
valid state of the book at the empty journal, empty log, empty memo, `6 q` queries for
`q ≤ 2^65` and `p.limit` signatures; `start_bank` its bank is zero.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open Qrom.Assembly.Trial (Supp DSupp)

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (m₀ : M)

/-- **The hardwired register at the entry is safe**, with the batch `none` installed. -/
theorem start_safe (hi : Function.Injective (@capAt p.params (material p P T) π y f)) :
    Supp {s : Store p M | Deploy.Safe π p P T y f [none] s} (start π p P T y f t m₀).matrix := by
  let _ := p.params
  refine (start_hw π p P T y f t m₀ hi).imp fun a h ↦ ?_
  show Deploy.SafeW π p P T y f [none] a.2.2.1
  rw [h.1]
  exact Deploy.safeW_initW π p P T y f hi

/-- **The entry state is a valid book state.** -/
theorem start_valid (hprep : Prepared π p P T y f t) {q : ℕ} (hq : q ≤ 2^65) :
    Valid π p P T y f t (@Journal.start p.params) [] (fun _ ↦ none) (6 * q) p.limit
      (start π p P T y f t m₀ (M := M)) := by
  let _ := p.params
  exact ⟨start_fits π p P T y t, [], start_saved π p P T y f,
    start_room π p P T y f t m₀ hprep.cap hq,
    ⟨start_safe π p P T y f t m₀ hprep.cap, start_total π p P T y f t m₀,
      start_fixed π p P T y f t m₀ hprep, start_reads π p P T y f t m₀⟩⟩

/-- **The bank of the entry state is zero.** -/
theorem start_bank (hprep : Prepared π p P T y f t) (s : ℕ) :
    (account (M := M) π p P T y f t).bank (A := U) (@Journal.start p.params) s
      (start π p P T y f t m₀) = 0 :=
  start_bank_zero π p P T y f t m₀ hprep _ _ _

end leanSphincs.QuantumGame.Qrpm.Book

end
