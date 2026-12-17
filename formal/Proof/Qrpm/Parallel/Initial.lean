module

public import Proof.Qrpm.Assembly.BookAccess
public import Proof.Qrpm.Assembly.BookEntryValid
public import Proof.Qrpm.Parallel.Account
public import Proof.Qrpm.Parallel.Instances
public import Proof.Qrpm.Parallel.Layer
public import Proof.Qrpm.Parallel.ShortEvent

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Paths Core Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial Parallel.Qrpm
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile}
  {P : Word} {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  (m₀ : M) {A : QReg} {N q : ℕ}

/-- The frozen static register costs no live room. The entry sector has zero short bank
because the short event is contained in the full event at the certified frozen grade. -/
theorem start_bank6 (hp : Prepared π p P T y f t) (j : @Journal p.params)
    (d : Multiset (@ForsPrice.View p.params)) (s : ℕ) :
    Cut.predicted (bad7 π p P T y f t j) d s (start π p P T y f t m₀) = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [← start_bank_zero π p P T y f t m₀ hp j d s]
  exact avg_mono fun _ ↦ Cut.mass_subset _ _ (bad7_subset_bad dbGrade_startHw_le)

/-- Transfer the entry invariant, using only the zero-work scalar instance. -/
theorem start_valid6 (hp : Prepared π p P T y f t) (hw : N*q ≤ 2^151) :
    ValidAt π p P T y f t ceiling (6*N*q) (@Journal.start p.params) [] (fun _ ↦ none)
      p.limit (start π p P T y f t m₀) := by
  obtain ⟨fit,L,saved,room,st⟩ := start_valid π p P T y f t m₀ hp (Nat.zero_le _)
  refine ⟨fit,L,saved,room.mono ?_,st⟩
  rw [mul_assoc 6 N, ceiling]
  omega

/-- The scalar expansion pays `6N` units of physical room. No such expansion is
used to estimate the change in the bank. -/
theorem valid_macro6 (i : Fin N → Bool) (E : QReg)
    (e : A ≃ Parallel.reg N Parallel.Rpm i × E) {j : @Journal p.params} {l : Log}
    {mo : Cut.Memo} {s : ℕ} (ρ : SubState (A × Store p M))
    (hv : ValidAt π p P T y f t ceiling (q+6*N) j l mo s ρ) :
    ValidAt π p P T y f t ceiling q j l mo s (A := QReg.of (Parallel.reg N Parallel.Rpm i × E))
      (Cut.flow id (oracle p m₀) (Cut.compiledMacro id (simCompiler π) i E e) ρ ()) := by
  have hs := Cut.compiledMacro_charge_signing id (simCompiler π) i E e
  exact hv.step (keepsD_flow p m₀ _ hs ρ) fun _ hg ↦
    graded_flow p m₀ π P T y f _ hs (Cut.sim_macro_charge_direct π i E e) ρ hg

end leanSphincs.QuantumGame.Qrpm.Book
