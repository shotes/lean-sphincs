module

public import Proof.Quantum.Choice.Basic
public import Proof.Quantum.Games.Public

@[expose] public section

/-!
# Coherent choice for the public QRPM and QROM games

The dummy of each port is `|x₀⟩ ⊗ |+⟩` (`Quantum.Routing.plus`): a fixed query input and the
uniform superposition of responses, which every XOR/translation oracle fixes. Setting it up makes
no call, in particular no classical call at `x₀`.

* QRPM: the choice register is a direction bit next to the shared `S × S` register
  (`rpmChoiceReg`, split by `Equiv.boolProdEquivSum`); `false` selects `π`, `true` selects `π⁻¹`.
* QROM: the choice register is the typed sum of the digest and expansion registers
  (`romChoiceReg`), whose summands have different widths.

`rpmChoiceWin_eq` and `romChoiceAt_eq` identify the coherent-choice winning masses with the
public direct games at the compiled adversary, which by `bounded_compile` makes at most `2 q`
direct calls.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Choice

open _root_.Quantum _root_.Quantum.Routing _root_.Quantum.Qrom Spec QuantumBridge

/-! ## QRPM -/

section rpm

variable {S : Type} [Fintype S] [DecidableEq S]

/-- `|x₀⟩ ⊗ |+⟩` on both ports of a permutation oracle. -/
noncomputable def rpmDummies (x0 : S) : Dummies (rpmReg S) where
  d
    | false => plus x0
    | true => plus x0
  norm := by
    have : Nonempty S := ⟨x0⟩
    rintro (_ | _)
    exacts [plus_norm x0, plus_norm x0]

theorem rpmDummies_fixed [AddCommGroup S] (x0 : S) (π : Equiv.Perm S) :
    (rpmDummies x0).Fixed (rpmAct π) := by
  rintro (_ | _) t
  exacts [plus_oracleEquiv x0 π t, plus_oracleEquiv x0 π.symm t]

end rpm

/-- The coherent-choice QRPM game is the public game at the compiled adversary. -/
theorem rpmChoiceWin_eq (p : Profile) (a : Adversary (fun _ : Unit ↦ rpmChoiceReg (X × Z))) :
    rpmChoiceWin p a = rpmWin p ((compiler (rpmSplit _) (rpmDummies 0)).compile a) := by
  simp only [rpmChoiceWin, rpmWin, rpmAction,
    win_compile _ _ (rpmDummies_fixed (0 : X × Z) _)]

/-! ## QROM -/

section rom

variable {D : Type} [Fintype D] [DecidableEq D]

/-- `|x₀⟩ ⊗ |+⟩` on the digest and on the expansion port. -/
noncomputable def romDummies (x0 : D) : Dummies (romReg D) where
  d
    | false => plus x0
    | true => plus x0
  norm := by
    rintro (_ | _)
    exacts [plus_norm x0, plus_norm x0]

theorem romDummies_fixed (x0 : D) (H : D → DigestResponse) (Xp : D → ExpansionResponse) :
    (romDummies x0).Fixed (romAct H Xp) := by
  rintro (_ | _) t
  exacts [plus_oracleEquiv x0 H t, plus_oracleEquiv x0 Xp t]

/-- The coherent-choice QROM game is the public game at the compiled adversary, for any dummy
input `x0`. -/
theorem romChoiceAt_eq (enc : Bytes → D) (x0 : D) (p : Profile)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg D)) :
    romChoiceAt enc p a = romAt enc p ((compiler (romSplit D) (romDummies x0)).compile a) := by
  simp only [romChoiceAt, romAt, win_compile _ _ (romDummies_fixed x0 _ _)]

end rom

theorem romChoiceWin_eq (x0 : Address) (p : Profile)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) :
    romChoiceWin p a = romWin p ((compiler (romSplit Address) (romDummies x0)).compile a) :=
  romChoiceAt_eq address x0 p a

end leanSphincs.QuantumGame.Choice
