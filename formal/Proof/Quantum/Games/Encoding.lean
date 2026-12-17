module

public import Proof.Quantum.Compat.Security

/-!
# Finite addresses for the random-function proofs

The public game allows any finite input register with an encoding injective on inputs of at most
842 bytes. These observations specialize it to a length field and a fixed-width byte array.
-/

@[expose] public section

namespace leanSphincs.QuantumBridge

/-- Finite address register for static sampling. The input is unchanged by an oracle call.
Its group structure is not the XOR action on the separate answer register. -/
abbrev Address := ZMod 843 × (Fin 842 → ZMod 256)

/-- Separate length and zero-padded byte fields. The table is read here only on short inputs. -/
def address (s : List UInt8) : Address :=
  (s.length, fun i ↦ ((s.getD i 0).toNat : ZMod 256))

theorem address_inj {a b : List UInt8} (ha : a.length ≤ 842) (hb : b.length ≤ 842)
    (h : address a = address b) : a = b := by
  have hl := congrArg (fun u : Address ↦ u.1.val) h
  simp only [address, ZMod.val_natCast, Nat.mod_eq_of_lt (show a.length < 843 by omega),
    Nat.mod_eq_of_lt (show b.length < 843 by omega)] at hl
  refine List.ext_getElem hl fun i hi hi' ↦ ?_
  have he := congrArg (fun u : Address ↦ (u.2 ⟨i, by omega⟩).val) h
  simp only [address, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some, ZMod.val_natCast,
    Nat.mod_eq_of_lt (show a[i].toNat < 256 from UInt8.toNat_lt _),
    Nat.mod_eq_of_lt (show b[i].toNat < 256 from UInt8.toNat_lt _)] at he
  exact UInt8.toNat_inj.mp he

end leanSphincs.QuantumBridge

namespace leanSphincs.QuantumGame

open QuantumBridge Spec
open scoped ENNReal

noncomputable def romWin (p : Profile) (a : Adversary (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romWinWithin (p : Profile) (q s : ℕ) (a : Adversary (romReg Address)) : ℝ≥0∞ :=
  romAtWithin address p q s a

namespace Choice

/-- The finite-address QROM game with coherently chosen port. -/
noncomputable def romChoiceWin (p : Profile) (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) :
    ℝ≥0∞ :=
  romChoiceAt address p a

noncomputable def romChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary (fun _ : Unit ↦ romChoiceReg Address)) : ℝ≥0∞ :=
  romChoiceAtWithin address p q s a

end Choice

namespace Parallel

variable {P : ℕ}

noncomputable def romWin (p : Profile) (a : Adversary P (romReg Address)) : ℝ≥0∞ :=
  romAt address p a

noncomputable def romChoiceWin (p : Profile) (a : Adversary P (choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAt address p a

noncomputable def romWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P (romReg Address)) : ℝ≥0∞ :=
  romAtWithin address p q s a

noncomputable def romChoiceWinWithin (p : Profile) (q s : ℕ)
    (a : Adversary P (choiceReg Address)) : ℝ≥0∞ :=
  romChoiceAtWithin address p q s a

end Parallel

end leanSphincs.QuantumGame
