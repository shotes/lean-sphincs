module

public import Proof.Quantum.Fibers.Digest
public import Proof.Quantum.Compat.Oracles

@[expose] public section

/-!
# The FORS view of a 1088-bit Keccak-256 rate

In the permutation model a digest call ends with the rate part of the state, `1088` bits
(`Rate = Fin 1088 → ZMod 2`, the sponge's `KeccakRate`); the output is its first `256` bits
(`rateOutput`, the sponge's `keccakOut` read as a little-endian bit vector: output bit `i` is rate
bit `i`). Every full 256-bit output has `2^832` rates (`card_rateOutput_fiber`), so every view has
`2^(1088 - (h + k a))` rates (`card_rateView_fiber`), `2^888` for both keys (`h + k a = 200`), and
every kept view as many landed rates (`card_landed_rateKept_fiber`). The fixed word, the first `n = 20`
output bytes, has `2^(1088 - 160) = 2^928` rates (`card_rateWord_fiber_eq_two_pow_928`).
-/

open Finset

namespace leanSphincs.Quantum.Fibers

variable [Params]

open Concrete Lifetime

open QuantumBridge (bitsEquiv)

/-! ## The rate and the output -/

/-- The rate part of a Keccak-256 state. -/
abbrev Rate := Fin 1088 → ZMod 2

/-- The output of a rate: its first `256` bits. -/
def rateBits (x : Rate) : Fin 256 → ZMod 2 := fun i => x (Fin.castAdd 832 i)

/-- The output of a rate as a bit vector: output bit `i` is rate bit `i`. -/
def rateOutput (x : Rate) : HashOutput := (bitsEquiv 256).symm (rateBits x)

/-- A rate is its output and its last `832` bits. -/
def rateEquiv : Rate ≃ HashOutput × (Fin 832 → ZMod 2) :=
  (Fin.appendEquiv (α := ZMod 2) 256 832).symm.trans ((bitsEquiv 256).symm.prodCongr (Equiv.refl _))

theorem rateEquiv_fst (x : Rate) : (rateEquiv x).1 = rateOutput x := rfl

theorem card_rate : Fintype.card Rate = 2 ^ 1088 := by
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Every output has `2^832` rates. -/
theorem card_rateOutput_fiber (y : HashOutput) :
    #(univ.filter fun x : Rate => rateOutput x = y) = 2 ^ 832 := by
  rw [show (2 : Nat) ^ 832 = Fintype.card (Fin 832 → ZMod 2) by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin],
    ← card_filter_fst_eq (B := Fin 832 → ZMod 2) y]
  exact card_equiv rateEquiv fun x => by
    simp only [mem_filter, mem_univ, true_and, rateEquiv_fst]

/-! ## The view of a rate -/

def rateView (x : Rate) : FullDigestView := outputView (rateOutput x)

def rateKept (x : Rate) : KeptDigestView := outputKept (rateOutput x)

/-- Rates whose output satisfies `P`: `2^832` per output. -/
theorem card_rate_comp (P : HashOutput → Prop) [DecidablePred P] :
    #(univ.filter fun x : Rate => P (rateOutput x)) = 2 ^ 832 * #(univ.filter P) :=
  card_filter_comp rateOutput _ card_rateOutput_fiber P

/-- **Every view has `2^(1088 - (h + k a))` rates.** -/
theorem card_rateView_fiber (v : FullDigestView) :
    #(univ.filter fun x : Rate => rateView x = v) = 2 ^ (1088 - viewBits) := by
  have hle := viewBits_le
  unfold hashOutputBits at hle
  have h := card_rate_comp (fun y => outputView y = v)
  rw [card_outputView_fiber, ← pow_add] at h
  refine h.trans ?_
  unfold hashOutputBits
  exact congrArg (2 ^ ·) (by omega)

/-- **Every kept view has `2^(1088 - (h + k a))` landed rates.** -/
theorem card_landed_rateKept_fiber (w : KeptDigestView) :
    #(univ.filter fun x : Rate => Landed (rateView x).1 ∧ rateKept x = w) =
      2 ^ (1088 - viewBits) := by
  have hle := viewBits_le
  unfold hashOutputBits at hle
  have h := card_rate_comp (fun y => Landed (outputView y).1 ∧ outputKept y = w)
  rw [card_landed_outputKept_fiber, ← pow_add] at h
  refine h.trans ?_
  unfold hashOutputBits
  exact congrArg (2 ^ ·) (by omega)

/-- Landed rates whose kept view satisfies `P`: `2^(1088 - (h + k a))` per kept view. -/
theorem card_landed_rateKept (P : KeptDigestView → Prop) [DecidablePred P] :
    #(univ.filter fun x : Rate => Landed (rateView x).1 ∧ P (rateKept x)) =
      2 ^ (1088 - viewBits) * #(univ.filter P) :=
  card_filter_and_comp _ rateKept _ card_landed_rateKept_fiber P

theorem card_rateView_fiber_eq_two_pow_888 (hbits : viewBits = 200) (v : FullDigestView) :
    #(univ.filter fun x : Rate => rateView x = v) = 2 ^ 888 := by
  rw [card_rateView_fiber, hbits]

theorem card_landed_rateKept_fiber_eq_two_pow_888 (hbits : viewBits = 200) (w : KeptDigestView) :
    #(univ.filter fun x : Rate => Landed (rateView x).1 ∧ rateKept x = w) = 2 ^ 888 := by
  rw [card_landed_rateKept_fiber, hbits]

/-! ## The fixed word of a rate -/

/-- **Every word has `2^(1088 - 8 n)` rates.** -/
theorem card_rateWord_fiber (d : Digest) :
    #(univ.filter fun x : Rate => truncateHash (rateOutput x) = d) = 2 ^ (1088 - digestBits) := by
  have hle := digestBits_le_output
  unfold hashOutputBits at hle
  have h := card_rate_comp (fun y => truncateHash y = d)
  rw [card_truncateHash_fiber, ← pow_add] at h
  refine h.trans ?_
  unfold hashOutputBits
  exact congrArg (2 ^ ·) (by omega)

theorem card_rateWord_fiber_eq_two_pow_928 (d : Digest) :
    #(univ.filter fun x : Rate => truncateHash (rateOutput x) = d) = 2 ^ 928 := by
  rw [card_rateWord_fiber, digestBits_eq]

end leanSphincs.Quantum.Fibers

end
