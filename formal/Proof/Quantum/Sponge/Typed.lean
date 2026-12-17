module

public import Proof.Quantum.Sponge.OneBlock
public import Proof.Quantum.Fibers.Rate
public import Proof.Quantum.Layout.Block
public import Proof.Spec.LiftRpm

@[expose] public section

/-! The fixed hash of the typed scheme, in the same coordinates as the one-block permutation
experiment. The observation used to price a FORS view is this exact bit projection. -/

open Finset

namespace leanSphincs.QuantumBridge

open Model

/-- The padded one-block input in the scheme's 25-lane state type. -/
def absorbOne (input : List UInt8) : KeccakState :=
  Quantum.Layout.firstInput Keccak.padFirst input

theorem absorbOne_eq {x : List UInt8} (h : x.length < 136) :
    absorbOne x = keccakStateEquiv.symm (oneBlock x) := by
  rw [Equiv.eq_symm_apply, absorbOne, Quantum.Layout.firstInput, Quantum.Layout.firstBlock_of_lt h,
    Quantum.Layout.absorbInput, Quantum.Layout.zeroState, keccakStateEquiv_xorBlock,
    keccakStateEquiv_zero]
  simp [oneBlock]

/-- Full low 256-bit output in little-endian order, before truncation. -/
def readState (s : KeccakState) : BitVec 256 := out256 (keccakStateEquiv s).1

theorem absorbOne_inj {a b : List UInt8} (ha : a.length < 136) (hb : b.length < 136)
    (h : absorbOne a = absorbOne b) : a = b :=
  (Quantum.Layout.firstBlock_inj_of_lt (by decide : Keccak.padFirst ≠ 0)
    (by decide : Keccak.padFirst ≠ 0) ha hb (Quantum.Layout.firstInput_inj.mp h)).1

theorem readState_eq_rateOutput (s : KeccakState) :
    readState s = Quantum.Fibers.rateOutput (keccakStateEquiv s).1 := rfl

private theorem card_equiv_fiber {U V W : Type} [Fintype U] [Fintype V] [DecidableEq W]
    (e : U ≃ V) (f : V → W) (g : U → W) (d : W) (h : ∀ x, g x = f (e x)) {n : ℕ}
    (hc : #{y : V | f y = d} = n) : #{x : U | g x = d} = n := by
  refine Eq.trans (card_equiv e (t := univ.filter fun y ↦ f y = d) ?_) hc
  intro x
  simp [h]

theorem card_readState_fiber (d : BitVec 256) :
    #{s : KeccakState | readState s = d} = 2 ^ 1344 :=
  card_equiv_fiber keccakStateEquiv (fun s ↦ out256 s.1) readState d (fun _ ↦ rfl)
    (card_state_fiber d)

variable [Params]

theorem keccakOf_eq_hashBits (σ : Equiv.Perm KeccakState) (x : HashInput) :
    Spec.keccakOf σ x = hashBits σ x := by
  rw [Spec.keccakOf_eq]
  exact Transfer.digestBytesEquivBitVec_apply (Keccak.Digest256.toBytes
    (Id.run (Keccak.keccak256With (fun x ↦ (pure (σ x) : Id KeccakState)) x)))

theorem keccakOf_oneBlock (σ : Equiv.Perm KeccakState) {x : HashInput} (h : x.length < 136) :
    Spec.keccakOf σ x = readState (σ (absorbOne x)) := by
  rw [keccakOf_eq_hashBits, hashBits_oneBlock σ h, spongeView, Equiv.permCongr_apply, absorbOne_eq h]
  rfl

end leanSphincs.QuantumBridge

end
