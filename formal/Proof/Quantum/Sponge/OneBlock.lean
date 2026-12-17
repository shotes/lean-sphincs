module

public import Proof.Quantum.Sponge.KeccakBytes

@[expose] public section

namespace leanSphincs.QuantumBridge

open Quantum.Sponge Model Finset
open Keccak (padBlock padFirst)

/-- The permutation input for a one-block Keccak-256 query. -/
def oneBlock (input : List UInt8) : X × Z := (blockOf (padBlock padFirst input), 0)

/-- One-block semantics without any assumptions on other permutation inputs. -/
theorem hashBits_oneBlock (σ : Equiv.Perm KeccakState) {input : List UInt8}
    (h : input.length < 136) :
    hashBits σ input = out256 (spongeView σ (oneBlock input)).1 := by
  rw [hashBits_eq_spongeHash, blocks, Nat.div_eq_of_lt (show input.length < Keccak.rate from h)]
  simp [spongeHash, blockBytes, absorb, absorbStep, oneBlock]

private theorem card_fst_transport {U V W D : Type} [Fintype U] [Fintype V]
    [DecidableEq W] [DecidableEq D] (f : U → W) (e : D ≃ W) (g : U → D) (d : D)
    (he : ∀ x, g x = e.symm (f x)) {r c n : ℕ}
    (hr : #{x : U | f x = e d} = 2 ^ r) (hc : Fintype.card V = 2 ^ c) (hn : n = r + c) :
    #{s : U × V | g s.1 = d} = 2 ^ n := by
  have h : ({s : U × V | g s.1 = d} : Finset (U × V)) =
      ({x : U | f x = e d} : Finset U) ×ˢ univ := by
    ext s
    simp [he, Equiv.symm_apply_eq]
  rw [h, card_product, card_univ, hr, hc, hn, pow_add]

/-- A uniform 1600-bit permutation output has an exactly uniform low 256-bit digest. -/
theorem card_state_fiber (d : BitVec 256) :
    #{s : X × Z | out256 s.1 = d} = 2 ^ 1344 :=
  card_fst_transport (V := Z) keccakOut (bitsEquiv 256) out256 d (fun _ ↦ rfl)
    (card_keccakOut_fiber (bitsEquiv 256 d)) card_keccakCapacity rfl

end leanSphincs.QuantumBridge

end
