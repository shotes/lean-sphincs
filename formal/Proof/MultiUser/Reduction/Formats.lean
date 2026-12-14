module

public import Proof.GraphView.Position

@[expose] public section

/-!
# The formats of the hash inputs

The injectivity and separation lemmas of the inputs are in `Proof/Scheme/Domains.lean` and
`Proof/GraphView/Position.lean` (namespace `leanSphincs.Security`): `tweakableInput_injective`,
`keygenInput_injective`, `randomizerHashInput_injective`, `messageDigestInput_injective`, the lengths
`tweakableHashInput_length'`, `keygenHashInput_length'`, `randomizerHashInput_length`,
`messageDigestInput_length'`, `messageDigestInput_ne_tweakable`, `keygenInput_ne_hashInput`,
`derive_tag_ne_hash_tag`, `forsLeaf_ne_forsNode` and `hashFields_injective` (addresses in range,
`HashDomain.InRange`).

This file adds the classification of Keccak-256 inputs by their length: a tweakable input is
`n + 22` bytes and its payload, the randomizer input `n + 92` bytes, the digest input `3 n + 60`
bytes. The payload of an honest tweakable hash at an address has the length `honestLength` of the
address's type; with it, a tweakable input is neither a randomizer input nor a digest input.
-/

namespace leanSphincs.MultiUser.Core

open leanSphincs.Security

variable [Params]

/-- The length of the payload of the honest tweakable hash at an address: `n` for a chain step and
a FORS leaf, `n v` for a WOTS+C public key, `2 n` for a tree node and a FORS node, `n + 4` for an
encoding (the message and the counter), `n k` for `T_k`. -/
def honestLength : HashDomain → ℕ
  | .chain .. => hashBytes
  | .leaf .. => hashBytes * numChains
  | .node .. => 2 * hashBytes
  | .encoding .. => hashBytes + 4
  | .forsLeaf .. => hashBytes
  | .forsNode .. => 2 * hashBytes
  | .forsRoots .. => hashBytes * forsTrees

/-- No honest payload has the length of the tail of a randomizer input (`70` bytes) or of a digest
input (`78` bytes). -/
theorem honestLength_ne (dom : HashDomain) :
    honestLength dom ≠ 70 ∧ honestLength dom ≠ 78 := by
  have hn := hashBytes_eq
  have hnc := numChains_eq
  cases dom <;> simp only [honestLength, hn, hnc] <;> omega

/-- A tweakable input with an honest payload is not a randomizer input. -/
theorem randomizer_ne_tweakable_honest (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message : Message) (dom : HashDomain) (payload : HashInput)
    (hlen : payload.length = honestLength dom) :
    randomizerHashInput prf parameter message ≠ tweakableHashInput parameter' dom payload := by
  intro h
  have := congrArg List.length h
  rw [randomizerHashInput_length, tweakableHashInput_length', hlen] at this
  have := (honestLength_ne dom).1
  omega

/-- A tweakable input with an honest payload is not a digest input. -/
theorem digest_ne_tweakable_honest (parameter parameter' : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (dom : HashDomain) (payload : HashInput)
    (hlen : payload.length = honestLength dom) :
    messageDigestInput parameter root message randomness ≠
      tweakableHashInput parameter' dom payload := by
  intro h
  have := congrArg List.length h
  rw [messageDigestInput_length', tweakableHashInput_length', hlen] at this
  have := (honestLength_ne dom).2
  have := hashBytes_eq
  omega

/-- A randomizer input is not a digest input. -/
theorem randomizer_ne_digest (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message message' : Message) (root : Digest) (randomness : Randomness) :
    randomizerHashInput prf parameter message ≠
      messageDigestInput parameter' root message' randomness := by
  intro h
  have := congrArg List.length h
  rw [randomizerHashInput_length, messageDigestInput_length'] at this
  have := hashBytes_eq
  omega

/-- The key derivation's input is the input of no other derivation, whatever the parameters. -/
theorem keysInput_ne_keygen (parameter : PublicParameter) {dom : KeygenDomain}
    (hdom : dom ≠ .keys) (seed seed' : MasterSeed) :
    keygenHashInput keyTag .keys seed ≠ keygenHashInput parameter dom seed' :=
  fun h => hdom (keygenInput_injective h).2.1.symm

end leanSphincs.MultiUser.Core

end
