module

public import Proof.Quantum.Compat.HashScheme
public import Proof.Spec.Twin
public import Proof.Generic.Definitions

@[expose] public section

/-! The honest algorithms of `Spec.Gen` at fixed hash functions, and the random-oracle functions as
hashes of the identity monad. -/

namespace leanSphincs.QuantumGame

open Spec Model QuantumBridge _root_.Quantum.Qrom OracleComp

/-- Byte-level SUF-CMA for fixed functions. No domain restriction on the returned signature. -/
def honest (p : Profile) (s : Seed) (H : Hashes Id) : Honest :=
  let k := (Gen.keygen H s.toList p.b).run
  ⟨k.1, fun m ↦ (Gen.sign H k.2 m.toList).run,
    fun f ↦ (Gen.verify H k.1 f.1.toList f.2).run⟩

/-- The SHAKE length is a prefix selector, not part of the address. -/
def romHashes {D : Type} (enc : Bytes → D) (H : D → DigestResponse)
    (X : D → ExpansionResponse) : Hashes Id where
  keccak256 m := bytesLE 32 ((bitsEquiv 256).symm (H (enc m)))
  shake256 m l := (bytesLE 20480 ((bitsEquiv (8 * 20480)).symm (X (enc m)))).take l

end leanSphincs.QuantumGame
