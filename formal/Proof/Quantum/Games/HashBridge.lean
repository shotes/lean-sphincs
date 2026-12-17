module

public import Proof.Quantum.Compat.HashScheme
public import Proof.Spec.Twin
public import Proof.Generic.Definitions
public import Proof.Quantum.Games.Honest

@[expose] public section

/-! The model's byte algorithms at two fixed functions are `Spec.Gen` at the same two functions, for
arbitrary functions and inputs: each component in dependency order, the searches by induction on
their fuel for every counter, and `merkle` by induction on the height. -/

namespace leanSphincs.QuantumGame

open Spec Model QuantumBridge _root_.Quantum.Qrom OracleComp

namespace HashScheme

/-- The two fixed functions as the hashes of `Spec.Gen` in the identity monad. -/
def toHashes (H : Functions) : Hashes Id := ⟨H.keccak256, H.shake256⟩

theorem bytes_eq_bytesLE : HashScheme.bytes = bytesLE := rfl

theorem merkle_eq : HashScheme.merkle = Gen.merkle (F := Id) := by
  funext node height
  induction height with
  | zero => rfl
  | succ height ih =>
    funext leaves
    rw [HashScheme.merkle, Gen.merkle, ih]

theorem climb_eq : HashScheme.climb = Gen.climb (F := Id) := rfl

variable (H : Functions)

theorem th_eq : HashScheme.th H = Gen.th (toHashes H) := rfl

theorem secrets_eq : HashScheme.secrets H = Gen.secrets (toHashes H) := rfl

theorem chain_eq : HashScheme.chain H = Gen.chain (toHashes H) := by
  funext P layer tree leaf i value start stop
  rw [HashScheme.chain, th_eq]
  rfl

theorem digits_eq : HashScheme.digits H = Gen.digits (toHashes H) := rfl

theorem wotsSecrets_eq : HashScheme.wotsSecrets H = Gen.wotsSecrets (toHashes H) := by
  funext P S layer tree leaf
  rw [HashScheme.wotsSecrets, secrets_eq]
  rfl

theorem wotsPk_eq : HashScheme.wotsPk H = Gen.wotsPk (toHashes H) := by
  funext P S layer tree leaf
  rw [HashScheme.wotsPk, wotsSecrets_eq, chain_eq, th_eq]
  rfl

theorem wotsCounter_eq : HashScheme.wotsCounter H = Gen.wotsCounter (toHashes H) := by
  funext P layer tree leaf M attempts
  induction attempts with
  | zero => rfl
  | succ attempts ih =>
    funext c
    rw [HashScheme.wotsCounter, Gen.wotsCounter, digits_eq, ih]

theorem wotsSign_eq : HashScheme.wotsSign H = Gen.wotsSign (toHashes H) := by
  funext P S layer tree leaf M
  rewrite [HashScheme.wotsSign, Gen.wotsSign, wotsCounter_eq, wotsSecrets_eq, chain_eq]
  generalize Gen.wotsCounter (toHashes H) = c
  rfl

theorem wotsPkFromSig_eq : HashScheme.wotsPkFromSig H = Gen.wotsPkFromSig (toHashes H) := by
  funext P layer tree leaf M sig
  rw [HashScheme.wotsPkFromSig, digits_eq, chain_eq, th_eq]
  rfl

theorem treeNode_eq : HashScheme.treeNode H = Gen.treeNode (toHashes H) := rfl

theorem forsNode_eq : HashScheme.forsNode H = Gen.forsNode (toHashes H) := rfl

theorem forsSign_eq : HashScheme.forsSign H = Gen.forsSign (toHashes H) := by
  funext P S tree leaf indices
  rw [HashScheme.forsSign, forsNode_eq, secrets_eq, merkle_eq, th_eq]
  rfl

theorem forsPkFromSig_eq : HashScheme.forsPkFromSig H = Gen.forsPkFromSig (toHashes H) := by
  funext P tree leaf indices sig
  rw [HashScheme.forsPkFromSig, forsNode_eq, climb_eq, th_eq]
  rfl

theorem digest_eq : HashScheme.digest H = Gen.digest (toHashes H) := rfl

theorem keygen_eq : HashScheme.keygen H = Gen.keygen (toHashes H) := by
  funext S b
  rw [HashScheme.keygen, treeNode_eq, wotsPk_eq, merkle_eq, secrets_eq]
  rfl

theorem randomizer_eq : HashScheme.randomizer H = Gen.randomizer (toHashes H) := by
  funext sk m attempts
  induction attempts with
  | zero => rfl
  | succ attempts ih =>
    funext R
    rw [HashScheme.randomizer, Gen.randomizer, digest_eq, ih]

theorem signLayer_eq : HashScheme.signLayer H = Gen.signLayer (toHashes H) := by
  funext sk index layer M
  rewrite [HashScheme.signLayer, Gen.signLayer, wotsSign_eq, wotsPk_eq, merkle_eq, treeNode_eq]
  generalize Gen.wotsSign (toHashes H) = w
  rfl

theorem sign_eq : HashScheme.sign H = Gen.sign (toHashes H) := by
  funext sk m
  rewrite [HashScheme.sign, Gen.sign, randomizer_eq, forsSign_eq, signLayer_eq]
  generalize Gen.randomizer (toHashes H) = r
  generalize Gen.forsSign (toHashes H) = f
  generalize Gen.signLayer (toHashes H) = l
  rfl

theorem verifyLayer_eq : HashScheme.verifyLayer H = Gen.verifyLayer (toHashes H) := by
  funext P index layer M sig
  rewrite [HashScheme.verifyLayer, Gen.verifyLayer, wotsPkFromSig_eq, climb_eq, treeNode_eq]
  generalize Gen.wotsPkFromSig (toHashes H) = w
  rfl

theorem verify_eq : HashScheme.verify H = Gen.verify (toHashes H) := by
  funext pk m sig
  rewrite [HashScheme.verify, Gen.verify, digest_eq, forsPkFromSig_eq, verifyLayer_eq]
  generalize Gen.digest (toHashes H) = d
  generalize Gen.forsPkFromSig (toHashes H) = f
  generalize Gen.verifyLayer (toHashes H) = l
  rfl

theorem honest_eq (p : Profile) (s : Seed) :
    HashScheme.honest p s H = QuantumGame.honest p s (toHashes H) := by
  rw [HashScheme.honest, QuantumGame.honest, keygen_eq, sign_eq, verify_eq]

theorem toHashes_romHashes {D : Type} (enc : Bytes → D) (H : D → DigestResponse)
    (X : D → ExpansionResponse) :
    toHashes (HashScheme.romHashes enc H X) = QuantumGame.romHashes enc H X := by
  rw [HashScheme.romHashes, QuantumGame.romHashes, bytes_eq_bytesLE]
  rfl

end HashScheme

/-- The model's honest object at the random-oracle functions is the proofs' one, as a record:
public key, signing and verification for every input. -/
theorem hashScheme_eq {D : Type} (enc : Bytes → D) (p : Profile) (s : Seed)
    (H : D → DigestResponse) (Xp : D → ExpansionResponse) :
    HashScheme.honest p s (HashScheme.romHashes enc H Xp) = honest p s (romHashes enc H Xp) := by
  rw [HashScheme.honest_eq, HashScheme.toHashes_romHashes]

end leanSphincs.QuantumGame
