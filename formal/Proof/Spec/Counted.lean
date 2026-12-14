module

public import Proof.Spec.LiftSpec

@[expose] public section

/-! Counting permutation calls under a fixed permutation: the monad of values with a count, the two
sponges with their calls, and the search attempts of one signature. -/

namespace leanSphincs.Spec

/-- A value with the number of permutation calls made to compute it. -/
def Counted (α : Type) : Type := α × ℕ

instance : Monad Counted where
  pure a := (a, 0)
  bind x f := ((f x.1).1, x.2 + (f x.1).2)

instance : LawfulMonad Counted := LawfulMonad.mk'
  (id_map := fun x ↦ by cases x; simp [Functor.map]; rfl)
  (pure_bind := fun a f ↦ by simp [bind, pure]; rfl)
  (bind_assoc := fun x f g ↦ by simp [bind, Nat.add_assoc]; rfl)

/-- The value and the count. -/
def Counted.run {α : Type} (x : Counted α) : α × ℕ := x

/-- Two hash functions with the permutation calls of the sponges: `⌊n / 136⌋ + 1` for Keccak-256 of
`n` bytes, and `⌊(L - 1) / 136⌋` more for SHAKE256 read to `L` bytes. -/
def counted (H : Hashes Id) : Hashes Counted where
  keccak256 data := (H.keccak256 data, data.length / 136 + 1)
  shake256 data length := (H.shake256 data length, data.length / 136 + 1 + (length - 1) / 136)

/-- The attempts of the randomizer search. -/
def randomizerTries (H : Hashes Id) (sk : SecretKey) (m : Bytes) : (attempts R : ℕ) → ℕ
  | 0, _ => 0
  | attempts + 1, R =>
      if (position (Id.run (Gen.digest H (be N R) sk.P sk.root m)).1 2).2 < 2 ^ sk.b then 1
      else 1 + randomizerTries H sk m attempts ((R + 1) % 2 ^ (8 * N))

/-- The attempts of a counter search. -/
def counterTries (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : (attempts c : ℕ) → ℕ
  | 0, _ => 0
  | attempts + 1, c =>
      if (Id.run (Gen.digits H P layer tree leaf M (be 4 c))).sum = T then 1
      else 1 + counterTries H P layer tree leaf M attempts (c + 1)

/-- The attempts of the counter search of a layer. -/
def layerTries (H : Hashes Id) (sk : SecretKey) (index layer : ℕ) (M : Bytes) : ℕ :=
  counterTries H sk.P layer (position index layer).1 (position index layer).2 M ATTEMPTS 0

/-- The attempts of the four searches of one signature (of those it reaches). -/
def signTries (H : Hashes Id) (sk : SecretKey) (m : Bytes) : ℕ := Id.run do
  let o ← H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
  let tries := randomizerTries H sk m ATTEMPTS (toNat (o.take N))
  let some (_, index, indices) ← Gen.randomizer H sk m ATTEMPTS (toNat (o.take N)) | pure tries
  let (M, _) ← Gen.forsSign H sk.P sk.S (position index 0).1 (position index 0).2 indices
  let tries := tries + layerTries H sk index 0 M
  let some (_, M) ← Gen.signLayer H sk index 0 M | pure tries
  let tries := tries + layerTries H sk index 1 M
  let some (_, M) ← Gen.signLayer H sk index 1 M | pure tries
  pure (tries + layerTries H sk index 2 M)

/-- The signer's permutation calls outside its searches: the randomizer's base, the FORS trees and
their key, three WOTS+C signatures and the two lower trees. -/
def signFixed : ℕ :=
  1 + (K * (151 + 2 ^ A + (2 ^ A - 1)) + 3) + 3 * (6 + T) + 2 * (32 * (6 + V * (W - 1) + 7) + 31)

/-- The lengths that the signer's calls depend on. -/
structure SecretKey.WellFormed (sk : SecretKey) : Prop where
  S : sk.S.length = 32
  P : sk.P.length = N
  prf : sk.prf.length = 32
  root : sk.root.length = N

/-- Hash functions with outputs of the right lengths. -/
structure Hashes.Sized (H : Hashes Id) : Prop where
  keccak256 : ∀ x, (H.keccak256 x).length = 32
  shake256 : ∀ x length, (H.shake256 x length).length = length

end leanSphincs.Spec
