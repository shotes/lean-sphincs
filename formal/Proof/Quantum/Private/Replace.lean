module

public import Proof.Quantum.Games.Private

@[expose] public section

namespace leanSphincs.QuantumGame.Private

open Spec

/-- Agreement needed in the first comparison. The classical PRF call is still evaluated
with its own private key, by the same Keccak function on both sides. -/
theorem matches_expansion {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash}
    {P : Word} {k : Seed} {T : Table}
    (keys : (H.shake256 (keyInput p s) (N + 32)).run = P.toList ++ k.toList)
    (slots : ∀ i n, n ≤ 20480 → (H.shake256 (slotInput P s i) n).run = (T i).toList.take n)
    (same : ∀ x : Bytes, (H.keccak256 x).run = G x)
    (len : ∀ x, (G x).length = 32) : Matches p s H G P k k T :=
  ⟨keys, slots, fun x _ ↦ same x, len, fun m ↦ congrArg (List.take N) (same (prfInput P k m))⟩

/-- The second comparison can change the actual PRF key, because the honest program uses only
20 bytes at that address. This says nothing about the public oracle on non-PRF inputs. -/
theorem matches_bases (p : Profile) (P : Word) (k : Seed) (T : Table) (R : Bases)
    {H G : Hash} (len : ∀ x, (G x).length = 32)
    (same : ∀ x : Bytes, x.length ≠ 112 → H x = G x)
    (bases : ∀ m, (H (prfInput P k m)).take N = (R m).toList) :
    Matches p zeros (hashes H P k T) (withBases G R) P k zeros T := by
  refine ⟨expansion_keys .., fun i n hn ↦ expansion_slot P k T zeros i hn, ?_,
    length_withBases len R, fun m ↦ (bases m).trans (withBases_prf G R P zeros m).symm⟩
  intro x hx
  exact (same x hx).trans (by simp only [withBases, dite_eq_right hx])

end leanSphincs.QuantumGame.Private
