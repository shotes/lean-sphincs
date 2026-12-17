module

public import Proof.Quantum.Private.Keys
public import Proof.Quantum.Private.Sign
public import Proof.Quantum.Private.Verify
public import Proof.Quantum.Private.Replace

@[expose] public section

namespace leanSphincs.QuantumGame.Private

open Spec

/-- Exact equality of the public key, deterministic signer (including failure), and verifier. -/
theorem Matches.honest_eq {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash} {P : Word}
    {k k' : Seed} {T : Table} (mh : Matches p s H G P k k' T) :
    honest p s H = middle p G P k' T := by
  obtain ⟨root, kept, sur, e, e', hr⟩ := mh.keygen
  unfold middle honest
  rw [e, e']
  exact congrArg₂ (Honest.mk (P.toList ++ root)) (funext fun m ↦ mh.sign m hr kept sur)
    (funext fun f ↦ verify_eq (H' := hashes G P k' T) mh.length mh.same _ f.1.toList f.2)

theorem Matched.locality {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash} {P : Word}
    {k k' : Seed} {T : Table} (mm : Matched s H G P k' T)
    (keys : (H.shake256 (keyInput p s) (N + 32)).run = P.toList ++ k.toList) :
    (honest p s H).pk = (middle p G P k' T).pk ∧
    (honest p s H).verify = (middle p G P k' T).verify ∧
    ∀ m, (H.keccak256 (prfInput P k m)).run.take N = (G (prfInput P k' m)).take N →
      (honest p s H).sign m = (middle p G P k' T).sign m := by
  obtain ⟨root, kept, sur, e, e', hr⟩ := mm.keygen keys
  unfold middle honest
  rw [e, e']
  dsimp only
  exact ⟨rfl, funext fun f ↦ verify_eq (H := H) (H' := hashes G P k' T) mm.length mm.same
    (P.toList ++ root) f.1.toList f.2, fun m hm ↦ mm.sign (k := k) m hm hr p.b kept sur⟩

/-- The PRF table is not consulted during key generation or verification. On signing only
one entry matters, even on the standard profile's entire randomizer search. -/
theorem detached_local (p : Profile) {H : Hash} (len : ∀ x, (H x).length = 32)
    (P : Word) (T : Table) (R S : Bases) :
    (detached p H P T R).pk = (detached p H P T S).pk ∧
    (detached p H P T R).verify = (detached p H P T S).verify ∧
    ∀ m, R m = S m → (detached p H P T R).sign m = (detached p H P T S).sign m := by
  have mm : Matched zeros (hashes (withBases H R) P zeros T) (withBases H S) P zeros T := by
    refine ⟨fun i n hn ↦ expansion_slot P zeros T zeros i hn, ?_, length_withBases len S⟩
    intro x hx
    change withBases H R x = withBases H S x
    simp only [withBases, dite_eq_right hx]
  have h := mm.locality (p := p) (k := zeros) (expansion_keys P zeros T p zeros)
  refine ⟨h.1, h.2.1, fun m hm ↦ h.2.2 m ?_⟩
  change (withBases H R (prfInput P zeros m)).take N = _
  rw [withBases_prf, withBases_prf, hm]

end leanSphincs.QuantumGame.Private
