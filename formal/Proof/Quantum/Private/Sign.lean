module

public import Proof.Quantum.Private.SignBlocks

@[expose] public section

/-! Signing under `Matches`: at the seed `s`, the PRF key `k` and the hashes `H`, signing a request
returns the signature at the seed `zeros`, the PRF key `k'` and the hashes `hashes G P k' T`, for
any root of `N` bytes, kept levels and surrogates. Of the PRF call only the first `N` bytes are
read; on every other call the two hashes agree or read the same stream. -/

namespace leanSphincs.QuantumGame.Private

open Spec

variable {s : Seed} {H : Hashes Id} {G : Hash} {P : Word} {k' : Seed} {T : Table}

theorem Matched.randomizer_eq (mh : Matched s H G P k' T) {sk sk' : SecretKey}
    (hP : sk.P = P.toList) (hP' : sk'.P = P.toList) (hroot : sk.root = sk'.root)
    (hrN : sk'.root.length = N) (hb : sk.b = sk'.b) {m : Bytes} (hm : m.length = MSG_LEN) :
    ∀ attempts R, Same (fun _ ↦ True) (Gen.randomizer H sk m attempts R)
      (Gen.randomizer (hashes G P k' T) sk' m attempts R)
  | 0, _ => Same.pure' trivial
  | attempts + 1, R => by
    rw [Gen.randomizer, Gen.randomizer, hP, hP', hroot, hb]
    refine (mh.digest_eq (be_length ..) Vector.length_toList hrN hm).bind fun r _ ↦ ?_
    obtain ⟨index, indices⟩ := r
    exact Same.ite (fun _ ↦ Same.pure' trivial)
      (fun _ ↦ Matched.randomizer_eq mh hP hP' hroot hrN hb hm attempts _)

theorem Matched.signLayer_eq (mh : Matched s H G P k' T) {sk sk' : SecretKey}
    (hS : sk.S = s.toList) (hS' : sk'.S = zeros.toList) (hP : sk.P = P.toList)
    (hP' : sk'.P = P.toList) (hroot : sk.root = sk'.root) (hrN : sk'.root.length = N)
    (hb : sk.b = sk'.b) (hkept : sk.kept = sk'.kept) (hsur : sk.surrogates = sk'.surrogates)
    (index layer : ℕ) {M : Bytes} (hM : M.length ≤ N) :
    Same (fun r : Option (Bytes × Bytes) ↦ ∀ a, r = some a → a.2.length ≤ N)
      (Gen.signLayer H sk index layer M) (Gen.signLayer (hashes G P k' T) sk' index layer M) := by
  unfold Gen.signLayer
  rw [hS, hS', hP, hP', hroot, hb, hkept, hsur]
  rcases position index layer with ⟨tree, leaf⟩
  refine (mh.wotsSign_eq hM _ _ _).bind fun r _ ↦ ?_
  rcases r with _ | wots
  · exact Same.pure' (by simp)
  · refine Same.ite (fun _ ↦ ?_) (fun _ ↦ Same.pure' (by rintro _ ⟨⟩; exact hrN.le))
    refine (Same.mapM _ fun j _ ↦ mh.wotsPk_eq _ _ j).bind fun leaves hl ↦ ?_
    exact (merkle_eq (mh.treeNode_eq _ _) _ leaves hl.2).bind fun levels hlev ↦
      Same.pure' (by
        rintro _ ⟨⟩
        rcases getD_getD_len hlev (LAYERS.getD layer 0) 0 with h | h <;> simp only [h] <;>
          omega)

/-- Signing one request, given the first `N` bytes of its PRF call. -/
theorem Matched.sign_same (mh : Matched s H G P k' T) {k : Seed} {sk sk' : SecretKey}
    (hS : sk.S = s.toList) (hS' : sk'.S = zeros.toList) (hP : sk.P = P.toList)
    (hP' : sk'.P = P.toList) (hprf : sk.prf = k.toList) (hprf' : sk'.prf = k'.toList)
    (hroot : sk.root = sk'.root) (hrN : sk'.root.length = N) (hb : sk.b = sk'.b)
    (hkept : sk.kept = sk'.kept) (hsur : sk.surrogates = sk'.surrogates) (m : Req)
    (hm : (H.keccak256 (prfInput P k m)).run.take N = (G (prfInput P k' m)).take N) :
    Same (fun _ ↦ True) (Gen.sign H sk m.toList) (Gen.sign (hashes G P k' T) sk' m.toList) := by
  have hr : ∀ attempts R, Same (fun _ ↦ True) (Gen.randomizer H sk m.toList attempts R)
      (Gen.randomizer (hashes G P k' T) sk' m.toList attempts R) :=
    mh.randomizer_eq hP hP' hroot hrN hb Vector.length_toList
  have hf : ∀ tree leaf (indices : List ℕ),
      Same (fun r : Bytes × Bytes ↦ r.1.length = N) (Gen.forsSign H sk.P sk.S tree leaf indices)
        (Gen.forsSign (hashes G P k' T) sk'.P sk'.S tree leaf indices) := by
    intro tree leaf indices
    rw [hP, hS, hP', hS']
    exact mh.forsSign_eq tree leaf indices
  have hl : ∀ index layer (M : Bytes), M.length ≤ N →
      Same (fun r : Option (Bytes × Bytes) ↦ ∀ a, r = some a → a.2.length ≤ N)
        (Gen.signLayer H sk index layer M) (Gen.signLayer (hashes G P k' T) sk' index layer M) :=
    fun index layer _ hM ↦ mh.signLayer_eq hS hS' hP hP' hroot hrN hb hkept hsur index layer hM
  have hx : (H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m.toList)).run.take N =
      ((hashes G P k' T).keccak256 (sk'.prf ++ sk'.P ++ FRAME ++ m.toList)).run.take N := by
    rw [hprf, hP, hprf', hP']
    exact hm
  unfold Gen.sign
  generalize Gen.randomizer H sk m.toList = rd at hr ⊢
  generalize Gen.randomizer (hashes G P k' T) sk' m.toList = rd' at hr ⊢
  generalize Gen.forsSign H sk.P sk.S = f at hf ⊢
  generalize Gen.forsSign (hashes G P k' T) sk'.P sk'.S = f' at hf ⊢
  generalize Gen.signLayer H sk = l at hl ⊢
  generalize Gen.signLayer (hashes G P k' T) sk' = l' at hl ⊢
  refine Same.ite (fun _ ↦ Same.pure' trivial) (fun _ ↦ ?_)
  refine Same.bind_take hx fun o o' ho ↦ ?_
  rw [← ho]
  refine (hr _ _).bind fun r _ ↦ ?_
  rcases r with _ | ⟨R, index, indices⟩
  · exact Same.pure' trivial
  · refine (hf _ _ _).bind fun mf hmf ↦ ?_
    obtain ⟨M, fors⟩ := mf
    refine (hl index 0 M hmf.le).bind fun r0 h0 ↦ ?_
    rcases r0 with _ | ⟨sig0, M0⟩
    · exact Same.pure' trivial
    refine (hl index 1 M0 (h0 _ rfl)).bind fun r1 h1 ↦ ?_
    rcases r1 with _ | ⟨sig1, M1⟩
    · exact Same.pure' trivial
    refine (hl index 2 M1 (h1 _ rfl)).bind fun r2 _ ↦ ?_
    rcases r2 with _ | ⟨sig2, M2⟩
    · exact Same.pure' trivial
    · exact Same.pure' trivial

/-- Signing one request whose PRF call agrees on its first `N` bytes. -/
theorem Matched.sign (mh : Matched s H G P k' T) {k : Seed} (m : Req)
    (hm : (H.keccak256 (prfInput P k m)).run.take N = (G (prfInput P k' m)).take N)
    {root : Bytes} (hroot : root.length = N) (b : ℕ) (kept : List (List Bytes))
    (surrogates : List Bytes) :
    (Gen.sign H ⟨s.toList, P.toList, k.toList, root, b, kept, surrogates⟩ m.toList).run =
      (Gen.sign (hashes G P k' T) ⟨zeros.toList, P.toList, k'.toList, root, b, kept, surrogates⟩
        m.toList).run :=
  congrArg Id.run (mh.sign_same (sk := ⟨s.toList, P.toList, k.toList, root, b, kept, surrogates⟩)
    (sk' := ⟨zeros.toList, P.toList, k'.toList, root, b, kept, surrogates⟩)
    rfl rfl rfl rfl rfl rfl rfl hroot rfl rfl rfl m hm).1

theorem Matches.sign {p : Profile} {k : Seed} (mh : Matches p s H G P k k' T) (m : Req)
    {root : Bytes} (hroot : root.length = N) (kept : List (List Bytes))
    (surrogates : List Bytes) :
    (Gen.sign H ⟨s.toList, P.toList, k.toList, root, p.b, kept, surrogates⟩ m.toList).run =
      (Gen.sign (hashes G P k' T) ⟨zeros.toList, P.toList, k'.toList, root, p.b, kept,
        surrogates⟩ m.toList).run :=
  mh.matched.sign m (mh.bases m) hroot p.b kept surrogates

end leanSphincs.QuantumGame.Private
