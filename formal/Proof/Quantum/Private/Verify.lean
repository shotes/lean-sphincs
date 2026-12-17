module

public import Proof.Quantum.InputCap.Agree
public import Proof.Quantum.Private.SignBlocks

@[expose] public section

/-!
# Verification does not read Keccak-256 at 112-byte inputs

The verifier (`Spec.Gen.verify`, any public key, message and signature, malformed ones included)
returns the same value under two Keccak-256 functions that agree on every input whose length is not
`112`, provided the second one returns `32` bytes. Verification makes no SHAKE256 call, so nothing is
assumed about SHAKE256.

Malformed lengths are rejected before any hash call. Otherwise every input has an exact length
different from `112`: a tweakable hash `P ‖ ADRS ‖ x` has `42 + |x|` bytes with `|x|` at most `40`
or a multiple of `20` (never `70`), a digit hash `P ‖ ADRS ‖ M ‖ counter` at most `66` bytes, and the
message digest `R ‖ P ‖ root ‖ FRAME ‖ m` exactly `120` bytes.
-/

namespace leanSphincs.QuantumGame.Private

namespace Off112

open leanSphincs.Spec

/-- A path of siblings of at most `N` bytes. -/
theorem climb_same {node node' : ℕ → ℕ → Bytes → Id Bytes}
    (hn : ∀ z i x, x.length ≤ 2 * N → Same (fun r ↦ r.length = N) (node z i x) (node' z i x))
    {value : Bytes} (hv : value.length = N) (index : ℕ) {path : List Bytes}
    (hp : ∀ x ∈ path, x.length ≤ N) :
    Same (fun r ↦ r.length = N) (Gen.climb node value index path)
      (Gen.climb node' value index path) := by
  unfold Gen.climb
  refine Same.foldlM _ _ _ (fun p hpz v hv' ↦ ?_) hv
  obtain ⟨s, z⟩ := p
  have hs := hp s (List.fst_mem_of_mem_zipIdx hpz)
  refine hn _ _ _ ?_
  split <;> rw [List.length_append] <;> omega

section Blocks

variable {H H' : Hashes Id} (hs : ∀ x, (H'.keccak256 x).run.length = 32)
  (ha : ∀ x : Bytes, x.length ≠ 112 → (H.keccak256 x).run = (H'.keccak256 x).run)
include hs ha

theorem keccak_same {x : Bytes} (hx : x.length ≠ 112) :
    Same (fun o : Bytes ↦ o.length = 32) (H.keccak256 x) (H'.keccak256 x) :=
  ⟨ha x hx, hs x⟩

theorem th_same {P a x : Bytes} (hP : P.length = N) (ha' : a.length = 22) (hx : x.length ≠ 70) :
    Same (fun r : Bytes ↦ r.length = N) (Gen.th H P a x) (Gen.th H' P a x) := by
  have h : (P ++ a ++ x).length ≠ 112 := by
    simp only [List.length_append, hP, ha']
    have : N = 20 := rfl
    omega
  unfold Gen.th
  exact (keccak_same hs ha h).map fun o ho ↦ by rw [List.length_take, ho]; decide

theorem treeNode_same {P : Bytes} (hP : P.length = N) (l t : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Same (fun r ↦ r.length = N) (Gen.treeNode H P l t z i x) (Gen.treeNode H' P l t z i x) :=
  fun _ _ _ hx ↦ th_same hs ha hP (adrs_length ..) (by have : N = 20 := rfl; omega)

theorem forsNode_same {P : Bytes} (hP : P.length = N) (t leaf c : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Same (fun r ↦ r.length = N) (Gen.forsNode H P t leaf c z i x)
        (Gen.forsNode H' P t leaf c z i x) :=
  fun _ _ _ hx ↦ th_same hs ha hP (adrs_length ..) (by have : N = 20 := rfl; omega)

theorem chain_same {P v : Bytes} (hP : P.length = N) (hv : v.length = N) (l t leaf i s e : ℕ) :
    Same (fun r ↦ r.length = N) (Gen.chain H P l t leaf i v s e)
      (Gen.chain H' P l t leaf i v s e) :=
  Same.foldlM _ _ _ (fun _ _ _ hx ↦ th_same hs ha hP (adrs_length ..) (by rw [hx]; decide)) hv

theorem digits_same {P M c : Bytes} (hP : P.length = N) (hM : M.length ≤ N) (hc : c.length ≤ 4)
    (l t leaf : ℕ) :
    Same (fun _ ↦ True) (Gen.digits H P l t leaf M c) (Gen.digits H' P l t leaf M c) := by
  have h : (P ++ adrs l t ENCODING leaf ++ M ++ c).length ≠ 112 := by
    simp only [List.length_append, adrs_length, hP]
    have : N = 20 := rfl
    omega
  unfold Gen.digits
  exact ((keccak_same hs ha h).map (R := fun _ ↦ True) fun _ _ ↦ trivial).bind fun _ _ ↦
    Same.pure' trivial

theorem wotsPkFromSig_same {P M sig : Bytes} (hP : P.length = N) (hM : M.length ≤ N)
    (hsig : sig.length = 4 + V * N) (l t leaf : ℕ) :
    Same (fun r : Option Bytes ↦ ∀ pk, r = some pk → pk.length = N)
      (Gen.wotsPkFromSig H P l t leaf M sig) (Gen.wotsPkFromSig H' P l t leaf M sig) := by
  unfold Gen.wotsPkFromSig
  refine (digits_same hs ha hP hM (List.length_take_le _ _) l t leaf).bind fun x _ ↦
    Same.ite (fun _ ↦ Same.pure' (by simp)) (fun _ ↦ ?_)
  have hsd : (sig.drop 4).length = V * N := by
    rw [List.length_drop, hsig, Nat.add_sub_cancel_left]
  refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) (chunks (sig.drop 4) N).zipIdx
    fun p hp ↦ ?_).bind fun ends he ↦ ?_
  · obtain ⟨v, i⟩ := p
    exact chain_same hs ha hP
      (chunks_mem_length V N (by decide) _ hsd v (List.fst_mem_of_mem_zipIdx hp)) _ _ _ _ _ _
  · refine (th_same hs ha hP (adrs_length ..) ?_).map fun a ha' pk h ↦ ?_
    · rw [flatten_length_const N ends he.2]
      show ends.length * 20 ≠ 70
      omega
    · cases h
      exact ha'

theorem forsPkFromSig_same {P : Bytes} (hP : P.length = N) (tree leaf : ℕ) (indices : List ℕ)
    (sig : Bytes) :
    Same (fun r ↦ r.length = N) (Gen.forsPkFromSig H P tree leaf indices sig)
      (Gen.forsPkFromSig H' P tree leaf indices sig) := by
  unfold Gen.forsPkFromSig
  refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) _ fun p _ ↦ ?_).bind fun roots hr ↦ ?_
  · obtain ⟨⟨s, opening⟩, c⟩ := p
    refine (forsNode_same hs ha hP tree leaf c _ _ _
      (le_trans (List.length_take_le _ _) (by decide))).bind fun lh hlh ↦ ?_
    exact climb_same (forsNode_same hs ha hP tree leaf c) hlh s
      (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)
  · refine th_same hs ha hP (adrs_length ..) ?_
    rw [flatten_length_const N roots hr.2]
    show roots.length * 20 ≠ 70
    omega

theorem digest_same {R P root m : Bytes} (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    Same (fun _ ↦ True) (Gen.digest H R P root m) (Gen.digest H' R P root m) := by
  have h : (R ++ P ++ root ++ FRAME ++ m).length ≠ 112 := by
    simp only [List.length_append, FRAME_length, hR, hP, hroot, hm]
    decide
  unfold Gen.digest
  exact (keccak_same hs ha h).bind fun _ _ ↦ Same.pure' trivial

theorem verifyLayer_same {P : Bytes} (hP : P.length = N) (index layer : ℕ) {M : Bytes}
    (hM : M.length = N) (n : ℕ) (sig : Bytes) (hsig : sig.length = 4 + V * N + n * N) :
    Same (fun r : Option Bytes ↦ ∀ a, r = some a → a.length = N)
      (Gen.verifyLayer H P index layer M sig) (Gen.verifyLayer H' P index layer M sig) := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (wotsPkFromSig_same hs ha hP hM.le (by rw [List.length_take, hsig]; omega) _ _ _).bind
    fun r hr ↦ ?_
  rcases r with _ | pk
  · exact Same.pure' (by simp)
  · refine (climb_same (treeNode_same hs ha hP _ _) (hr _ rfl) leaf
      (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)).map fun a ha' b h ↦ ?_
    cases h
    exact ha'

theorem verify_same (pk m sig : Bytes) :
    Same (fun _ ↦ True) (Gen.verify H pk m sig) (Gen.verify H' pk m sig) := by
  unfold Gen.verify
  refine Same.ite (fun _ ↦ Same.pure' trivial) (fun hlen ↦ ?_)
  simp only [not_or, not_not] at hlen
  obtain ⟨hpk, hm, hsig⟩ := hlen
  have hP : (pk.take N).length = N := by rw [List.length_take, hpk]; omega
  have hroot : (pk.drop N).length = N := by rw [List.length_drop, hpk]; omega
  have hR : (sig.take N).length = N := by rw [List.length_take, hsig]; decide
  refine (digest_same hs ha hR hP hroot hm).bind fun r _ ↦ ?_
  obtain ⟨index, indices⟩ := r
  refine (forsPkFromSig_same hs ha hP _ _ _ _).bind fun M0 hM0 ↦ ?_
  refine (verifyLayer_same hs ha hP index 0 hM0 5 _
    (by rw [List.length_take, List.length_drop, hsig]; decide)).bind fun r0 h0 ↦ ?_
  rcases r0 with _ | M1
  · exact Same.pure' trivial
  refine (verifyLayer_same hs ha hP index 1 (h0 M1 rfl) 5 _
    (by rw [List.length_take, List.length_drop, List.length_drop, hsig]; decide)).bind
    fun r1 h1 ↦ ?_
  rcases r1 with _ | M2
  · exact Same.pure' trivial
  refine (verifyLayer_same hs ha hP index 2 (h1 M2 rfl) 20 _
    (by rw [List.length_drop, List.length_drop, List.length_drop, hsig]; decide)).bind
    fun r2 _ ↦ ?_
  rcases r2 with _ | M3
  · exact Same.pure' trivial
  · exact Same.pure' trivial

end Blocks

end Off112

/-- Verification of any public key, message and signature (of any lengths) returns the same value
under two Keccak-256 functions that agree off 112-byte inputs, the second returning `32` bytes.
Verification makes no SHAKE256 call: nothing is assumed about SHAKE256. -/
theorem verify_eq {H H' : Spec.Hashes Id} (hs : ∀ x, (H'.keccak256 x).run.length = 32)
    (ha : ∀ x : Spec.Bytes, x.length ≠ 112 → (H.keccak256 x).run = (H'.keccak256 x).run)
    (pk m sig : Spec.Bytes) :
    (Spec.Gen.verify H pk m sig).run = (Spec.Gen.verify H' pk m sig).run :=
  (Off112.verify_same hs ha pk m sig).1

end leanSphincs.QuantumGame.Private
