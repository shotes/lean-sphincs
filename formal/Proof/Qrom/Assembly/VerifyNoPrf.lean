module

public import Proof.Qrom.Assembly.CoreGame
public import Proof.Quantum.InputCap.Agree

@[expose] public section

/-! # The verifier never reads the private PRF bases

`progHashes P T R` answers 112-byte Keccak inputs from the bases `R` and every other input by a
call. Every Keccak input of the byte verifier has another length, along every path and for every
key, message and signature (malformed ones included): the tweakable hash reads `20 + 22` bytes
before an input that is one or two values (`≤ 40` bytes), `40` WOTS+ values (`800` bytes) or a
multiple of `20` bytes (the FORS roots), the WOTS+C digits read at most `66` bytes and the message
digest `120`. So the verifier programs at two bases are the same program (`verify_no_prf`).

* `SameProg x y P`: `x = y` and every return value of `x` has property `P`, for any answers.
* `same_verify`: two Keccak programs that agree off `112`-byte inputs, with answers of at least
  `N` bytes there, give the same verifier program.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open _root_.Quantum _root_.Quantum.Qrom Stopped Spec Private
open Qrpm.Core (Prog)

section generic

variable {Q O α β γ : Type}

/-- Every return value of `x`, whatever the answers, has property `P`. -/
def RetAll : Prog Q O α → (α → Prop) → Prop
  | .pure a, P => P a
  | .call _ k, P => ∀ a, RetAll (k a) P

/-- The programs are equal and every return value has property `P`. -/
def SameProg (x y : Prog Q O α) (P : α → Prop) : Prop := x = y ∧ RetAll x P

theorem SameProg.pure {a : α} {P : α → Prop} (h : P a) :
    SameProg (Pure.pure a : Prog Q O α) (Pure.pure a) P := ⟨rfl, h⟩

theorem retAll_bind {x : Prog Q O α} {f g : α → Prog Q O β} {P : α → Prop} {R : β → Prop}
    (hx : RetAll x P) (hf : ∀ a, P a → SameProg (f a) (g a) R) :
    SameProg (x >>= f) (x >>= g) R := by
  induction x with
  | pure a => exact hf a hx
  | call q k ih =>
    have h := fun a ↦ ih a (hx a)
    exact ⟨congrArg (Prog.call q) (funext fun a ↦ (h a).1), fun a ↦ (h a).2⟩

theorem SameProg.bind {x y : Prog Q O α} {f g : α → Prog Q O β} {P : α → Prop} {R : β → Prop}
    (hx : SameProg x y P) (hf : ∀ a, P a → SameProg (f a) (g a) R) :
    SameProg (x >>= f) (y >>= g) R := by
  obtain ⟨rfl, hx⟩ := hx
  exact retAll_bind hx hf

theorem SameProg.map {x y : Prog Q O α} {P : α → Prop} {R : β → Prop} (f : α → β)
    (hx : SameProg x y P) (hf : ∀ a, P a → R (f a)) : SameProg (f <$> x) (f <$> y) R :=
  hx.bind (f := fun a ↦ Pure.pure (f a)) (g := fun a ↦ Pure.pure (f a)) fun a ha ↦
    SameProg.pure (hf a ha)

theorem SameProg.ite {c : Prop} [Decidable c] {x x' y y' : Prog Q O α} {P : α → Prop}
    (h : c → SameProg x y P) (h' : ¬c → SameProg x' y' P) :
    SameProg (if c then x else x') (if c then y else y') P := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact h hc
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact h' hc

theorem SameProg.mapM {f g : γ → Prog Q O β} (P : β → Prop) : ∀ l : List γ,
    (∀ a ∈ l, SameProg (f a) (g a) P) →
      SameProg (l.mapM f) (l.mapM g) fun bs ↦ bs.length = l.length ∧ ∀ b ∈ bs, P b
  | [], _ => by
    rw [List.mapM_nil, List.mapM_nil]
    exact SameProg.pure ⟨rfl, fun _ h ↦ by simp at h⟩
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun b hb ↦ ?_
    refine (SameProg.mapM P l fun b hb' ↦ h b (List.mem_cons_of_mem _ hb')).bind
      fun bs hbs ↦ SameProg.pure ⟨?_, ?_⟩
    · rw [List.length_cons, List.length_cons, hbs.1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hbs.2 x hx

theorem SameProg.foldlM {f g : β → γ → Prog Q O β} (I : β → Prop) : ∀ l : List γ,
    (∀ a ∈ l, ∀ s, I s → SameProg (f s a) (g s a) I) → ∀ s, I s →
      SameProg (l.foldlM f s) (l.foldlM g s) I
  | [], _, s, hs => by
    rw [List.foldlM_nil, List.foldlM_nil]
    exact SameProg.pure hs
  | a :: l, h, s, hs => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (h a List.mem_cons_self s hs).bind fun b hb ↦
      SameProg.foldlM I l (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) b hb

theorem flatten_length_of_eq {δ : Type} (n : ℕ) : ∀ l : List (List δ), (∀ x ∈ l, x.length = n) →
    l.flatten.length = l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
      flatten_length_of_eq n l fun x hx ↦ h x (List.mem_cons_of_mem _ hx), h a List.mem_cons_self,
      Nat.add_comm]

theorem same_climb {node₁ node₂ : ℕ → ℕ → Bytes → Prog Q O Bytes}
    (h : ∀ z i x, x.length ≤ 2 * N → SameProg (node₁ z i x) (node₂ z i x) fun y ↦ y.length = N)
    (value : Bytes) (index : ℕ) (path : List Bytes) (hv : value.length = N)
    (hp : ∀ s ∈ path, s.length ≤ N) :
    SameProg (Gen.climb node₁ value index path) (Gen.climb node₂ value index path)
      fun y ↦ y.length = N := by
  unfold Gen.climb
  exact SameProg.foldlM (fun y : Bytes ↦ y.length = N) path.zipIdx
    (fun p hp' v hv ↦ h _ _ _ (by
      have := hp p.1 (List.fst_mem_of_mem_zipIdx hp')
      split <;> rw [List.length_append] <;> omega)) value hv

end generic

/-! ### The verifier over two Keccak programs that agree off `112`-byte inputs -/

section verify

variable {Q O : Type} (H₁ H₂ : Hashes (Prog Q O))
  (hk : ∀ x : Bytes, x.length ≠ 112 →
    SameProg (H₁.keccak256 x) (H₂.keccak256 x) fun y ↦ N ≤ y.length)
include hk

theorem same_th (P a x : Bytes) (h : (P ++ a ++ x).length ≠ 112) :
    SameProg (Gen.th H₁ P a x) (Gen.th H₂ P a x) fun y ↦ y.length = N := by
  unfold Gen.th
  exact (hk _ h).map _ fun y hy ↦ by rw [List.length_take]; omega

theorem same_th_short (P a x : Bytes) (hP : P.length = N) (ha : a.length = 22)
    (hx : x.length ≤ 2 * N) :
    SameProg (Gen.th H₁ P a x) (Gen.th H₂ P a x) fun y ↦ y.length = N :=
  same_th H₁ H₂ hk P a x (by
    rw [List.length_append, List.length_append, ha, hP]
    simp only [N] at hx ⊢
    omega)

theorem same_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ)
    (hP : P.length = N) (hv : value.length = N) :
    SameProg (Gen.chain H₁ P layer tree leaf i value start stop)
      (Gen.chain H₂ P layer tree leaf i value start stop) fun y ↦ y.length = N := by
  unfold Gen.chain
  exact SameProg.foldlM (fun y : Bytes ↦ y.length = N) _
    (fun _ _ v hv ↦ same_th_short H₁ H₂ hk _ _ _ hP (adrs_length ..) (by omega)) value hv

theorem same_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) (hP : P.length = N)
    (hM : M.length = N) (hc : counter.length ≤ 4) :
    SameProg (Gen.digits H₁ P layer tree leaf M counter)
      (Gen.digits H₂ P layer tree leaf M counter) fun _ ↦ True := by
  unfold Gen.digits
  refine ((hk _ ?_).map (R := fun _ ↦ True) toNat fun _ _ ↦ trivial).bind fun _ _ ↦
    SameProg.pure trivial
  rw [List.length_append, List.length_append, List.length_append, adrs_length, hP, hM]
  simp only [N]
  omega

theorem same_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N) :
    SameProg (Gen.wotsPkFromSig H₁ P layer tree leaf M sig)
      (Gen.wotsPkFromSig H₂ P layer tree leaf M sig)
      fun r ↦ ∀ pk, r = some pk → pk.length = N := by
  unfold Gen.wotsPkFromSig
  refine (same_digits H₁ H₂ hk _ _ _ _ _ _ hP hM (by
    rw [List.length_take]; omega)).bind fun x _ ↦ ?_
  refine SameProg.ite (fun _ ↦ SameProg.pure fun _ h ↦ by cases h) fun _ ↦ ?_
  have hd : (sig.drop 4).length = V * N := by rw [List.length_drop, hs, Nat.add_sub_cancel_left]
  have hc := chunks_mem_length V N (by decide) _ hd
  have hcl := chunks_length V N (by decide) _ hd
  refine (SameProg.mapM (fun y : Bytes ↦ y.length = N) (chunks (sig.drop 4) N).zipIdx fun p hp ↦
    same_chain H₁ H₂ hk _ _ _ _ _ _ _ _ hP (hc _ (List.fst_mem_of_mem_zipIdx hp))).bind
    fun ends hends ↦ ?_
  refine (same_th H₁ H₂ hk P _ ends.flatten ?_).map some fun y hy pk h ↦ by
    cases h
    exact hy
  rw [List.length_append, List.length_append, adrs_length, flatten_length_of_eq N ends hends.2,
    hends.1, List.length_zipIdx, hcl, hP]
  decide

theorem same_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes)
    (hP : P.length = N) :
    SameProg (Gen.forsPkFromSig H₁ P tree leaf indices sig)
      (Gen.forsPkFromSig H₂ P tree leaf indices sig) fun y ↦ y.length = N := by
  unfold Gen.forsPkFromSig
  refine (SameProg.mapM (fun y : Bytes ↦ y.length = N) _ ?_).bind fun roots hroots ↦ ?_
  · rintro ⟨⟨s, opening⟩, c⟩ -
    refine (same_th_short H₁ H₂ hk _ _ _ hP (adrs_length ..) ?_).bind fun v hv ↦
      same_climb (fun _ _ x hx ↦ same_th_short H₁ H₂ hk _ _ x hP (adrs_length ..) hx)
        v _ _ hv (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)
    have := List.length_take_le N opening
    omega
  · refine same_th H₁ H₂ hk P _ roots.flatten ?_
    rw [List.length_append, List.length_append, adrs_length,
      flatten_length_of_eq N roots hroots.2, hP]
    simp only [N]
    omega

theorem same_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) (n : ℕ)
    (hP : P.length = N) (hM : M.length = N) (hs : sig.length = 4 + V * N + n * N) :
    SameProg (Gen.verifyLayer H₁ P index layer M sig) (Gen.verifyLayer H₂ P index layer M sig)
      fun r ↦ ∀ y, r = some y → y.length = N := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (same_wotsPkFromSig H₁ H₂ hk P layer tree leaf M _ hP hM (by
    rw [List.length_take, hs]; omega)).bind fun r hr ↦ ?_
  rcases r with _ | pk
  · exact SameProg.pure fun _ h ↦ by cases h
  · exact (same_climb (fun _ _ x hx ↦ same_th_short H₁ H₂ hk _ _ x hP (adrs_length ..) hx)
      pk _ _ (hr pk rfl) (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)).map some
        fun y hy z h ↦ by
          cases h
          exact hy

theorem same_digest (R P root m : Bytes) (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    SameProg (Gen.digest H₁ R P root m) (Gen.digest H₂ R P root m) fun _ ↦ True := by
  unfold Gen.digest
  refine (hk _ ?_).bind fun _ _ ↦ SameProg.pure trivial
  rw [List.length_append, List.length_append, List.length_append, List.length_append, hm,
    FRAME_length, hR, hP, hroot]
  decide

/-- **The verifier makes no `112`-byte Keccak call**: over two Keccak programs that agree off
`112`-byte inputs (with answers of at least `N` bytes there), it is the same program, for every
key, message and signature. -/
theorem same_verify (pk m sig : Bytes) :
    SameProg (Gen.verify H₁ pk m sig) (Gen.verify H₂ pk m sig) fun _ ↦ True := by
  unfold Gen.verify
  refine SameProg.ite (fun _ ↦ SameProg.pure trivial) fun hlen ↦ ?_
  simp only [not_or, not_not] at hlen
  obtain ⟨hpk, hm, hsig⟩ := hlen
  have hS : SIG = 20 + 17 * 11 * 20 + ((4 + 40 * 20 + 5 * 20) + (4 + 40 * 20 + 5 * 20) +
      (4 + 40 * 20 + 20 * 20)) := rfl
  have hP : (pk.take N).length = N := by rw [List.length_take, hpk]; omega
  have hroot : (pk.drop N).length = N := by rw [List.length_drop, hpk]; omega
  refine (same_digest H₁ H₂ hk _ _ _ _ (by rw [List.length_take, hsig, hS]; decide) hP hroot
    hm).bind fun r _ ↦ ?_
  obtain ⟨index, indices⟩ := r
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  refine (same_forsPkFromSig H₁ H₂ hk _ _ _ _ _ hP).bind fun M0 hM0 ↦ ?_
  refine (same_verifyLayer H₁ H₂ hk _ _ _ _ _ 5 hP hM0 ?_).bind fun r0 h0 ↦ ?_
  · simp only [List.length_take, List.length_drop, hsig, hS]; decide
  rcases r0 with _ | M1
  · exact SameProg.pure trivial
  refine (same_verifyLayer H₁ H₂ hk _ _ _ _ _ 5 hP (h0 M1 rfl) ?_).bind fun r1 h1 ↦ ?_
  · simp only [List.length_take, List.length_drop, hsig, hS]; decide
  rcases r1 with _ | M2
  · exact SameProg.pure trivial
  refine (same_verifyLayer H₁ H₂ hk _ _ _ _ _ 20 hP (h1 M2 rfl) ?_).bind fun r2 _ ↦ ?_
  · simp only [List.length_drop, hsig, hS]; decide
  rcases r2 with _ | M3
  · exact SameProg.pure trivial
  · exact SameProg.pure trivial

end verify

/-- Off `112`-byte inputs the hashes of `progHashes` are one call, of `32`-byte answers,
whatever the bases. -/
theorem same_keccak_progHashes (P : Word) (T : Table) (R R' : Bases) (x : Bytes)
    (hx : x.length ≠ 112) :
    SameProg ((progHashes P T R).keccak256 x) ((progHashes P T R').keccak256 x)
      fun y ↦ N ≤ y.length := by
  unfold progHashes
  dsimp only
  rw [ite_eq_right hx, ite_eq_right hx]
  refine ⟨rfl, fun y ↦ ?_⟩
  change N ≤ (digestBytes y).length
  rw [digestBytes, bytesLE, List.length_ofFn]
  decide

/-- **The verifier program does not depend on the PRF bases**, for every key, message and
signature. -/
theorem verify_no_prf (P : Word) (T : Table) (R R' : Bases) (pk m σ : Bytes) :
    Gen.verify (progHashes P T R) pk m σ = Gen.verify (progHashes P T R') pk m σ :=
  (same_verify _ _ (same_keccak_progHashes P T R R') pk m σ).1

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
