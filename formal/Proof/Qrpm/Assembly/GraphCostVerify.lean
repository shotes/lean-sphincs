module

public import Proof.Qrpm.Assembly.CoreHonest
public import Proof.Qrpm.Assembly.CoreRead
public import Proof.Qrom.Assembly.EventVerify

@[expose] public section

/-!
# The verifier program makes at most `920` permutation calls on every path

`PathCost x n P`: every path of the classical program `x` makes at most `n` calls and ends in a
value with property `P`, whatever the answers (`PathCost.within`). Keccak-256 of `n` bytes is
`⌊n / 136⌋ + 1` calls of the permutation (`pathCost_keccakProg`), and the private hashes answer
112-byte inputs with no call (`pathCost_hashesP`). Along every path of the byte verifier only the
lengths of its inputs matter, and those are bounded through the `take N` of the tweakable hash,
for any answers, consistent or not: `1` digest call, `190` FORS calls and `233 + 5`, `233 + 5`,
`233 + 20` calls in the three layers (one encoding call, `225` chain steps, `7` blocks of the WOTS+C
key compression).

* `within_verifyProg`: `Within (verifyProg P T pk f) 920`, for every key and every forgery,
  malformed bytes included.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphCost

open Spec Model Private Core

/-! ### Costs along every path -/

section path

variable {Q O α β γ : Type}

/-- Every path of `x` makes at most `n` calls and ends in a value with property `P`. -/
def PathCost : Prog Q O α → ℕ → (α → Prop) → Prop
  | .pure a, _, P => P a
  | .call _ _, 0, _ => False
  | .call _ k, n + 1, P => ∀ a, PathCost (k a) n P

theorem PathCost.within {x : Prog Q O α} {n : ℕ} {P : α → Prop} (h : PathCost x n P) :
    Within x n := by
  induction x generalizing n with
  | pure => trivial
  | call q k ih =>
    cases n with
    | zero => exact h.elim
    | succ n => exact fun a ↦ ih a (h a)

theorem PathCost.mono {x : Prog Q O α} {n n' : ℕ} {P P' : α → Prop} (h : PathCost x n P)
    (hn : n ≤ n') (hP : ∀ a, P a → P' a) : PathCost x n' P' := by
  induction x generalizing n n' with
  | pure a => exact hP a h
  | call q k ih =>
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases n' with
      | zero => omega
      | succ n' => exact fun a ↦ ih a (h a) (by omega)

theorem PathCost.le {x : Prog Q O α} {n n' : ℕ} {P : α → Prop} (h : PathCost x n P)
    (hn : n ≤ n') : PathCost x n' P :=
  h.mono hn fun _ h ↦ h

theorem PathCost.pure {a : α} {n : ℕ} {P : α → Prop} (h : P a) :
    PathCost (Pure.pure a : Prog Q O α) n P := h

theorem PathCost.bind {x : Prog Q O α} {f : α → Prog Q O β} {n m : ℕ} {P : α → Prop}
    {R : β → Prop} (hx : PathCost x n P) (hf : ∀ a, P a → PathCost (f a) m R) :
    PathCost (x >>= f) (n + m) R := by
  induction x generalizing n with
  | pure a => exact (hf a hx).le (Nat.le_add_left m n)
  | call q k ih =>
    cases n with
    | zero => exact hx.elim
    | succ n =>
      rw [show n + 1 + m = n + m + 1 by omega]
      exact fun a ↦ ih a (hx a)

theorem PathCost.map {x : Prog Q O α} {n : ℕ} {P : α → Prop} {R : β → Prop} (f : α → β)
    (hx : PathCost x n P) (hf : ∀ a, P a → R (f a)) : PathCost (f <$> x) n R :=
  hx.bind (f := fun a ↦ (Pure.pure (f a) : Prog Q O β)) (m := 0) fun a ha ↦ hf a ha

theorem PathCost.ite {c : Prop} {_ : Decidable c} {x x' : Prog Q O α} {n : ℕ} {P : α → Prop}
    (h : c → PathCost x n P) (h' : ¬c → PathCost x' n P) :
    PathCost (if c then x else x') n P := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- `List.mapM` with a cost per element: the costs add, and the values keep the length. -/
theorem PathCost.mapM {f : γ → Prog Q O β} (c : γ → ℕ) (P : β → Prop) : ∀ l : List γ,
    (∀ a ∈ l, PathCost (f a) (c a) P) →
      PathCost (l.mapM f) (l.map c).sum fun bs ↦ bs.length = l.length ∧ ∀ b ∈ bs, P b
  | [], _ => by
    rw [List.mapM_nil]
    exact PathCost.pure ⟨rfl, fun _ h ↦ by simp at h⟩
  | a :: l, h => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons]
    refine (h a List.mem_cons_self).bind fun b hb ↦ ?_
    refine ((PathCost.mapM c P l fun b hb' ↦ h b (List.mem_cons_of_mem _ hb')).bind (m := 0)
      fun bs hbs ↦ PathCost.pure (n := 0) ⟨?_, ?_⟩).le (Nat.add_zero _).le
    · rw [List.length_cons, List.length_cons, hbs.1]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hbs.2 x hx

/-- `List.foldlM` with one cost per element, under an invariant. -/
theorem PathCost.foldlM {f : β → γ → Prog Q O β} {k : ℕ} (I : β → Prop) : ∀ l : List γ,
    (∀ a ∈ l, ∀ s, I s → PathCost (f s a) k I) → ∀ s, I s →
      PathCost (l.foldlM f s) (l.length * k) I
  | [], _, s, hs => by
    rw [List.foldlM_nil]
    exact PathCost.pure hs
  | a :: l, h, s, hs => by
    rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (l.length * k) k]
    exact (h a List.mem_cons_self s hs).bind fun b hb ↦
      PathCost.foldlM I l (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) b hb

theorem flatten_length_le {α : Type} (n : ℕ) : ∀ l : List (List α), (∀ x ∈ l, x.length ≤ n) →
    l.flatten.length ≤ l.length * n
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := flatten_length_le n l fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    omega

end path

/-! ### Keccak-256 by permutation calls -/

theorem pathCost_query {Q O : Type} (q : Q) :
    PathCost (Prog.query q : Prog Q O O) 1 fun _ ↦ True :=
  fun _ ↦ trivial

theorem pathCost_absorbWith (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
    PathCost (Keccak.absorbWith (Prog.query : KeccakState → PermProg KeccakState) first n s d)
      (n + 1) fun _ ↦ True
  | 0, _, _ => by
    rw [Keccak.absorbWith]
    exact pathCost_query _
  | n + 1, s, d => by
    rw [Keccak.absorbWith, show n + 1 + 1 = 1 + (n + 1) by omega]
    exact PathCost.bind (P := fun _ ↦ True) (pathCost_query _) fun _ _ ↦
      pathCost_absorbWith first n _ _

/-- **Keccak-256 of `n` bytes is `⌊n / 136⌋ + 1` permutation calls** on every path. -/
theorem pathCost_keccakProg (data : Bytes) :
    PathCost (keccakProg data) (data.length / 136 + 1) fun _ ↦ True := by
  unfold keccakProg Keccak.keccak256With
  exact PathCost.map (P := fun _ ↦ True) _ (PathCost.bind (P := fun _ ↦ True) (m := 0)
    (pathCost_absorbWith _ _ _ _) fun _ _ ↦ PathCost.pure trivial) fun _ _ ↦ trivial

/-- The private hashes: `112`-byte inputs make no call. -/
theorem pathCost_hashesP (R : Bases) (P : Word) (T : Table) (x : Bytes) :
    PathCost ((hashesP R P T).keccak256 x) (x.length / 136 + 1) fun _ ↦ True := by
  unfold hashesP
  dsimp only
  split
  · exact PathCost.pure trivial
  · exact pathCost_keccakProg x

/-! ### The verifier over any hashes with these costs -/

section verify

variable {Q O : Type} (H : Hashes (Prog Q O))
  (hk : ∀ x, PathCost (H.keccak256 x) (x.length / 136 + 1) fun _ ↦ True)
include hk

theorem pathCost_th (P a x : Bytes) {L : ℕ} (hL : (P ++ a ++ x).length ≤ L) :
    PathCost (Gen.th H P a x) (L / 136 + 1) fun y ↦ y.length ≤ N := by
  unfold Gen.th
  exact (PathCost.map (R := fun y : Bytes ↦ y.length ≤ N) (fun y : Bytes ↦ y.take N) (hk _)
    fun y _ ↦ List.length_take_le N y).le (Nat.add_le_add_right (Nat.div_le_div_right hL) 1)

/-- One call for an input of at most two values. -/
theorem pathCost_th_short (P a x : Bytes) (hP : P.length ≤ N) (ha : a.length = 22)
    (hx : x.length ≤ 2 * N) : PathCost (Gen.th H P a x) 1 fun y ↦ y.length ≤ N :=
  (pathCost_th H hk P a x (L := 82) (by
    simp only [List.length_append, ha]
    simp only [N] at hP hx
    omega)).le (by decide)

theorem pathCost_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ)
    (hP : P.length ≤ N) (hv : value.length ≤ N) :
    PathCost (Gen.chain H P layer tree leaf i value start stop) (stop - start)
      fun y ↦ y.length ≤ N := by
  unfold Gen.chain
  have h := PathCost.foldlM (k := 1) (I := fun y : Bytes ↦ y.length ≤ N)
    (f := fun v j ↦ Gen.th H P (adrs layer tree CHAIN leaf i j) v) (List.range' start (stop - start))
    (fun _ _ v hv ↦ pathCost_th_short H hk _ _ _ hP (adrs_length ..) (by omega)) value hv
  rwa [List.length_range', Nat.mul_one] at h

theorem pathCost_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) (hP : P.length ≤ N)
    (hM : M.length ≤ N) (hc : counter.length ≤ 4) :
    PathCost (Gen.digits H P layer tree leaf M counter) 1
      fun x ↦ x.length = V ∧ ∀ a ∈ x, a ≤ 15 := by
  unfold Gen.digits
  refine ((((hk _).map (R := fun _ ↦ True) toNat fun _ _ ↦ trivial).le (n' := 1) ?_).bind
    (m := 0) fun h _ ↦
    PathCost.pure ⟨by simp, ?_⟩).le le_rfl
  · rw [List.length_append, List.length_append, List.length_append, adrs_length]
    simp only [N] at hP hM
    omega
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem pathCost_climb {node : ℕ → ℕ → Bytes → Prog Q O Bytes}
    (h : ∀ z i x, x.length ≤ 2 * N → PathCost (node z i x) 1 fun y ↦ y.length ≤ N)
    (value : Bytes) (index : ℕ) (path : List Bytes) (hv : value.length ≤ N)
    (hp : ∀ s ∈ path, s.length ≤ N) :
    PathCost (Gen.climb node value index path) path.length fun y ↦ y.length ≤ N := by
  unfold Gen.climb
  have := PathCost.foldlM (k := 1) (I := fun y : Bytes ↦ y.length ≤ N)
    (f := fun value (p : Bytes × ℕ) ↦ node (p.2 + 1) (index / 2 ^ (p.2 + 1))
      (if index / 2 ^ p.2 % 2 = 0 then value ++ p.1 else p.1 ++ value)) path.zipIdx
    (fun p hp' v hv ↦ h _ _ _ (by
      have := hp p.1 (List.fst_mem_of_mem_zipIdx hp')
      split <;> rw [List.length_append] <;> omega)) value hv
  rwa [List.length_zipIdx, Nat.mul_one] at this

theorem pathCost_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes)
    (hP : P.length ≤ N) (hM : M.length ≤ N) (hs : sig.length ≤ 4 + V * N) :
    PathCost (Gen.wotsPkFromSig H P layer tree leaf M sig) (1 + (225 + 7))
      fun r ↦ ∀ pk, r = some pk → pk.length ≤ N := by
  unfold Gen.wotsPkFromSig
  refine (pathCost_digits H hk _ _ _ _ _ _ hP hM (by
    rw [List.length_take]; exact Nat.min_le_left _ _)).bind fun x ⟨hxl, hx⟩ ↦ ?_
  refine PathCost.ite (fun _ ↦ PathCost.pure fun _ h ↦ by cases h) fun hsum ↦ ?_
  have hsum : x.sum = T := not_not.mp hsum
  have hcl : (chunks (sig.drop 4) N).length ≤ V :=
    leanSphincs.Quantum.InputCap.chunks_length_le (by decide)
      (by rw [List.length_drop]; omega)
  have hch := PathCost.mapM (f := fun p : Bytes × ℕ ↦ Gen.chain H P layer tree leaf p.2 p.1
      (x.getD p.2 0) (W - 1)) (fun p ↦ W - 1 - x.getD p.2 0) (fun y : Bytes ↦ y.length ≤ N)
    (chunks (sig.drop 4) N).zipIdx fun p hp ↦ pathCost_chain H hk _ _ _ _ _ _ _ _ hP
      (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _ _ (List.fst_mem_of_mem_zipIdx hp))
  have hsumle : (((chunks (sig.drop 4) N).zipIdx).map fun p ↦ W - 1 - x.getD p.2 0).sum ≤ 225 := by
    have e := Qrom.Assembly.sum_zipIdx_snd (fun i ↦ W - 1 - x.getD i 0) (chunks (sig.drop 4) N) 0
    rw [List.range'_eq_map_range] at e
    simp only [Nat.zero_add, List.map_id'] at e
    have hfull := verify_sum_sub x hx
    have hmono := Qrom.Assembly.sum_range_le (fun i ↦ 15 - x.getD i 0) (hxl ▸ hcl)
    rw [hxl, hsum] at hfull
    have hW : W - 1 = 15 := rfl
    simp only [hW] at e ⊢
    have : (List.zipIdx (chunks (List.drop 4 sig) N)) = (chunks (List.drop 4 sig) N).zipIdx 0 := rfl
    rw [this, e]
    have hV : V * 15 = 600 := rfl
    have hT : T = 375 := rfl
    rw [hxl] at hmono
    omega
  refine (hch.le hsumle).bind fun ends hends ↦ ?_
  refine (pathCost_th H hk P (adrs layer tree WOTS_PK leaf) ends.flatten (L := 842) ?_).map
    (R := fun r ↦ ∀ pk, r = some pk → pk.length ≤ N) some fun y hy pk h ↦ by
      cases h
      exact hy
  have hf := flatten_length_le N ends hends.2
  rw [hends.1, List.length_zipIdx] at hf
  rw [List.length_append, List.length_append, adrs_length]
  have := Nat.mul_le_mul_right N hcl
  simp only [N, V] at hP hf this ⊢
  omega

theorem pathCost_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes)
    (hP : P.length ≤ N) (hi : indices.length = K) :
    PathCost (Gen.forsPkFromSig H P tree leaf indices sig) (K * (A + 1) + 3)
      fun y ↦ y.length ≤ N := by
  unfold Gen.forsPkFromSig
  have hm := PathCost.mapM (f := fun p : (ℕ × Bytes) × ℕ ↦ do
      let leafHash ← Gen.forsNode H P tree leaf p.2 0 p.1.1 (p.1.2.take N)
      Gen.climb (Gen.forsNode H P tree leaf p.2) leafHash p.1.1 (chunks (p.1.2.drop N) N))
    (fun _ ↦ A + 1) (fun y : Bytes ↦ y.length ≤ N) (indices.zip (chunks sig ((A + 1) * N))).zipIdx
    fun p hp ↦ by
      have hop : p.1.2.length ≤ (A + 1) * N :=
        leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) sig _
          (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)).2
      have hc : (chunks (p.1.2.drop N) N).length ≤ A :=
        leanSphincs.Quantum.InputCap.chunks_length_le (by decide) (by
          rw [List.length_drop]
          rw [Nat.add_one_mul] at hop
          omega)
      rw [Nat.add_comm]
      refine (pathCost_th_short H hk _ _ _ hP (adrs_length ..) ?_).bind fun v hv ↦
        (pathCost_climb H hk (fun _ _ x hx ↦ pathCost_th_short H hk _ _ x hP (adrs_length ..) hx)
          v _ _ hv (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)).le hc
      have := List.length_take_le N p.1.2
      omega
  have hl : (indices.zip (chunks sig ((A + 1) * N))).zipIdx.length ≤ K := by
    rw [List.length_zipIdx, List.length_zip, hi]
    exact Nat.min_le_left _ _
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at hm
  refine (hm.le (Nat.mul_le_mul_right _ hl)).bind fun roots hroots ↦
    (pathCost_th H hk P _ roots.flatten (L := 382) ?_).le (by decide)
  have hf := flatten_length_le N roots hroots.2
  rw [hroots.1] at hf
  have := Nat.mul_le_mul_right N hl
  rw [List.length_append, List.length_append, adrs_length]
  simp only [N, K] at hP hf this ⊢
  omega

theorem pathCost_digest (R P root m : Bytes) (hR : R.length ≤ N) (hP : P.length ≤ N)
    (hroot : root.length ≤ N) (hm : m.length = MSG_LEN) :
    PathCost (Gen.digest H R P root m) 1 fun r ↦ r.2.length = K := by
  unfold Gen.digest
  refine (((hk _).le (n' := 1) ?_).bind (m := 0) fun d _ ↦ PathCost.pure (by simp)).le le_rfl
  rw [List.length_append, List.length_append, List.length_append, List.length_append, hm,
    FRAME_length]
  simp only [N, MSG_LEN] at hR hP hroot ⊢
  omega

theorem pathCost_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) (n : ℕ)
    (hP : P.length ≤ N) (hM : M.length ≤ N) (hs : sig.length ≤ 4 + V * N + n * N) :
    PathCost (Gen.verifyLayer H P index layer M sig) (1 + (225 + 7) + n)
      fun r ↦ ∀ y, r = some y → y.length ≤ N := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (pathCost_wotsPkFromSig H hk P layer tree leaf M _ hP hM (by
    rw [List.length_take]; exact Nat.min_le_left _ _)).bind fun r hr ↦ ?_
  rcases r with _ | pk
  · exact PathCost.pure fun _ h ↦ by cases h
  · refine ((pathCost_climb H hk (fun _ _ x hx ↦ pathCost_th_short H hk _ _ x hP (adrs_length ..) hx)
      pk _ _ (hr pk rfl) (leanSphincs.Quantum.InputCap.chunks_mem_le (by decide) _)).map
        (R := fun r ↦ ∀ y, r = some y → y.length ≤ N) some fun y hy z h ↦ by
          cases h
          exact hy).le ?_
    exact leanSphincs.Quantum.InputCap.chunks_length_le (by decide) (by
      rw [List.length_drop]; omega)

/-- **Every path of the verifier makes at most `920` permutation calls.** -/
theorem pathCost_verify (pk m sig : Bytes) :
    PathCost (Gen.verify H pk m sig) 920 fun _ ↦ True := by
  unfold Gen.verify
  refine PathCost.ite (fun _ ↦ PathCost.pure trivial) fun hlen ↦ ?_
  simp only [not_or, not_not] at hlen
  obtain ⟨hpk, hm, hsig⟩ := hlen
  have hS : SIG = 20 + 17 * 11 * 20 + ((4 + 40 * 20 + 5 * 20) + (4 + 40 * 20 + 5 * 20) +
      (4 + 40 * 20 + 20 * 20)) := rfl
  have hP : (pk.take N).length ≤ N := List.length_take_le _ _
  have hroot : (pk.drop N).length ≤ N := by rw [List.length_drop, hpk]; omega
  refine PathCost.le (n := 1 + 919) ?_ le_rfl
  refine PathCost.bind (pathCost_digest H hk _ _ _ _ (List.length_take_le _ _) hP hroot hm)
    fun r hi ↦ ?_
  obtain ⟨index, indices⟩ := r
  dsimp only at hi ⊢
  rcases position index 0 with ⟨tree, leaf⟩
  refine PathCost.le (n := K * (A + 1) + 3 + 729) ?_ (by decide)
  refine PathCost.bind (pathCost_forsPkFromSig H hk _ _ _ _ _ hP hi) fun M0 hM0 ↦ ?_
  refine PathCost.le (n := 1 + (225 + 7) + 5 + 491) ?_ (by decide)
  refine PathCost.bind (pathCost_verifyLayer H hk _ _ _ _ _ 5 hP hM0 (by
    rw [List.length_take]; exact Nat.min_le_left _ _)) fun r0 h0 ↦ ?_
  rcases r0 with _ | M1
  · exact PathCost.pure trivial
  refine PathCost.le (n := 1 + (225 + 7) + 5 + 253) ?_ (by decide)
  refine PathCost.bind (pathCost_verifyLayer H hk _ _ _ _ _ 5 hP (h0 M1 rfl) (by
    rw [List.length_take]; exact Nat.min_le_left _ _)) fun r1 h1 ↦ ?_
  rcases r1 with _ | M2
  · exact PathCost.pure trivial
  refine PathCost.le (n := 1 + (225 + 7) + 20 + 0) ?_ (by decide)
  refine PathCost.bind (pathCost_verifyLayer H hk _ _ _ _ _ 20 hP (h1 M2 rfl) (by
    simp only [List.length_drop, hsig, hS]; decide)) fun r2 _ ↦ ?_
  rcases r2 with _ | M3
  · exact PathCost.pure trivial
  · exact PathCost.pure trivial

end verify

/-- **The verifier program makes at most `920` permutation calls on every path**, for every
key and every forgery. -/
theorem within_verifyProg (P : Word) (T : Table) (pk : Bytes) (f : F) :
    Within (verifyProg P T pk f) 920 :=
  (pathCost_verify _ (pathCost_hashesP Stopped.zeroBases P T) pk f.1.toList f.2).within

end leanSphincs.QuantumGame.Qrpm.GraphCost
