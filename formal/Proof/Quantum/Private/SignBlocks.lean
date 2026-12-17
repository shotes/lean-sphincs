module

public import Proof.Quantum.Games.Private

@[expose] public section

/-! The blocks of `Proof/Spec/Twin.lean` under `Matched` (the fields of `Matches` that do not
mention the PRF): at the seed `s` and the hashes `H` they
return the values of the same blocks at the seed `zeros` and the hashes `hashes G P k' T`, whose
values have the lengths the scheme expects. Every Keccak-256 input of these blocks has a length
other than `112`, and every SHAKE256 input is `P ‖ ADRS ‖ S` with an address other than the
key-generation address, read to at most one stream. -/

namespace leanSphincs.QuantumGame.Private

open Spec

/-- The conditions of `Matches` on the calls of signing other than the PRF call. -/
structure Matched (s : Seed) (H : Hashes Id) (G : Hash) (P : Word) (k' : Seed) (T : Table) :
    Prop where
  slots : ∀ i n, n ≤ 20480 → (H.shake256 (slotInput P s i) n).run = (T i).toList.take n
  same : ∀ x : Bytes, x.length ≠ 112 → (H.keccak256 x).run = G x
  length : ∀ x, (G x).length = 32

theorem Matches.matched {p : Profile} {s : Seed} {H : Hashes Id} {G : Hash} {P : Word}
    {k k' : Seed} {T : Table} (mh : Matches p s H G P k k' T) : Matched s H G P k' T :=
  ⟨mh.slots, mh.same, mh.length⟩

/-- Two computations of `Id` with one value, which satisfies `Q`. -/
abbrev Same {α : Type} (Q : α → Prop) (x y : Id α) : Prop := x = y ∧ Q y.run

namespace Same

variable {α β γ : Type} {Q : α → Prop} {R : β → Prop}

theorem pure' {a : α} (h : Q a) : Same Q (pure a) (pure a) := ⟨rfl, h⟩

theorem mono {x y : Id α} {Q' : α → Prop} (h : Same Q x y) (hQ : ∀ a, Q a → Q' a) :
    Same Q' x y :=
  ⟨h.1, hQ _ h.2⟩

theorem bind {x y : Id α} {f g : α → Id β} (hx : Same Q x y)
    (hf : ∀ a, Q a → Same R (f a) (g a)) : Same R (x >>= f) (y >>= g) := by
  obtain ⟨rfl, hq⟩ := hx
  exact hf _ hq

/-- A bind whose continuations read only the first `N` bytes of the first value. -/
theorem bind_take {x y : Id Bytes} {f g : Bytes → Id β} (hxy : x.run.take N = y.run.take N)
    (h : ∀ o o' : Bytes, o.take N = o'.take N → Same R (f o) (g o')) :
    Same R (x >>= f) (y >>= g) :=
  h _ _ hxy

theorem map {x y : Id α} (hx : Same Q x y) {f : α → β} (hf : ∀ a, Q a → R (f a)) :
    Same R (f <$> x) (f <$> y) := by
  obtain ⟨rfl, hq⟩ := hx
  exact ⟨rfl, hf _ hq⟩

theorem ite {c : Prop} {d : Decidable c} {x x' y y' : Id α} (h : c → Same Q x y)
    (h' : ¬c → Same Q x' y') : Same Q (if c then x else x') (if c then y else y') := by
  cases d with
  | isFalse hc => exact h' hc
  | isTrue hc => exact h hc

theorem mapM {f g : γ → Id β} : ∀ (l : List γ), (∀ a ∈ l, Same R (f a) (g a)) →
    Same (fun r ↦ r.length = l.length ∧ ∀ b ∈ r, R b) (l.mapM f) (l.mapM g)
  | [], _ => by
    simp only [List.mapM_nil]
    exact pure' ⟨rfl, by simp⟩
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact (h a List.mem_cons_self).bind fun b hb ↦
      (mapM l fun a ha ↦ h a (List.mem_cons_of_mem _ ha)).bind fun r hr ↦
        pure' ⟨by simp [hr.1], by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact hr.2 x hx⟩

theorem foldlM {f g : β → γ → Id β} (Inv : β → Prop) :
    ∀ (l : List γ) (s : β), (∀ a ∈ l, ∀ s, Inv s → Same Inv (f s a) (g s a)) → Inv s →
      Same Inv (l.foldlM f s) (l.foldlM g s)
  | [], s, _, hs => by
    simp only [List.foldlM_nil]
    exact pure' hs
  | a :: l, s, h, hs => by
    simp only [List.foldlM_cons]
    exact (h a List.mem_cons_self s hs).bind fun b hb ↦
      foldlM Inv l b (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) hb

end Same

/-! ### Lengths of looked-up values -/

theorem getD_len {l : List Bytes} (h : ∀ x ∈ l, x.length = N) (i : ℕ) :
    (l.getD i []).length = 0 ∨ (l.getD i []).length = N := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x =>
    rw [Option.getD_some]
    exact Or.inr (h x (List.mem_of_getElem? hi))

theorem getLastD_len {l : List (List Bytes)} (h : ∀ lv ∈ l, ∀ x ∈ lv, x.length = N) :
    ∀ x ∈ l.getLastD [], x.length = N := by
  intro x hx
  rcases List.mem_cons.mp (List.getLastD_mem_cons (l := l) (a := [])) with h0 | h0
  · rw [h0] at hx
    simp at hx
  · exact h _ h0 x hx

theorem getD_getD_len {l : List (List Bytes)} (h : ∀ lv ∈ l, ∀ x ∈ lv, x.length = N)
    (i j : ℕ) :
    ((l.getD i []).getD j []).length = 0 ∨ ((l.getD i []).getD j []).length = N := by
  refine getD_len (fun x hx ↦ ?_) j
  rw [List.getD_eq_getElem?_getD] at hx
  cases hi : l[i]? with
  | none => simp [hi] at hx
  | some lv =>
    rw [hi] at hx
    exact h lv (List.mem_of_getElem? hi) x hx

/-! ### Addresses -/

/-- An address of another type than the key-generation address. -/
theorem adrs_ne_keys {l t ty kp w2 w3 : ℕ} (h : be 1 ty ≠ be 1 KEYS) :
    adrs l t ty kp w2 w3 ≠ adrs 0 0 KEYS := by
  intro e
  unfold adrs at e
  have e1 := List.append_inj_left' e (by simp only [be_length])
  have e2 := List.append_inj_left' e1 (by simp only [be_length])
  have e3 := List.append_inj_left' e2 (by simp only [be_length])
  exact h (List.append_inj_right' e3 (by simp only [be_length]))

/-- The expansion slot of an address. -/
def slotOf (a : Bytes) (ha : a.length = 22) (hk : a ≠ adrs 0 0 KEYS) : Slot :=
  ⟨vec a ha, by simpa using hk⟩

theorem slotInput_slotOf (P : Word) (s : Seed) {a : Bytes} (ha : a.length = 22)
    (hk : a ≠ adrs 0 0 KEYS) : slotInput P s (slotOf a ha hk) = P.toList ++ a ++ s.toList := by
  simp [slotInput, slotOf]

/-! ### The blocks -/

section Blocks

variable {s : Seed} {H : Hashes Id} {G : Hash} {P : Word} {k' : Seed}
  {T : Table}

/-- A Keccak-256 call of another length than the PRF input. -/
theorem Matched.keccak_eq (mh : Matched s H G P k' T) {x : Bytes} (hx : x.length ≠ 112) :
    Same (fun r ↦ r.length = 32) (H.keccak256 x) ((hashes G P k' T).keccak256 x) :=
  ⟨mh.same x hx, mh.length x⟩

/-- A SHAKE256 call `P ‖ ADRS ‖ S` reads the stream of the address. -/
theorem Matched.shake_eq (mh : Matched s H G P k' T) {a : Bytes} {n : ℕ}
    (ha : a.length = 22) (hk : a ≠ adrs 0 0 KEYS) (hn : n ≤ 20480) :
    Same (fun o ↦ o.length = n) (H.shake256 (P.toList ++ a ++ s.toList) n)
      ((hashes G P k' T).shake256 (P.toList ++ a ++ zeros.toList) n) := by
  rw [← slotInput_slotOf P s ha hk, ← slotInput_slotOf P zeros ha hk]
  exact ⟨(mh.slots _ n hn).trans (expansion_slot P k' T zeros _ hn).symm, length_resize _ _⟩

theorem Matched.th_eq (mh : Matched s H G P k' T) {Q a x : Bytes} (hQ : Q.length = N)
    (ha : a.length = 22) (hx : x.length ≠ 70) :
    Same (fun r ↦ r.length = N) (Gen.th H Q a x) (Gen.th (hashes G P k' T) Q a x) := by
  have h : (Q ++ a ++ x).length ≠ 112 := by
    simp only [List.length_append, hQ, ha]
    have : N = 20 := rfl
    omega
  unfold Gen.th
  exact (mh.keccak_eq h).map fun r hr ↦ by rw [List.length_take, hr]; decide

theorem Matched.secrets_eq (mh : Matched s H G P k' T) {a : Bytes} {count : ℕ}
    (ha : a.length = 22) (hk : a ≠ adrs 0 0 KEYS) (hc : count * N ≤ 20480) :
    Same (fun r ↦ ∀ x ∈ r, x.length = N) (Gen.secrets H P.toList s.toList count a)
      (Gen.secrets (hashes G P k' T) P.toList zeros.toList count a) := by
  unfold Gen.secrets
  exact (mh.shake_eq ha hk hc).map fun o ho ↦ chunks_mem_length count N (by decide) o ho

theorem Matched.chain_eq (mh : Matched s H G P k' T) {v : Bytes} (hv : v.length = N)
    (l t leaf i st sp : ℕ) :
    Same (fun r ↦ r.length = N) (Gen.chain H P.toList l t leaf i v st sp)
      (Gen.chain (hashes G P k' T) P.toList l t leaf i v st sp) :=
  Same.foldlM _ _ _ (fun _ _ x hx ↦
    mh.th_eq (Vector.length_toList) (adrs_length ..) (by rw [hx]; decide)) hv

theorem Matched.digits_eq (mh : Matched s H G P k' T) {M c : Bytes} (hM : M.length ≤ N)
    (hc : c.length = 4) (l t leaf : ℕ) :
    Same (fun _ ↦ True) (Gen.digits H P.toList l t leaf M c)
      (Gen.digits (hashes G P k' T) P.toList l t leaf M c) := by
  have h : (P.toList ++ adrs l t ENCODING leaf ++ M ++ c).length ≠ 112 := by
    simp only [List.length_append, adrs_length, Vector.length_toList, hc]
    have : N = 20 := rfl
    omega
  unfold Gen.digits
  exact ((mh.keccak_eq h).map (R := fun _ ↦ True) fun _ _ ↦ trivial).bind fun _ _ ↦
    Same.pure' trivial

theorem Matched.wotsSecrets_eq (mh : Matched s H G P k' T) (l t leaf : ℕ) :
    Same (fun r ↦ ∀ x ∈ r, x.length = N) (Gen.wotsSecrets H P.toList s.toList l t leaf)
      (Gen.wotsSecrets (hashes G P k' T) P.toList zeros.toList l t leaf) :=
  mh.secrets_eq (adrs_length ..) (adrs_ne_keys (by decide)) (by decide)

theorem Matched.wotsPk_eq (mh : Matched s H G P k' T) (l t leaf : ℕ) :
    Same (fun r ↦ r.length = N) (Gen.wotsPk H P.toList s.toList l t leaf)
      (Gen.wotsPk (hashes G P k' T) P.toList zeros.toList l t leaf) := by
  unfold Gen.wotsPk
  refine (mh.wotsSecrets_eq l t leaf).bind fun st hst ↦ ?_
  refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) st.zipIdx fun q hq ↦ ?_).bind
    fun ends he ↦ ?_
  · obtain ⟨v, i⟩ := q
    exact mh.chain_eq (hst v (List.fst_mem_of_mem_zipIdx hq)) _ _ _ _ _ _
  · refine mh.th_eq (Vector.length_toList) (adrs_length ..) ?_
    rw [flatten_length_const N _ he.2]
    show ends.length * 20 ≠ 70
    omega

theorem Matched.wotsCounter_eq (mh : Matched s H G P k' T) {M : Bytes} (hM : M.length ≤ N)
    (l t leaf : ℕ) : ∀ attempts c, Same (fun _ ↦ True)
      (Gen.wotsCounter H P.toList l t leaf M attempts c)
      (Gen.wotsCounter (hashes G P k' T) P.toList l t leaf M attempts c)
  | 0, _ => Same.pure' trivial
  | attempts + 1, c => by
    rw [Gen.wotsCounter, Gen.wotsCounter]
    exact (mh.digits_eq hM (be_length ..) l t leaf).bind fun _ _ ↦
      Same.ite (fun _ ↦ Same.pure' trivial)
        (fun _ ↦ Matched.wotsCounter_eq mh hM l t leaf attempts (c + 1))

theorem Matched.wotsSign_eq (mh : Matched s H G P k' T) {M : Bytes} (hM : M.length ≤ N)
    (l t leaf : ℕ) :
    Same (fun _ ↦ True) (Gen.wotsSign H P.toList s.toList l t leaf M)
      (Gen.wotsSign (hashes G P k' T) P.toList zeros.toList l t leaf M) := by
  unfold Gen.wotsSign
  refine (mh.wotsCounter_eq hM l t leaf _ _).bind fun r _ ↦ ?_
  rcases r with _ | ⟨c, x⟩
  · exact Same.pure' trivial
  · refine (mh.wotsSecrets_eq l t leaf).bind fun st hst ↦ ?_
    refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) st.zipIdx fun q hq ↦ ?_).bind
      fun _ _ ↦ Same.pure' trivial
    obtain ⟨v, i⟩ := q
    exact mh.chain_eq (hst v (List.fst_mem_of_mem_zipIdx hq)) _ _ _ _ _ _

theorem Matched.treeNode_eq (mh : Matched s H G P k' T) (l t : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Same (fun r ↦ r.length = N) (Gen.treeNode H P.toList l t z i x)
        (Gen.treeNode (hashes G P k' T) P.toList l t z i x) :=
  fun _ _ _ hx ↦ mh.th_eq (Vector.length_toList) (adrs_length ..)
    (by have : N = 20 := rfl; omega)

theorem Matched.forsNode_eq (mh : Matched s H G P k' T) (t leaf c : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Same (fun r ↦ r.length = N) (Gen.forsNode H P.toList t leaf c z i x)
        (Gen.forsNode (hashes G P k' T) P.toList t leaf c z i x) :=
  fun _ _ _ hx ↦ mh.th_eq (Vector.length_toList) (adrs_length ..)
    (by have : N = 20 := rfl; omega)

end Blocks

/-- The levels of a tree over leaves of `N` bytes, under node functions of one value of `N`
bytes on at most two hash values. -/
theorem merkle_eq {node node' : ℕ → ℕ → Bytes → Id Bytes}
    (hn : ∀ z i x, x.length ≤ 2 * N → Same (fun r ↦ r.length = N) (node z i x) (node' z i x)) :
    ∀ (height : ℕ) (leaves : List Bytes), (∀ x ∈ leaves, x.length = N) →
      Same (fun levels : List (List Bytes) ↦ ∀ lv ∈ levels, ∀ x ∈ lv, x.length = N)
        (Gen.merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, leaves, h => Same.pure' (by simpa using h)
  | height + 1, leaves, h => by
    rw [Gen.merkle, Gen.merkle]
    refine (merkle_eq hn height leaves h).bind fun levels hl ↦ ?_
    have hlow := getLastD_len hl
    refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) _ fun i _ ↦ hn _ _ _ ?_).bind
      fun high hh ↦ Same.pure' ?_
    · rw [List.length_append]
      have := getD_len hlow (2 * i)
      have := getD_len hlow (2 * i + 1)
      omega
    · intro lv hlv x hx
      rcases List.mem_append.mp hlv with h1 | h1
      · exact hl lv h1 x hx
      · rw [List.mem_singleton] at h1
        subst h1
        exact hh.2 x hx

section Fors

variable {s : Seed} {H : Hashes Id} {G : Hash} {P : Word} {k' : Seed}
  {T : Table}

theorem Matched.forsSign_eq (mh : Matched s H G P k' T) (tree leaf : ℕ) (indices : List ℕ) :
    Same (fun r : Bytes × Bytes ↦ r.1.length = N)
      (Gen.forsSign H P.toList s.toList tree leaf indices)
      (Gen.forsSign (hashes G P k' T) P.toList zeros.toList tree leaf indices) := by
  unfold Gen.forsSign
  refine (Same.foldlM (fun r : Bytes × Bytes ↦ r.1.length % 20 = 0) indices.zipIdx ([], [])
    (fun q _ rs hrs ↦ ?_) rfl).bind fun rs hr ↦ ?_
  · obtain ⟨si, c⟩ := q
    obtain ⟨roots, sig⟩ := rs
    have hroots : roots.length % 20 = 0 := hrs
    refine (mh.secrets_eq (adrs_length ..) (adrs_ne_keys (by decide)) (by decide)).bind
      fun sk hsk ↦ ?_
    refine (Same.mapM (R := fun b : Bytes ↦ b.length = N) sk.zipIdx fun q hq ↦ ?_).bind
      fun leaves hl ↦ ?_
    · obtain ⟨x, j⟩ := q
      refine mh.forsNode_eq tree leaf c _ _ _ ?_
      rw [hsk x (List.fst_mem_of_mem_zipIdx hq)]
      omega
    · refine (merkle_eq (mh.forsNode_eq tree leaf c) A leaves hl.2).bind
        fun levels hlev ↦ Same.pure' ?_
      have := getD_getD_len hlev A 0
      have : N = 20 := rfl
      show (roots ++ (levels.getD A []).getD 0 []).length % 20 = 0
      rw [List.length_append]
      omega
  · obtain ⟨roots, sig⟩ := rs
    have hroots : roots.length % 20 = 0 := hr
    exact (mh.th_eq (Vector.length_toList) (adrs_length ..) (by omega)).bind fun _ hk ↦
      Same.pure' hk

theorem Matched.digest_eq (mh : Matched s H G P k' T) {R Q root m : Bytes}
    (hR : R.length = N) (hQ : Q.length = N) (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    Same (fun _ ↦ True) (Gen.digest H R Q root m) (Gen.digest (hashes G P k' T) R Q root m) := by
  have h : (R ++ Q ++ root ++ FRAME ++ m).length ≠ 112 := by
    simp only [List.length_append, FRAME_length, hR, hQ, hroot, hm]
    decide
  unfold Gen.digest
  exact (mh.keccak_eq h).bind fun _ _ ↦ Same.pure' trivial

end Fors

end leanSphincs.QuantumGame.Private
