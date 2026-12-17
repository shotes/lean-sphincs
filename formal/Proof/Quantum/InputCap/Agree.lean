module

public import Proof.Spec.CountBlocks

@[expose] public section

/-!
# Every hash input of leanSPHINCS has at most 842 bytes

Key generation, signing and verification (`Proof/Spec/Twin.lean`, the text of `Scheme/Spec.lean`
with its two hashes as parameters) are run with hash functions that record every call (`logged`),
including calls whose answers are discarded. Every recorded call is in the range: Keccak-256 of at
most `842` bytes, SHAKE256 of at most `74` bytes read to at most `20,480` bytes. This holds for
verification of any public key, message and signature, with every rejection branch
(`verify_calls_inRange`), for key generation (`keygen_calls_inRange`) and for signing with a key it
produces (`sign_calls_inRange`). The recorded run returns the value of the plain run at any hash
functions that agree with the recording ones on the range (`keygen_agrees`, `sign_agrees`,
`verify_agrees`); so the three algorithms return the same value under any two such pairs
(`keygen_eq`, `sign_eq`, `verify_eq`).

The only hypothesis on the hashes is that SHAKE256 read to `L` bytes returns at most `L` bytes (for
the secrets and the key material derived from it). Verification makes no SHAKE256 call and needs no
hypothesis. Signing needs a secret key of the lengths that key generation produces (`Capped`).

The longest inputs: Keccak-256 of a WOTS+C public key, `P ‖ ADRS ‖ 40 endpoints` (20 + 22 + 800 =
842 bytes); SHAKE256 of `P ‖ ADRS ‖ S` or of the key-generation prefix and `S` (74 bytes), read to
one FORS tree (`2^10 · 20 = 20,480` bytes).

Under a permutation `σ` the algorithms of `Scheme/Spec.lean` run as their twins at `hashesOf σ`
(`Proof/Spec/LiftSpec.lean`), so the same holds for the actual scheme (`simulateQ_keygen_eq`,
`simulateQ_sign_eq`, `simulateQ_verify_eq`). With `splice` the answers outside the range can be
replaced by any other functions.
-/

namespace leanSphincs.Quantum.InputCap

open leanSphincs.Spec

/-! ### The range -/

/-- The longest Keccak-256 input: a WOTS+C public-key compression. -/
def keccakCap : ℕ := 842

/-- The longest SHAKE256 input: `P ‖ ADRS ‖ S`, or the key-generation prefix and the seed. -/
def shakeCap : ℕ := 74

/-- The longest SHAKE256 output: the secrets of one FORS tree. -/
def shakeOutCap : ℕ := 20480

/-- Two pairs of hash functions agree on every input in the range. -/
structure AgreeShort (H H' : Hashes Id) : Prop where
  keccak256 : ∀ x : Bytes, x.length ≤ keccakCap → H.keccak256 x = H'.keccak256 x
  shake256 : ∀ (x : Bytes) (L : ℕ), x.length ≤ shakeCap → L ≤ shakeOutCap →
    H.shake256 x L = H'.shake256 x L

/-- SHAKE256 read to `L` bytes returns at most `L` bytes. -/
def ShakeLe (H : Hashes Id) : Prop := ∀ (x : Bytes) (L : ℕ), (Id.run (H.shake256 x L)).length ≤ L

theorem shakeLe_of_sized {H : Hashes Id} (hH : H.Sized) : ShakeLe H :=
  fun x L ↦ (hH.shake256 x L).le

/-- The lengths of a secret key that signing depends on, as key generation produces them. -/
structure Capped (sk : SecretKey) : Prop where
  S : sk.S.length ≤ 32
  P : sk.P.length ≤ N
  prf : sk.prf.length ≤ 32
  root : sk.root.length ≤ N

/-- `H` on the range and `G` elsewhere. -/
def splice (H G : Hashes Id) : Hashes Id where
  keccak256 x := if x.length ≤ keccakCap then H.keccak256 x else G.keccak256 x
  shake256 x L := if x.length ≤ shakeCap ∧ L ≤ shakeOutCap then H.shake256 x L else G.shake256 x L

theorem agreeShort_splice (H G : Hashes Id) : AgreeShort H (splice H G) where
  keccak256 x hx := by simp only [splice, hx, ↓reduceIte]
  shake256 x L hx hL := by simp only [splice, hx, hL, and_self, ↓reduceIte]

theorem AgreeShort.refl (H : Hashes Id) : AgreeShort H H := ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-! ### Recording the calls -/

/-- A hash call: Keccak-256 of an input, or SHAKE256 of an input read to a length. -/
inductive Call where
  | keccak (x : Bytes)
  | shake (x : Bytes) (L : ℕ)

/-- A call in the range. -/
def Call.InRange : Call → Prop
  | .keccak x => x.length ≤ keccakCap
  | .shake x L => x.length ≤ shakeCap ∧ L ≤ shakeOutCap

/-- A value with the hash calls made to compute it, in order. -/
def Logged (α : Type) : Type := α × List Call

instance : Monad Logged where
  pure a := (a, [])
  bind x f := ((f x.1).1, x.2 ++ (f x.1).2)

instance : LawfulMonad Logged := LawfulMonad.mk'
  (id_map := fun ⟨a, l⟩ ↦ by
    show ((a, l ++ []) : Logged _) = (a, l)
    rw [List.append_nil])
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := fun x f g ↦ by
    show (_, x.2 ++ (f x.1).2 ++ _) = (_, x.2 ++ ((f x.1).2 ++ _))
    rw [List.append_assoc]
    rfl)

/-- The calls of a recorded run. -/
def Logged.calls {α : Type} (x : Logged α) : List Call := x.2

/-- The value of a recorded run. -/
def Logged.value {α : Type} (x : Logged α) : α := x.1

/-- The hash functions `H`, recording each call. -/
def logged (H : Hashes Id) : Hashes Logged where
  keccak256 x := (Id.run (H.keccak256 x), [.keccak x])
  shake256 x L := (Id.run (H.shake256 x L), [.shake x L])

/-! ### A recorded run and a plain run with one value, of a property, with calls in the range -/

/-- The recorded run `x` returns the value of `y`, which satisfies `Q`, and makes only calls in the
range. -/
def Agrees {α : Type} (Q : α → Prop) (x : Logged α) (y : Id α) : Prop :=
  x.1 = Id.run y ∧ Q (Id.run y) ∧ ∀ c ∈ x.2, c.InRange

namespace Agrees

variable {α β γ : Type} {Q : α → Prop} {R : β → Prop}

theorem pure' {a : α} (h : Q a) : Agrees Q (pure a) (pure a) :=
  ⟨rfl, h, fun _ hc ↦ by cases hc⟩

theorem mono {x : Logged α} {y : Id α} {Q' : α → Prop} (h : Agrees Q x y)
    (hQ : ∀ a, Q a → Q' a) : Agrees Q' x y :=
  ⟨h.1, hQ _ h.2.1, h.2.2⟩

theorem bind {x : Logged α} {y : Id α} {f : α → Logged β} {g : α → Id β} (hx : Agrees Q x y)
    (hf : ∀ a, Q a → Agrees R (f a) (g a)) : Agrees R (x >>= f) (y >>= g) := by
  obtain ⟨h1, hq, hc⟩ := hx
  obtain ⟨h1', hq', hc'⟩ := hf _ hq
  refine ⟨?_, hq', ?_⟩
  · show (f x.1).1 = Id.run (g (Id.run y))
    rw [h1]
    exact h1'
  · show ∀ c ∈ x.2 ++ (f x.1).2, c.InRange
    rw [h1]
    intro c hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hc c h
    · exact hc' c h

theorem map {x : Logged α} {y : Id α} (hx : Agrees Q x y) {f : α → β} (hf : ∀ a, Q a → R (f a)) :
    Agrees R (f <$> x) (f <$> y) := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact hx.bind fun a ha ↦ pure' (hf a ha)

theorem ite {c : Prop} {d : Decidable c} {x x' : Logged α} {y y' : Id α} (h : c → Agrees Q x y)
    (h' : ¬c → Agrees Q x' y') : Agrees Q (if c then x else x') (if c then y else y') := by
  cases d with
  | isFalse hc => exact h' hc
  | isTrue hc => exact h hc

/-- `List.mapM`: the values have the length of the list and satisfy the property. -/
theorem mapM {f : γ → Logged β} {g : γ → Id β} : ∀ (l : List γ), (∀ a ∈ l, Agrees R (f a) (g a)) →
    Agrees (fun r ↦ r.length = l.length ∧ ∀ b ∈ r, R b) (l.mapM f) (l.mapM g)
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

/-- `List.foldlM` under an invariant of the state. -/
theorem foldlM {f : β → γ → Logged β} {g : β → γ → Id β} (Inv : β → Prop) :
    ∀ (l : List γ) (s : β),
    (∀ a ∈ l, ∀ s, Inv s → Agrees Inv (f s a) (g s a)) → Inv s →
      Agrees Inv (l.foldlM f s) (l.foldlM g s)
  | [], s, _, hs => by
    simp only [List.foldlM_nil]
    exact pure' hs
  | a :: l, s, h, hs => by
    simp only [List.foldlM_cons]
    exact (h a List.mem_cons_self s hs).bind fun b hb ↦
      foldlM Inv l b (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) hb

/-- `List.foldlM` under an invariant of the position and the state. -/
theorem foldlM_idx {f : β → γ → Logged β} {g : β → γ → Id β} (Inv : ℕ → β → Prop) :
    ∀ (l : List γ) (k : ℕ) (s : β),
    (∀ i (hi : i < l.length) s, Inv (k + i) s → Agrees (Inv (k + i + 1)) (f s l[i]) (g s l[i])) →
      Inv k s → Agrees (Inv (k + l.length)) (l.foldlM f s) (l.foldlM g s)
  | [], k, s, _, hs => by
    simp only [List.foldlM_nil, List.length_nil, Nat.add_zero]
    exact pure' hs
  | a :: l, k, s, h, hs => by
    simp only [List.foldlM_cons]
    have e : k + (a :: l).length = k + 1 + l.length := by
      simp only [List.length_cons]
      omega
    rw [e]
    have h0 := h 0 (by simp) s (by simpa using hs)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    exact h0.bind fun b hb ↦ foldlM_idx Inv l (k + 1) b (fun i hi s' hs' ↦ by
      have e' : k + 1 + i = k + (i + 1) := by omega
      rw [e'] at hs' ⊢
      exact h (i + 1) (by simpa using hi) s' hs') hb

end Agrees

/-! ### Lists of byte strings -/

theorem toChunks_nil' (n : ℕ) (hn : 0 < n) : ([] : Bytes).toChunks n = [] := by
  rw [toChunks_mul n hn 0 [] (by simp)]
  rfl

/-- Every chunk has at most `n` elements. -/
theorem toChunks_mem_le (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : Bytes), x.length ≤ k → ∀ c ∈ x.toChunks n, c.length ≤ n
  | 0, x, hx, c, hc => by
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx), toChunks_nil' n hn] at hc
    simp at hc
  | k + 1, x, hx, c, hc => by
    by_cases hx0 : x = []
    · rw [hx0, toChunks_nil' n hn] at hc
      simp at hc
    · rw [toChunks_eq_cons n hn x hx0, List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact List.length_take_le _ _
      · have := List.length_pos_of_ne_nil hx0
        exact toChunks_mem_le n hn k (x.drop n) (by rw [List.length_drop]; omega) c hc

theorem chunks_mem_le {n : ℕ} (hn : 0 < n) (x : Bytes) : ∀ c ∈ chunks x n, c.length ≤ n :=
  toChunks_mem_le n hn x.length x le_rfl

/-- A list of at most `c · n` elements has at most `c` chunks. -/
theorem toChunks_length_le (n : ℕ) (hn : 0 < n) :
    ∀ (c : ℕ) (x : Bytes), x.length ≤ c * n → (x.toChunks n).length ≤ c
  | 0, x, hx => by
    have h0 : x.length = 0 := by
      rw [Nat.zero_mul] at hx
      omega
    rw [List.eq_nil_of_length_eq_zero h0, toChunks_nil' n hn]
    simp
  | c + 1, x, hx => by
    by_cases hx0 : x = []
    · rw [hx0, toChunks_nil' n hn]
      simp
    · rw [toChunks_eq_cons n hn x hx0, List.length_cons]
      have := toChunks_length_le n hn c (x.drop n) (by
        rw [List.length_drop]
        rw [Nat.succ_mul] at hx
        omega)
      omega

theorem chunks_length_le {n : ℕ} (hn : 0 < n) {c : ℕ} {x : Bytes} (hx : x.length ≤ c * n) :
    (chunks x n).length ≤ c :=
  toChunks_length_le n hn c x hx

/-- The concatenation of at most `c` lists of at most `n` elements each. -/
theorem flatten_le {l : List Bytes} {c n : ℕ} (hc : l.length ≤ c) (h : ∀ x ∈ l, x.length ≤ n) :
    l.flatten.length ≤ c * n := by
  induction l generalizing c with
  | nil => simp
  | cons a l ih =>
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by simp at hc; omega⟩
    have h1 := ih (c := c) (by simp at hc; omega) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have h2 := h a List.mem_cons_self
    rw [List.flatten_cons, List.length_append, Nat.succ_mul, Nat.add_comm (c * n)]
    exact Nat.add_le_add h2 h1

theorem getD_le {l : List Bytes} {n : ℕ} (h : ∀ x ∈ l, x.length ≤ n) (i : ℕ) :
    (l.getD i []).length ≤ n := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hi)

theorem getLastD_le {l : List (List Bytes)} {n : ℕ} (h : ∀ lv ∈ l, ∀ x ∈ lv, x.length ≤ n) :
    ∀ x ∈ l.getLastD [], x.length ≤ n := by
  intro x hx
  rcases List.mem_cons.mp (List.getLastD_mem_cons (l := l) (a := [])) with h0 | h0
  · rw [h0] at hx
    simp at hx
  · exact h _ h0 x hx

theorem getD_getD_le {l : List (List Bytes)} {n : ℕ} (h : ∀ lv ∈ l, ∀ x ∈ lv, x.length ≤ n)
    (i j : ℕ) : ((l.getD i []).getD j []).length ≤ n := by
  refine getD_le (fun x hx ↦ ?_) j
  rw [List.getD_eq_getElem?_getD] at hx
  cases hi : l[i]? with
  | none => simp [hi] at hx
  | some lv =>
    rw [hi] at hx
    exact h lv (List.mem_of_getElem? hi) x hx

/-! ### The building blocks -/

section Blocks

variable {H H' : Hashes Id} (hA : AgreeShort H H') (hH : ShakeLe H)
include hA

/-- One Keccak-256 call in the range. -/
theorem keccak_agrees {x : Bytes} (h : x.length ≤ keccakCap) :
    Agrees (fun _ ↦ True) ((logged H).keccak256 x) (H'.keccak256 x) :=
  ⟨hA.keccak256 x h, trivial, fun c hc ↦ by
    rw [List.mem_singleton.mp hc]
    exact h⟩

include hH in
/-- One SHAKE256 call in the range: at most `L` bytes. -/
theorem shake_agrees {x : Bytes} {L : ℕ} (h : x.length ≤ shakeCap) (hL : L ≤ shakeOutCap) :
    Agrees (fun o : Bytes ↦ o.length ≤ L) ((logged H).shake256 x L) (H'.shake256 x L) :=
  ⟨hA.shake256 x L h hL, by rw [← hA.shake256 x L h hL]; exact hH x L, fun c hc ↦ by
    rw [List.mem_singleton.mp hc]
    exact ⟨h, hL⟩⟩

/-- A tweakable hash of at most `800` bytes under a parameter and an address. -/
theorem th_agrees {P a x : Bytes} (hP : P.length ≤ N) (ha : a.length = 22) (hx : x.length ≤ 800) :
    Agrees (fun r ↦ r.length ≤ N) (Gen.th (logged H) P a x) (Gen.th H' P a x) := by
  have h : (P ++ a ++ x).length ≤ keccakCap := by
    simp only [List.length_append, ha]
    have : N = 20 := rfl
    have : keccakCap = 842 := rfl
    omega
  unfold Gen.th
  exact (keccak_agrees hA h).map fun _ _ ↦ List.length_take_le _ _

theorem treeNode_agrees {P : Bytes} (hP : P.length ≤ N) (l t : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Agrees (fun r ↦ r.length ≤ N) (Gen.treeNode (logged H) P l t z i x) (Gen.treeNode H' P l t z i x) :=
  fun _ _ _ hx ↦ th_agrees hA hP (adrs_length ..) (le_trans hx (by decide))

theorem forsNode_agrees {P : Bytes} (hP : P.length ≤ N) (t leaf c : ℕ) :
    ∀ z i x, x.length ≤ 2 * N →
      Agrees (fun r ↦ r.length ≤ N) (Gen.forsNode (logged H) P t leaf c z i x)
        (Gen.forsNode H' P t leaf c z i x) :=
  fun _ _ _ hx ↦ th_agrees hA hP (adrs_length ..) (le_trans hx (by decide))

include hH in
theorem secrets_agrees {P S a : Bytes} {count : ℕ} (hP : P.length ≤ N) (hS : S.length ≤ 32)
    (ha : a.length = 22) (hc : count * N ≤ shakeOutCap) :
    Agrees (fun r : List Bytes ↦ r.length ≤ count ∧ ∀ x ∈ r, x.length ≤ N)
      (Gen.secrets (logged H) P S count a) (Gen.secrets H' P S count a) := by
  have hin : (P ++ a ++ S).length ≤ shakeCap := by
    simp only [List.length_append, ha]
    have : N = 20 := rfl
    have : shakeCap = 74 := rfl
    omega
  unfold Gen.secrets
  exact (shake_agrees hA hH hin hc).map fun _ ho ↦
    ⟨chunks_length_le (by decide) ho, chunks_mem_le (by decide) _⟩

theorem chain_agrees {P v : Bytes} (hP : P.length ≤ N) (hv : v.length ≤ N) (l t leaf i s e : ℕ) :
    Agrees (fun r ↦ r.length ≤ N) (Gen.chain (logged H) P l t leaf i v s e)
      (Gen.chain H' P l t leaf i v s e) :=
  Agrees.foldlM _ _ _ (fun _ _ _ hx ↦ th_agrees hA hP (adrs_length ..) (le_trans hx (by decide))) hv

theorem digits_agrees {P M c : Bytes} (hP : P.length ≤ N) (hM : M.length ≤ N) (hc : c.length ≤ 4)
    (l t leaf : ℕ) :
    Agrees (fun _ ↦ True) (Gen.digits (logged H) P l t leaf M c) (Gen.digits H' P l t leaf M c) := by
  have h : (P ++ adrs l t ENCODING leaf ++ M ++ c).length ≤ keccakCap := by
    simp only [List.length_append, adrs_length]
    have : N = 20 := rfl
    have : keccakCap = 842 := rfl
    omega
  unfold Gen.digits
  exact ((keccak_agrees hA h).map (R := fun _ ↦ True) fun _ _ ↦ trivial).bind fun _ _ ↦
    Agrees.pure' trivial

include hH in
theorem wotsSecrets_agrees {P S : Bytes} (hP : P.length ≤ N) (hS : S.length ≤ 32) (l t leaf : ℕ) :
    Agrees (fun r : List Bytes ↦ r.length ≤ V ∧ ∀ x ∈ r, x.length ≤ N)
      (Gen.wotsSecrets (logged H) P S l t leaf) (Gen.wotsSecrets H' P S l t leaf) :=
  secrets_agrees hA hH hP hS (adrs_length ..) (by decide)

include hH in
theorem wotsPk_agrees {P S : Bytes} (hP : P.length ≤ N) (hS : S.length ≤ 32) (l t leaf : ℕ) :
    Agrees (fun r ↦ r.length ≤ N) (Gen.wotsPk (logged H) P S l t leaf) (Gen.wotsPk H' P S l t leaf) := by
  unfold Gen.wotsPk
  refine (wotsSecrets_agrees hA hH hP hS l t leaf).bind fun st hst ↦ ?_
  refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) st.zipIdx fun p hp ↦ ?_).bind fun ends he ↦ ?_
  · obtain ⟨v, i⟩ := p
    exact chain_agrees hA hP (hst.2 v (List.fst_mem_of_mem_zipIdx hp)) _ _ _ _ _ _
  · refine th_agrees hA hP (adrs_length ..) (le_trans (flatten_le (c := V) ?_ he.2) (by decide))
    rw [he.1, List.length_zipIdx]
    exact hst.1

theorem wotsCounter_agrees {P M : Bytes} (hP : P.length ≤ N) (hM : M.length ≤ N) (l t leaf : ℕ) :
    ∀ attempts c, Agrees (fun _ ↦ True) (Gen.wotsCounter (logged H) P l t leaf M attempts c)
      (Gen.wotsCounter H' P l t leaf M attempts c)
  | 0, _ => Agrees.pure' trivial
  | attempts + 1, c => by
    rw [Gen.wotsCounter, Gen.wotsCounter]
    exact (digits_agrees hA hP hM (by rw [be_length]) l t leaf).bind fun _ _ ↦
      Agrees.ite (fun _ ↦ Agrees.pure' trivial)
        (fun _ ↦ wotsCounter_agrees hP hM l t leaf attempts (c + 1))

include hH in
theorem wotsSign_agrees {P S M : Bytes} (hP : P.length ≤ N) (hS : S.length ≤ 32)
    (hM : M.length ≤ N) (l t leaf : ℕ) :
    Agrees (fun _ ↦ True) (Gen.wotsSign (logged H) P S l t leaf M) (Gen.wotsSign H' P S l t leaf M) := by
  unfold Gen.wotsSign
  refine (wotsCounter_agrees hA hP hM l t leaf _ _).bind fun r _ ↦ ?_
  rcases r with _ | ⟨c, x⟩
  · exact Agrees.pure' trivial
  · refine (wotsSecrets_agrees hA hH hP hS l t leaf).bind fun st hst ↦ ?_
    refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) st.zipIdx fun p hp ↦ ?_).bind fun _ _ ↦ Agrees.pure' trivial
    obtain ⟨v, i⟩ := p
    exact chain_agrees hA hP (hst.2 v (List.fst_mem_of_mem_zipIdx hp)) _ _ _ _ _ _

theorem wotsPkFromSig_agrees {P M sig : Bytes} (hP : P.length ≤ N) (hM : M.length ≤ N)
    (hsig : sig.length ≤ 4 + V * N) (l t leaf : ℕ) :
    Agrees (fun r : Option Bytes ↦ ∀ pk, r = some pk → pk.length ≤ N)
      (Gen.wotsPkFromSig (logged H) P l t leaf M sig) (Gen.wotsPkFromSig H' P l t leaf M sig) := by
  unfold Gen.wotsPkFromSig
  refine (digits_agrees hA hP hM (List.length_take_le _ _) l t leaf).bind fun x _ ↦
    Agrees.ite (fun _ ↦ Agrees.pure' (by simp)) (fun _ ↦ ?_)
  have hn : (chunks (sig.drop 4) N).length ≤ V :=
    chunks_length_le (by decide) (by rw [List.length_drop]; omega)
  refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) (chunks (sig.drop 4) N).zipIdx fun p hp ↦ ?_).bind fun ends he ↦ ?_
  · obtain ⟨v, i⟩ := p
    exact chain_agrees hA hP (chunks_mem_le (by decide) _ v (List.fst_mem_of_mem_zipIdx hp)) _ _ _
      _ _ _
  · refine (th_agrees hA hP (adrs_length ..)
      (le_trans (flatten_le (c := V) ?_ he.2) (by decide))).map fun a ha pk h ↦ ?_
    · rw [he.1, List.length_zipIdx]
      exact hn
    · cases h
      exact ha

omit hA in
/-- The levels of a tree over leaves of at most `N` bytes. -/
theorem merkle_agrees {node : ℕ → ℕ → Bytes → Logged Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (hn : ∀ z i x, x.length ≤ 2 * N → Agrees (fun r ↦ r.length ≤ N) (node z i x) (node' z i x)) :
    ∀ (height : ℕ) (leaves : List Bytes), (∀ x ∈ leaves, x.length ≤ N) →
      Agrees (fun levels : List (List Bytes) ↦ ∀ lv ∈ levels, ∀ x ∈ lv, x.length ≤ N)
        (Gen.merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, leaves, h => Agrees.pure' (by simpa using h)
  | height + 1, leaves, h => by
    rw [Gen.merkle, Gen.merkle]
    refine (merkle_agrees hn height leaves h).bind fun levels hl ↦ ?_
    have hlow := getLastD_le hl
    refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) _ fun i _ ↦ hn _ _ _ ?_).bind fun high hh ↦ Agrees.pure' ?_
    · rw [List.length_append]
      have := getD_le hlow (2 * i)
      have := getD_le hlow (2 * i + 1)
      omega
    · intro lv hlv x hx
      rcases List.mem_append.mp hlv with h1 | h1
      · exact hl lv h1 x hx
      · rw [List.mem_singleton] at h1
        subst h1
        exact hh.2 x hx

omit hA in
/-- A path of siblings of at most `N` bytes. -/
theorem climb_agrees {node : ℕ → ℕ → Bytes → Logged Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (hn : ∀ z i x, x.length ≤ 2 * N → Agrees (fun r ↦ r.length ≤ N) (node z i x) (node' z i x))
    {value : Bytes} (hv : value.length ≤ N) (index : ℕ) {path : List Bytes}
    (hp : ∀ x ∈ path, x.length ≤ N) :
    Agrees (fun r ↦ r.length ≤ N) (Gen.climb node value index path)
      (Gen.climb node' value index path) := by
  unfold Gen.climb
  refine Agrees.foldlM _ _ _ (fun p hpz v hv' ↦ ?_) hv
  obtain ⟨s, z⟩ := p
  have hs := hp s (List.fst_mem_of_mem_zipIdx hpz)
  refine hn _ _ _ ?_
  split <;> rw [List.length_append] <;> omega

include hH in
theorem forsSign_agrees {P S : Bytes} (hP : P.length ≤ N) (hS : S.length ≤ 32) (tree leaf : ℕ)
    {indices : List ℕ} (hi : indices.length ≤ K) :
    Agrees (fun r : Bytes × Bytes ↦ r.1.length ≤ N) (Gen.forsSign (logged H) P S tree leaf indices)
      (Gen.forsSign H' P S tree leaf indices) := by
  unfold Gen.forsSign
  refine (Agrees.foldlM_idx (fun k (r : Bytes × Bytes) ↦ r.1.length ≤ N * k) indices.zipIdx 0
    ([], []) (fun i hi' rs hrs ↦ ?_) (by simp)).bind fun rs hr ↦ ?_
  · generalize indices.zipIdx[i] = p
    obtain ⟨s, c⟩ := p
    obtain ⟨roots, sig⟩ := rs
    refine (secrets_agrees hA hH hP hS (adrs_length ..) (by decide)).bind fun sk hsk ↦ ?_
    refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) sk.zipIdx fun p hp ↦ ?_).bind fun leaves hl ↦ ?_
    · obtain ⟨x, j⟩ := p
      exact forsNode_agrees hA hP tree leaf c _ _ _
        (le_trans (hsk.2 x (List.fst_mem_of_mem_zipIdx hp)) (by decide))
    · refine (merkle_agrees (forsNode_agrees hA hP tree leaf c) A leaves hl.2).bind
        fun levels hlev ↦ Agrees.pure' ?_
      have := getD_getD_le hlev A 0
      simp only [List.length_append, Nat.mul_succ] at hrs ⊢
      omega
  · obtain ⟨roots, sig⟩ := rs
    refine (th_agrees hA hP (adrs_length ..) ?_).bind fun key hk ↦ Agrees.pure' hk
    simp only [List.length_zipIdx, Nat.zero_add] at hr
    simp only [N, K] at hr hi ⊢
    omega

theorem forsPkFromSig_agrees {P : Bytes} (hP : P.length ≤ N) (tree leaf : ℕ) {indices : List ℕ}
    (hi : indices.length ≤ K) (sig : Bytes) :
    Agrees (fun r ↦ r.length ≤ N) (Gen.forsPkFromSig (logged H) P tree leaf indices sig)
      (Gen.forsPkFromSig H' P tree leaf indices sig) := by
  unfold Gen.forsPkFromSig
  refine (Agrees.mapM (R := fun b : Bytes ↦ b.length ≤ N) _ fun p hp ↦ ?_).bind fun roots hr ↦ ?_
  · obtain ⟨⟨s, opening⟩, c⟩ := p
    have ho := (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)).2
    refine (forsNode_agrees hA hP tree leaf c _ _ _
      (le_trans (List.length_take_le _ _) (by decide))).bind fun lh hlh ↦ ?_
    exact climb_agrees (forsNode_agrees hA hP tree leaf c) hlh s (chunks_mem_le (by decide) _)
  · refine th_agrees hA hP (adrs_length ..) (le_trans (flatten_le (c := K) ?_ hr.2) (by decide))
    rw [hr.1, List.length_zipIdx, List.length_zip]
    omega

theorem digest_agrees {R P root m : Bytes} (hR : R.length ≤ N) (hP : P.length ≤ N)
    (hroot : root.length ≤ N) (hm : m.length ≤ MSG_LEN) :
    Agrees (fun r : ℕ × List ℕ ↦ r.2.length = K) (Gen.digest (logged H) R P root m)
      (Gen.digest H' R P root m) := by
  have h : (R ++ P ++ root ++ FRAME ++ m).length ≤ keccakCap := by
    simp only [List.length_append, FRAME_length]
    have : N = 20 := rfl
    have : MSG_LEN = 40 := rfl
    have : keccakCap = 842 := rfl
    omega
  unfold Gen.digest
  exact (keccak_agrees hA h).bind fun _ _ ↦ Agrees.pure' (by simp)

/-! ### Key generation, signing, verification -/

include hH in
theorem keygen_agrees {S : Bytes} (hS : S.length ≤ 32) (b : ℕ) :
    Agrees (fun r : Bytes × SecretKey ↦ Capped r.2) (Gen.keygen (logged H) S b) (Gen.keygen H' S b) := by
  unfold Gen.keygen
  have hin : (TAG ++ List.replicate 8 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S).length ≤ shakeCap := by
    simp only [List.length_append, TAG_length, List.length_replicate, be_length, adrs_length,
      shakeCap]
    omega
  refine (shake_agrees hA hH hin (by decide)).bind fun o ho ↦ ?_
  have hP : (o.take N).length ≤ N := List.length_take_le _ _
  have hprf : (o.drop N).length ≤ 32 := by
    rw [List.length_drop]
    omega
  refine (Agrees.mapM _ fun j _ ↦ wotsPk_agrees hA hH hP hS 2 0 j).bind fun leaves hl ↦ ?_
  refine (merkle_agrees (treeNode_agrees hA hP 2 0) b leaves hl.2).bind fun kept hk ↦ ?_
  show Agrees _ (if b < 20 then _ else _) (if b < 20 then _ else _)
  refine Agrees.ite (fun hb ↦ ((secrets_agrees hA hH hP hS (adrs_length ..) ?_).mono
      (Q' := fun s : List Bytes ↦ ∀ x ∈ s, x.length ≤ N) fun _ h ↦ h.2).bind fun sur hsur ↦ ?_)
    (fun _ ↦ (Agrees.pure' (Q := fun s : List Bytes ↦ ∀ x ∈ s, x.length ≤ N) (by simp)).bind
      fun sur hsur ↦ ?_)
  · simp only [N, shakeOutCap]
    omega
  all_goals
    beta_reduce
    refine (Agrees.foldlM (fun r : Bytes ↦ r.length ≤ N) _ _ (fun p hp r hr ↦ ?_)
      (getD_getD_le hk b 0)).bind fun root hroot ↦
      Agrees.pure' ⟨hS, hP, hprf, hroot⟩
    obtain ⟨s, j⟩ := p
    refine treeNode_agrees hA hP 2 0 _ _ _ ?_
    have := hsur s (List.fst_mem_of_mem_zipIdx hp)
    rw [List.length_append]
    omega

theorem randomizer_agrees {sk : SecretKey} (hsk : Capped sk) {m : Bytes} (hm : m.length ≤ MSG_LEN) :
    ∀ attempts R, Agrees (fun r : Option (Bytes × ℕ × List ℕ) ↦ ∀ a, r = some a → a.2.2.length = K)
      (Gen.randomizer (logged H) sk m attempts R) (Gen.randomizer H' sk m attempts R)
  | 0, _ => Agrees.pure' (by simp)
  | attempts + 1, R => by
    rw [Gen.randomizer, Gen.randomizer]
    refine (digest_agrees hA (by rw [be_length]) hsk.P hsk.root hm).bind fun r hr ↦ ?_
    obtain ⟨index, indices⟩ := r
    exact Agrees.ite (fun _ ↦ Agrees.pure' (by rintro _ ⟨⟩; exact hr))
      (fun _ ↦ randomizer_agrees hsk hm attempts _)

include hH in
theorem signLayer_agrees {sk : SecretKey} (hsk : Capped sk) (index layer : ℕ) {M : Bytes}
    (hM : M.length ≤ N) :
    Agrees (fun r : Option (Bytes × Bytes) ↦ ∀ a, r = some a → a.2.length ≤ N)
      (Gen.signLayer (logged H) sk index layer M) (Gen.signLayer H' sk index layer M) := by
  unfold Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (wotsSign_agrees hA hH hsk.P hsk.S hM _ _ _).bind fun r _ ↦ ?_
  rcases r with _ | wots
  · exact Agrees.pure' (by simp)
  · refine Agrees.ite (fun _ ↦ ?_) (fun _ ↦ Agrees.pure' (by rintro _ ⟨⟩; exact hsk.root))
    refine (Agrees.mapM _ fun j _ ↦ wotsPk_agrees hA hH hsk.P hsk.S _ _ j).bind fun leaves hl ↦ ?_
    exact (merkle_agrees (treeNode_agrees hA hsk.P _ _) _ leaves hl.2).bind fun levels hlev ↦
      Agrees.pure' (by rintro _ ⟨⟩; exact getD_getD_le hlev _ 0)

include hH in
theorem sign_agrees {sk : SecretKey} (hsk : Capped sk) (m : Bytes) :
    Agrees (fun _ ↦ True) (Gen.sign (logged H) sk m) (Gen.sign H' sk m) := by
  have hr : m.length ≤ MSG_LEN → ∀ attempts R, Agrees _ (Gen.randomizer (logged H) sk m attempts R)
      (Gen.randomizer H' sk m attempts R) := fun hm ↦ randomizer_agrees hA hsk hm
  have hf : ∀ tree leaf (indices : List ℕ), indices.length ≤ K →
      Agrees (fun r : Bytes × Bytes ↦ r.1.length ≤ N) (Gen.forsSign (logged H) sk.P sk.S tree leaf indices)
        (Gen.forsSign H' sk.P sk.S tree leaf indices) :=
    fun tree leaf _ hi ↦ forsSign_agrees hA hH hsk.P hsk.S tree leaf hi
  have hl : ∀ index layer (M : Bytes), M.length ≤ N →
      Agrees (fun r : Option (Bytes × Bytes) ↦ ∀ a, r = some a → a.2.length ≤ N)
        (Gen.signLayer (logged H) sk index layer M) (Gen.signLayer H' sk index layer M) :=
    fun index layer _ hM ↦ signLayer_agrees hA hH hsk index layer hM
  unfold Gen.sign
  generalize Gen.randomizer (logged H) sk m = rd at hr ⊢
  generalize Gen.randomizer H' sk m = rd' at hr ⊢
  generalize Gen.forsSign (logged H) sk.P sk.S = f at hf ⊢
  generalize Gen.forsSign H' sk.P sk.S = f' at hf ⊢
  generalize Gen.signLayer (logged H) sk = l at hl ⊢
  generalize Gen.signLayer H' sk = l' at hl ⊢
  refine Agrees.ite (fun _ ↦ Agrees.pure' trivial) (fun hm ↦ ?_)
  have hm' : m.length = MSG_LEN := Classical.not_not.mp hm
  have hprf : (sk.prf ++ sk.P ++ FRAME ++ m).length ≤ keccakCap := by
    have := hsk.prf
    have := hsk.P
    simp only [List.length_append, FRAME_length, hm']
    have : N = 20 := rfl
    have : MSG_LEN = 40 := rfl
    have : keccakCap = 842 := rfl
    omega
  refine (keccak_agrees hA hprf).bind fun o _ ↦ ?_
  refine (hr hm'.le _ _).bind fun r hr' ↦ ?_
  rcases r with _ | ⟨R, index, indices⟩
  · exact Agrees.pure' trivial
  · have hi : indices.length = K := hr' _ rfl
    refine (hf _ _ _ hi.le).bind fun mf hmf ↦ ?_
    obtain ⟨M, fors⟩ := mf
    refine (hl index 0 M hmf).bind fun r0 h0 ↦ ?_
    rcases r0 with _ | ⟨sig0, M0⟩
    · exact Agrees.pure' trivial
    refine (hl index 1 M0 (h0 _ rfl)).bind fun r1 h1 ↦ ?_
    rcases r1 with _ | ⟨sig1, M1⟩
    · exact Agrees.pure' trivial
    refine (hl index 2 M1 (h1 _ rfl)).bind fun r2 _ ↦ ?_
    rcases r2 with _ | ⟨sig2, M2⟩
    · exact Agrees.pure' trivial
    · exact Agrees.pure' trivial

theorem verifyLayer_agrees {P : Bytes} (hP : P.length ≤ N) (index layer : ℕ) {M : Bytes}
    (hM : M.length ≤ N) (sig : Bytes) :
    Agrees (fun r : Option Bytes ↦ ∀ a, r = some a → a.length ≤ N)
      (Gen.verifyLayer (logged H) P index layer M sig) (Gen.verifyLayer H' P index layer M sig) := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  refine (wotsPkFromSig_agrees hA hP hM (List.length_take_le _ _) _ _ _).bind fun r hr ↦ ?_
  rcases r with _ | pk
  · exact Agrees.pure' (by simp)
  · refine (climb_agrees (treeNode_agrees hA hP _ _) (hr _ rfl) leaf
      (chunks_mem_le (by decide) _)).map fun a ha b h ↦ ?_
    cases h
    exact ha

theorem verify_agrees (pk m sig : Bytes) :
    Agrees (fun _ ↦ True) (Gen.verify (logged H) pk m sig) (Gen.verify H' pk m sig) := by
  have hd : ∀ R P root m : Bytes, R.length ≤ N → P.length ≤ N → root.length ≤ N →
      m.length ≤ MSG_LEN → Agrees (fun r : ℕ × List ℕ ↦ r.2.length = K) (Gen.digest (logged H) R P root m)
        (Gen.digest H' R P root m) :=
    fun _ _ _ _ hR hP hroot hm ↦ digest_agrees hA hR hP hroot hm
  have hf : ∀ (P : Bytes) tree leaf (indices : List ℕ) sig, P.length ≤ N → indices.length ≤ K →
      Agrees (fun r ↦ r.length ≤ N) (Gen.forsPkFromSig (logged H) P tree leaf indices sig)
        (Gen.forsPkFromSig H' P tree leaf indices sig) :=
    fun _ tree leaf _ sig hP hi ↦ forsPkFromSig_agrees hA hP tree leaf hi sig
  have hl : ∀ (P : Bytes) index layer (M : Bytes) sig, P.length ≤ N → M.length ≤ N →
      Agrees (fun r : Option Bytes ↦ ∀ a, r = some a → a.length ≤ N)
        (Gen.verifyLayer (logged H) P index layer M sig) (Gen.verifyLayer H' P index layer M sig) :=
    fun _ index layer _ sig hP hM ↦ verifyLayer_agrees hA hP index layer hM sig
  have hP : (pk.take N).length ≤ N := List.length_take_le _ _
  unfold Gen.verify
  generalize Gen.digest (logged H) = d at hd ⊢
  generalize Gen.digest H' = d' at hd ⊢
  generalize Gen.forsPkFromSig (logged H) = f at hf ⊢
  generalize Gen.forsPkFromSig H' = f' at hf ⊢
  generalize Gen.verifyLayer (logged H) = l at hl ⊢
  generalize Gen.verifyLayer H' = l' at hl ⊢
  refine Agrees.ite (fun _ ↦ Agrees.pure' trivial) (fun hc ↦ ?_)
  have hpk : pk.length = 2 * N := by
    by_contra h
    exact hc (Or.inl h)
  have hm : m.length = MSG_LEN := by
    by_contra h
    exact hc (Or.inr (Or.inl h))
  have hroot : (pk.drop N).length ≤ N := by
    rw [List.length_drop, hpk]
    omega
  refine (hd _ _ _ _ (List.length_take_le _ _) (List.length_take_le _ _) hroot hm.le).bind
    fun r hi ↦ ?_
  obtain ⟨index, indices⟩ := r
  refine (hf _ _ _ _ _ hP hi.le).bind fun M hM ↦ ?_
  refine (hl _ _ _ _ _ hP hM).bind fun r0 h0 ↦ ?_
  rcases r0 with _ | M0
  · exact Agrees.pure' trivial
  refine (hl _ _ _ _ _ hP (h0 _ rfl)).bind fun r1 h1 ↦ ?_
  rcases r1 with _ | M1
  · exact Agrees.pure' trivial
  refine (hl _ _ _ _ _ hP (h1 _ rfl)).bind fun r2 _ ↦ ?_
  rcases r2 with _ | M2
  · exact Agrees.pure' trivial
  · exact Agrees.pure' trivial

end Blocks

/-! ### The theorems -/

section Main

variable {H H' : Hashes Id}

/-! #### Key generation -/

/-- Key generation from a seed of at most 32 bytes makes only calls in the range. -/
theorem keygen_calls_inRange (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32) (b : ℕ) :
    ∀ c ∈ (Gen.keygen (logged H) S b).calls, c.InRange :=
  (keygen_agrees (AgreeShort.refl H) hH hS b).2.2

/-- The recorded run of key generation returns its value. -/
theorem keygen_value (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32) (b : ℕ) :
    (Gen.keygen (logged H) S b).value = Id.run (Gen.keygen H S b) :=
  (keygen_agrees (AgreeShort.refl H) hH hS b).1

/-- Key generation produces a key of the capped lengths. -/
theorem keygen_capped (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32) (b : ℕ) :
    Capped (Id.run (Gen.keygen H S b)).2 :=
  (keygen_agrees (AgreeShort.refl H) hH hS b).2.1

theorem keygen_eq (hA : AgreeShort H H') (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32)
    (b : ℕ) : Gen.keygen H S b = Gen.keygen H' S b :=
  (keygen_agrees (AgreeShort.refl H) hH hS b).1.symm.trans (keygen_agrees hA hH hS b).1

/-! #### Signing -/

/-- Signing any message with a key of the capped lengths makes only calls in the range. -/
theorem sign_calls_inRange (hH : ShakeLe H) {sk : SecretKey} (hsk : Capped sk) (m : Bytes) :
    ∀ c ∈ (Gen.sign (logged H) sk m).calls, c.InRange :=
  (sign_agrees (AgreeShort.refl H) hH hsk m).2.2

theorem sign_value (hH : ShakeLe H) {sk : SecretKey} (hsk : Capped sk) (m : Bytes) :
    (Gen.sign (logged H) sk m).value = Id.run (Gen.sign H sk m) :=
  (sign_agrees (AgreeShort.refl H) hH hsk m).1

theorem sign_eq (hA : AgreeShort H H') (hH : ShakeLe H) {sk : SecretKey} (hsk : Capped sk)
    (m : Bytes) : Gen.sign H sk m = Gen.sign H' sk m :=
  (sign_agrees (AgreeShort.refl H) hH hsk m).1.symm.trans (sign_agrees hA hH hsk m).1

/-- The honest signer, with the key generated from a seed of at most 32 bytes, makes only calls in
the range. -/
theorem keygen_sign_calls_inRange (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32) (b : ℕ)
    (m : Bytes) : ∀ c ∈ (Gen.sign (logged H) (Id.run (Gen.keygen H S b)).2 m).calls, c.InRange :=
  sign_calls_inRange hH (keygen_capped hH hS b) m

theorem keygen_sign_eq (hA : AgreeShort H H') (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32)
    (b : ℕ) (m : Bytes) :
    Gen.sign H (Id.run (Gen.keygen H S b)).2 m = Gen.sign H' (Id.run (Gen.keygen H' S b)).2 m := by
  rw [← keygen_eq hA hH hS b]
  exact sign_eq hA hH (keygen_capped hH hS b) m

/-! #### Verification -/

/-- Verifying any public key, message and signature, of any lengths, makes only calls in the range:
also on every rejection branch, and with no hypothesis on the hash functions. -/
theorem verify_calls_inRange (H : Hashes Id) (pk m sig : Bytes) :
    ∀ c ∈ (Gen.verify (logged H) pk m sig).calls, c.InRange :=
  (verify_agrees (AgreeShort.refl H) pk m sig).2.2

theorem verify_value (H : Hashes Id) (pk m sig : Bytes) :
    (Gen.verify (logged H) pk m sig).value = Id.run (Gen.verify H pk m sig) :=
  (verify_agrees (AgreeShort.refl H) pk m sig).1

theorem verify_eq (hA : AgreeShort H H') (pk m sig : Bytes) :
    Gen.verify H pk m sig = Gen.verify H' pk m sig :=
  (verify_agrees (AgreeShort.refl H) pk m sig).1.symm.trans (verify_agrees hA pk m sig).1

/-- Outside the range the answers can be anything: the three algorithms do not read them. -/
theorem splice_eq (G : Hashes Id) (hH : ShakeLe H) {S : Bytes} (hS : S.length ≤ 32) (b : ℕ)
    (m pk m' sig : Bytes) :
    Gen.keygen (splice H G) S b = Gen.keygen H S b ∧
      Gen.sign (splice H G) (Id.run (Gen.keygen H S b)).2 m =
        Gen.sign H (Id.run (Gen.keygen H S b)).2 m ∧
      Gen.verify (splice H G) pk m' sig = Gen.verify H pk m' sig :=
  ⟨(keygen_eq (agreeShort_splice H G) hH hS b).symm,
    (sign_eq (agreeShort_splice H G) hH (keygen_capped hH hS b) m).symm,
    (verify_eq (agreeShort_splice H G) pk m' sig).symm⟩

end Main

/-! ### The scheme over a permutation -/

section Permutation

open Model

theorem shakeLe_hashesOf (σ : Equiv.Perm KeccakState) : ShakeLe (hashesOf σ) :=
  fun _ _ ↦ le_of_eq Vector.length_toList

/-- Key generation of `Scheme/Spec.lean` under a permutation `σ` returns the value of its twin at
any hash functions that agree with the sponges over `σ` on the range. -/
theorem simulateQ_keygen_eq (σ : Equiv.Perm KeccakState) {H' : Hashes Id}
    (hA : AgreeShort (hashesOf σ) H') {S : Bytes} (hS : S.length ≤ 32) (b : ℕ) :
    simulateQ (permutationImpl σ) (keygen S b) = pure (Id.run (Gen.keygen H' S b)) := by
  rw [simulateQ_keygen, keygen_eq hA (shakeLe_hashesOf σ) hS]

theorem simulateQ_sign_eq (σ : Equiv.Perm KeccakState) {H' : Hashes Id}
    (hA : AgreeShort (hashesOf σ) H') {sk : SecretKey} (hsk : Capped sk) (m : Bytes) :
    simulateQ (permutationImpl σ) (sign sk m) = pure (Id.run (Gen.sign H' sk m)) := by
  rw [simulateQ_sign, sign_eq hA (shakeLe_hashesOf σ) hsk]

theorem simulateQ_verify_eq (σ : Equiv.Perm KeccakState) {H' : Hashes Id}
    (hA : AgreeShort (hashesOf σ) H') (pk m sig : Bytes) :
    simulateQ (permutationImpl σ) (verify pk m sig) = pure (Id.run (Gen.verify H' pk m sig)) := by
  rw [simulateQ_verify, verify_eq hA]

/-- The keys of the scheme are capped: key generation from a 32-byte seed under any permutation. -/
theorem keygen_capped_hashesOf (σ : Equiv.Perm KeccakState) (seed : Vector UInt8 32) (b : ℕ) :
    Capped (Id.run (Gen.keygen (hashesOf σ) seed.toList b)).2 :=
  keygen_capped (shakeLe_hashesOf σ) (by simp) b

/-- The scheme under any permutation `σ` (`Spec.scheme`, whose algorithms run as their twins at
the sponges over `σ`): key generation from a 32-byte seed, signing any message with that key, and
verifying any public key, message and signature make only hash calls in the range. -/
theorem scheme_calls_inRange (σ : Equiv.Perm KeccakState) (seed : Vector UInt8 32) (b : ℕ)
    (m pk m' sig : Bytes) :
    (∀ c ∈ (Gen.keygen (logged (hashesOf σ)) seed.toList b).calls, c.InRange) ∧
      (∀ c ∈ (Gen.sign (logged (hashesOf σ))
        (Id.run (Gen.keygen (hashesOf σ) seed.toList b)).2 m).calls, c.InRange) ∧
      ∀ c ∈ (Gen.verify (logged (hashesOf σ)) pk m' sig).calls, c.InRange :=
  ⟨keygen_calls_inRange (shakeLe_hashesOf σ) (by simp) b,
    keygen_sign_calls_inRange (shakeLe_hashesOf σ) (by simp) b m,
    verify_calls_inRange _ pk m' sig⟩

end Permutation

end leanSphincs.Quantum.InputCap
