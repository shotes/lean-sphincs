module

public import Proof.Spec.Counted
public import Proof.Spec.BridgeKeygen

@[expose] public section

/-! Counting with fixed hash functions, for the scheme of `Scheme/Spec.lean`: the value of a counted
run is the run, and the lengths and permutation calls of the building blocks. -/

namespace leanSphincs.Spec

/-- The permutation calls of key generation with `2^b` kept leaves. -/
def keygenCalls (b : ℕ) : ℕ :=
  1 + 2 ^ b * (6 + V * (W - 1) + 7) + (2 ^ b - 1) +
    (if b < 20 then 1 + ((20 - b) * N - 1) / 136 + (20 - b) else 0)

/-- The most permutation calls of one verification. -/
def verifyCalls : ℕ :=
  1 + (K * (A + 1) + 3) + 3 * (1 + (V * (W - 1) - T) + 7) + 30

/-! ### The monad of counts -/

theorem Counted.pure_fst {α : Type} (a : α) : (pure a : Counted α).1 = a := rfl

theorem Counted.pure_snd {α : Type} (a : α) : (pure a : Counted α).2 = 0 := rfl

theorem Counted.bind_fst {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).1 = (f x.1).1 := rfl

theorem Counted.bind_snd {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).2 = x.2 + (f x.1).2 := rfl

theorem Counted.map_fst {α β : Type} (f : α → β) (x : Counted α) : (f <$> x).1 = f x.1 := rfl

theorem Counted.map_snd {α β : Type} (f : α → β) (x : Counted α) : (f <$> x).2 = x.2 := rfl

/-- The value of a `mapM`: the values. -/
theorem Counted.mapM_fst {α β : Type} (f : α → Counted β) (l : List α) :
    (l.mapM f).1 = l.map fun a ↦ (f a).1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    simp only [Counted.bind_fst, Counted.pure_fst, List.map_cons, ih]

/-- The count of a `mapM`: the sum of the counts. -/
theorem Counted.mapM_snd {α β : Type} (f : α → Counted β) (l : List α) :
    (l.mapM f).2 = (l.map fun a ↦ (f a).2).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    simp only [Counted.bind_snd, Counted.pure_snd, List.map_cons, List.sum_cons, ih, Nat.add_zero]

/-- The count of a `mapM` of calls of one count. -/
theorem Counted.mapM_snd_const {α β : Type} (f : α → Counted β) (c : ℕ) (l : List α)
    (h : ∀ a ∈ l, (f a).2 = c) : (l.mapM f).2 = l.length * c := by
  rw [Counted.mapM_snd]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha),
      h a List.mem_cons_self, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The count of a `mapM` over an indexed list, the count depending on the index only. -/
theorem Counted.mapM_zipIdx_snd {α β : Type} (f : α × ℕ → Counted β) (g : ℕ → ℕ) (l : List α)
    (h : ∀ a ∈ l, ∀ i, (f (a, i)).2 = g i) :
    (l.zipIdx.mapM f).2 = ((List.range l.length).map g).sum := by
  rw [Counted.mapM_snd]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
  exact h _ (List.getElem_mem _) _

/-- The count of a `foldlM` of steps of one count, under an invariant of the position and the
state. -/
theorem Counted.foldlM_snd {α β : Type} (f : β → α → Counted β) (c : ℕ) (Inv : ℕ → β → Prop) :
    ∀ (l : List α) (k : ℕ) (b : β),
      (∀ i (h : i < l.length) b, Inv (k + i) b → Inv (k + i + 1) (f b l[i]).1 ∧ (f b l[i]).2 = c) →
      Inv k b → Inv (k + l.length) (l.foldlM f b).1 ∧ (l.foldlM f b).2 = l.length * c
  | [], k, b, _, hb => ⟨hb, by simp [Counted.pure_snd]⟩
  | a :: l, k, b, h, hb => by
      have h0 := h 0 (by simp) b hb
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      obtain ⟨h3, h4⟩ := Counted.foldlM_snd f c Inv l (k + 1) (f b a).1 (fun i hi b' hb' ↦ by
        have e : k + 1 + i = k + (i + 1) := by omega
        rw [e]
        rw [e] at hb'
        exact h (i + 1) (by simpa using hi) b' hb') h0.1
      have e : k + (a :: l).length = k + 1 + l.length := by
        simp only [List.length_cons]
        omega
      rw [List.foldlM_cons, Counted.bind_fst, Counted.bind_snd, e, h4, h0.2, List.length_cons,
        Nat.succ_mul]
      exact ⟨h3, Nat.add_comm _ _⟩

/-- The count of a `foldlM` of steps of one count, under an invariant of the state. -/
theorem Counted.foldlM_snd' {α β : Type} (f : β → α → Counted β) (c : ℕ) (Inv : β → Prop)
    (l : List α) (b : β) (h : ∀ a ∈ l, ∀ b, Inv b → Inv (f b a).1 ∧ (f b a).2 = c) (hb : Inv b) :
    Inv (l.foldlM f b).1 ∧ (l.foldlM f b).2 = l.length * c :=
  Counted.foldlM_snd f c (fun _ ↦ Inv) l 0 b (fun _ _ b hb ↦ h _ (List.getElem_mem _) b hb) hb

/-! ### Lengths -/

theorem be_length (w x : ℕ) : (be w x).length = w := by simp [be]

theorem adrs_length (l t ty kp w2 w3 : ℕ) : (adrs l t ty kp w2 w3).length = 22 := by
  simp [adrs, be_length]

theorem TAG_length : TAG.length = 11 := by decide +kernel

theorem FRAME_length : FRAME.length = 20 := by decide +kernel

/-- The number of chunks of a list of `c` chunks. -/
theorem chunks_length (c n : ℕ) (hn : 0 < n) (l : Bytes) (hl : l.length = c * n) :
    (chunks l n).length = c := by
  rw [chunks, toChunks_mul n hn c l hl, List.length_map, List.length_range]

/-- The length of a chunk of a list of `c` chunks. -/
theorem chunks_mem_length (c n : ℕ) (hn : 0 < n) (l : Bytes) (hl : l.length = c * n) :
    ∀ x ∈ chunks l n, x.length = n := by
  intro x hx
  rw [chunks, toChunks_mul n hn c l hl, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (List.mem_range.mp hi))
  rw [Nat.succ_mul] at this
  rw [List.length_take, List.length_drop, hl]
  omega

/-- The length of the concatenation of lists of one length. -/
theorem flatten_length_const {α : Type} (n : ℕ) (l : List (List α)) (h : ∀ x ∈ l, x.length = n) :
    l.flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, List.length_append, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx),
      h a List.mem_cons_self, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The digits of a list of `n` digits, read one by one, sum to its sum. -/
theorem sum_map_getD (x : List ℕ) : ((List.range x.length).map (x.getD · 0)).sum = x.sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD, h2]

/-! ### The value of a counted run -/

/-- The counted computation `x` returns the value of `y`. -/
def SameValue {α : Type} (x : Counted α) (y : Id α) : Prop := x.1 = Id.run y

section SameValue

variable {α β γ : Type}

theorem SameValue.of_pure (a : α) : SameValue (Pure.pure a) (Pure.pure a) := rfl

theorem SameValue.bind {x : Counted α} {y : Id α} {f : α → Counted β} {g : α → Id β}
    (hx : SameValue x y) (hf : ∀ a, SameValue (f a) (g a)) : SameValue (x >>= f) (y >>= g) := by
  unfold SameValue at *
  show (f x.1).1 = Id.run (g (Id.run y))
  rw [← hx]
  exact hf _

theorem SameValue.map {x : Counted α} {y : Id α} (hx : SameValue x y) (f : α → β) :
    SameValue (f <$> x) (f <$> y) := by
  unfold SameValue at *
  show f x.1 = f (Id.run y)
  rw [hx]

theorem SameValue.ite {c : Prop} {_ : Decidable c} {x x' : Counted α} {y y' : Id α}
    (h : SameValue x y) (h' : SameValue x' y') :
    SameValue (if c then x else x') (if c then y else y') := by
  split <;> assumption

theorem SameValue.mapM {f : γ → Counted β} {g : γ → Id β} (h : ∀ a, SameValue (f a) (g a))
    (l : List γ) : SameValue (l.mapM f) (l.mapM g) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact SameValue.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ SameValue.of_pure _

theorem SameValue.foldlM {f : β → γ → Counted β} {g : β → γ → Id β}
    (h : ∀ s a, SameValue (f s a) (g s a)) (l : List γ) (s : β) :
    SameValue (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact SameValue.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

end SameValue

section Scheme

variable (H : Hashes Id)

theorem sameValue_keccak256 (data : Bytes) :
    SameValue ((counted H).keccak256 data) (H.keccak256 data) := rfl

theorem sameValue_shake256 (data : Bytes) (length : ℕ) :
    SameValue ((counted H).shake256 data length) (H.shake256 data length) := rfl

theorem sameValue_th (P address x : Bytes) :
    SameValue (Gen.th (counted H) P address x) (Gen.th H P address x) :=
  (sameValue_keccak256 H _).map _

theorem sameValue_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    SameValue (Gen.secrets (counted H) P S count address) (Gen.secrets H P S count address) :=
  (sameValue_shake256 H _ _).map _

/-- `merkle` over a node function whose every value lifts. -/
theorem sameValue_merkle {node : ℕ → ℕ → Bytes → Counted Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, SameValue (node z i x) (node' z i x)) : ∀ (height : ℕ) (leaves : List Bytes),
      SameValue (Gen.merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, _ => SameValue.of_pure _
  | height + 1, leaves => by
    rw [Gen.merkle, Gen.merkle]
    exact (sameValue_merkle h height leaves).bind fun _ ↦
      (SameValue.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ SameValue.of_pure _

theorem sameValue_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    SameValue (Gen.chain (counted H) P layer tree leaf i value start stop)
      (Gen.chain H P layer tree leaf i value start stop) :=
  SameValue.foldlM (fun _ _ ↦ sameValue_th H _ _ _) _ _

theorem sameValue_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    SameValue (Gen.digits (counted H) P layer tree leaf M counter)
      (Gen.digits H P layer tree leaf M counter) :=
  ((sameValue_keccak256 H _).map _).bind fun _ ↦ SameValue.of_pure _

theorem sameValue_wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) :
    SameValue (Gen.wotsSecrets (counted H) P S layer tree leaf) (Gen.wotsSecrets H P S layer tree leaf) :=
  sameValue_secrets H _ _ _ _

theorem sameValue_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    SameValue (Gen.wotsPk (counted H) P S layer tree leaf) (Gen.wotsPk H P S layer tree leaf) :=
  (sameValue_wotsSecrets H _ _ _ _ _).bind fun _ ↦
    (SameValue.mapM (fun ⟨_, _⟩ ↦ sameValue_chain H _ _ _ _ _ _ _ _) _).bind fun _ ↦ sameValue_th H _ _ _

theorem sameValue_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    SameValue (Gen.wotsCounter (counted H) P layer tree leaf M attempts c)
      (Gen.wotsCounter H P layer tree leaf M attempts c)
  | 0, _ => SameValue.of_pure _
  | attempts + 1, c => by
    rw [Gen.wotsCounter, Gen.wotsCounter]
    exact (sameValue_digits H _ _ _ _ _ _).bind fun _ ↦
      SameValue.ite (SameValue.of_pure _) (sameValue_wotsCounter P layer tree leaf M attempts (c + 1))

theorem sameValue_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    SameValue (Gen.wotsSign (counted H) P S layer tree leaf M) (Gen.wotsSign H P S layer tree leaf M) := by
  unfold Gen.wotsSign
  exact (sameValue_wotsCounter H _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => SameValue.of_pure _
    | some (_, _) => (sameValue_wotsSecrets H _ _ _ _ _).bind fun _ ↦
        (SameValue.mapM (fun ⟨_, _⟩ ↦ sameValue_chain H _ _ _ _ _ _ _ _) _).bind fun _ ↦ SameValue.of_pure _

theorem sameValue_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    SameValue (Gen.treeNode (counted H) P layer tree z i x) (Gen.treeNode H P layer tree z i x) :=
  sameValue_th H _ _ _

theorem sameValue_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    SameValue (Gen.forsNode (counted H) P tree leaf c z i x) (Gen.forsNode H P tree leaf c z i x) :=
  sameValue_th H _ _ _

theorem sameValue_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    SameValue (Gen.forsSign (counted H) P S tree leaf indices) (Gen.forsSign H P S tree leaf indices) :=
  (SameValue.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (sameValue_secrets H _ _ _ _).bind fun _ ↦
      (SameValue.mapM (fun ⟨_, _⟩ ↦ sameValue_forsNode H P tree leaf c _ _ _) _).bind fun _ ↦
        (sameValue_merkle (sameValue_forsNode H P tree leaf c) _ _).bind fun _ ↦ SameValue.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (sameValue_th H _ _ _).bind fun _ ↦ SameValue.of_pure _

theorem sameValue_digest (R P root m : Bytes) :
    SameValue (Gen.digest (counted H) R P root m) (Gen.digest H R P root m) :=
  (sameValue_keccak256 H _).bind fun _ ↦ SameValue.of_pure _

theorem sameValue_keygen (S : Bytes) (b : ℕ) :
    SameValue (Gen.keygen (counted H) S b) (Gen.keygen H S b) := by
  unfold Gen.keygen
  refine (sameValue_shake256 H _ _).bind fun _ ↦
    (SameValue.mapM (fun _ ↦ sameValue_wotsPk H _ _ _ _ _) _).bind fun _ ↦
      (sameValue_merkle (sameValue_treeNode H _ _ _) _ _).bind fun _ ↦
        SameValue.ite ((sameValue_secrets H _ _ _ _).bind fun _ ↦ ?_) ((SameValue.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (SameValue.foldlM (fun _ ⟨_, _⟩ ↦ sameValue_treeNode H _ _ _ _ _ _) _ _).bind fun _ ↦
      SameValue.of_pure _

theorem sameValue_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    SameValue (Gen.randomizer (counted H) sk m attempts R) (Gen.randomizer H sk m attempts R)
  | 0, _ => SameValue.of_pure _
  | attempts + 1, R => by
    rw [Gen.randomizer, Gen.randomizer]
    exact (sameValue_digest H _ _ _ _).bind fun ⟨_, _⟩ ↦
      SameValue.ite (SameValue.of_pure _) (sameValue_randomizer sk m attempts _)

theorem sameValue_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    SameValue (Gen.signLayer (counted H) sk index layer M) (Gen.signLayer H sk index layer M) := by
  unfold Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (sameValue_wotsSign H _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => SameValue.of_pure _
    | some _ => SameValue.ite
        ((SameValue.mapM (fun _ ↦ sameValue_wotsPk H _ _ _ _ _) _).bind fun _ ↦
          (sameValue_merkle (sameValue_treeNode H _ _ _) _ _).bind fun _ ↦ SameValue.of_pure _)
        (SameValue.of_pure _)

theorem sameValue_sign (sk : SecretKey) (m : Bytes) :
    SameValue (Gen.sign (counted H) sk m) (Gen.sign H sk m) := by
  unfold Gen.sign
  have hr := sameValue_randomizer H sk m
  have hf := sameValue_forsSign H sk.P sk.S
  have hl := sameValue_signLayer H sk
  generalize Gen.randomizer (counted H) sk m = r at hr ⊢
  generalize Gen.randomizer H sk m = r' at hr ⊢
  generalize Gen.forsSign (counted H) sk.P sk.S = f at hf ⊢
  generalize Gen.forsSign H sk.P sk.S = f' at hf ⊢
  generalize Gen.signLayer (counted H) sk = l at hl ⊢
  generalize Gen.signLayer H sk = l' at hl ⊢
  refine SameValue.ite (SameValue.of_pure _) ((sameValue_keccak256 H _).bind fun _ ↦
    (hr _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact SameValue.of_pure _
  · exact (hf _ _ _).bind fun ⟨_, _⟩ ↦
      (hl _ _ _).bind fun r0 ↦
        match r0 with
        | none => SameValue.of_pure _
        | some (_, _) => (hl _ _ _).bind fun r1 ↦
            match r1 with
            | none => SameValue.of_pure _
            | some (_, _) => (hl _ _ _).bind fun r2 ↦
                match r2 with
                | none => SameValue.of_pure _
                | some (_, _) => SameValue.of_pure _

end Scheme

theorem keygen_counted_fst (H : Hashes Id) (S : Bytes) (b : ℕ) :
    (Gen.keygen (counted H) S b).run.1 = Id.run (Gen.keygen H S b) :=
  sameValue_keygen H S b

theorem sign_counted_fst (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    (Gen.sign (counted H) sk m).run.1 = Id.run (Gen.sign H sk m) :=
  sameValue_sign H sk m

/-! ### The counts: the tweakable hash and the secrets -/

variable (H : Hashes Id)

theorem th_snd (P a x : Bytes) :
    (Gen.th (counted H) P a x).2 = (P ++ a ++ x).length / 136 + 1 := rfl

/-- One call for a short input. -/
theorem th_calls (P a x : Bytes) (hP : P.length = N) (ha : a.length = 22) (hx : x.length ≤ 93) :
    (Gen.th (counted H) P a x).2 = 1 := by
  rw [th_snd, List.length_append, List.length_append, hP, ha]
  simp only [N]
  omega

theorem th_length (hH : H.Sized) (P a x : Bytes) : (Gen.th (counted H) P a x).1.length = N := by
  show ((H.keccak256 (P ++ a ++ x)).take N).length = N
  rw [List.length_take, hH.keccak256]
  decide

theorem secrets_snd (P S : Bytes) (count : ℕ) (a : Bytes) :
    (Gen.secrets (counted H) P S count a).2 =
      (P ++ a ++ S).length / 136 + 1 + (count * N - 1) / 136 := rfl

theorem secrets_calls (P S : Bytes) (count : ℕ) (a : Bytes) (hP : P.length = N)
    (hS : S.length = 32) (ha : a.length = 22) :
    (Gen.secrets (counted H) P S count a).2 = 1 + (count * N - 1) / 136 := by
  rw [secrets_snd, List.length_append, List.length_append, hP, ha, hS]
  simp only [N]

theorem secrets_length (hH : H.Sized) (P S : Bytes) (count : ℕ) (a : Bytes) :
    (Gen.secrets (counted H) P S count a).1.length = count :=
  chunks_length count N (by decide) _ (hH.shake256 _ _)

theorem secrets_mem_length (hH : H.Sized) (P S : Bytes) (count : ℕ) (a : Bytes) :
    ∀ x ∈ (Gen.secrets (counted H) P S count a).1, x.length = N :=
  chunks_mem_length count N (by decide) _ (hH.shake256 _ _)

/-! ### Chains and one-time keys -/

/-- A chain makes one call per step, and its values have `N` bytes. -/
theorem chain_calls (hH : H.Sized) (P : Bytes) (l t leaf i : ℕ) (v : Bytes) (s e : ℕ)
    (hP : P.length = N) (hv : v.length = N) :
    (Gen.chain (counted H) P l t leaf i v s e).1.length = N ∧
      (Gen.chain (counted H) P l t leaf i v s e).2 = e - s := by
  unfold Gen.chain
  have := Counted.foldlM_snd' (fun value j ↦ Gen.th (counted H) P (adrs l t CHAIN leaf i j) value)
    1 (fun b ↦ b.length = N) (List.range' s (e - s)) v
    (fun a _ b hb ↦ ⟨th_length H hH _ _ _,
      th_calls H _ _ _ hP (adrs_length ..) (by rw [hb]; decide)⟩) hv
  simpa using this

theorem wotsSecrets_calls (P S : Bytes) (l t leaf : ℕ) (hP : P.length = N) (hS : S.length = 32) :
    (Gen.wotsSecrets (counted H) P S l t leaf).2 = 6 :=
  secrets_calls H P S V _ hP hS (adrs_length ..)

/-- A one-time public key: the secrets, the chains and the compression. -/
theorem wotsPk_calls (hH : H.Sized) (P S : Bytes) (l t leaf : ℕ) (hP : P.length = N)
    (hS : S.length = 32) :
    (Gen.wotsPk (counted H) P S l t leaf).1.length = N ∧
      (Gen.wotsPk (counted H) P S l t leaf).2 = 6 + V * (W - 1) + 7 := by
  unfold Gen.wotsPk
  simp only [Counted.bind_fst, Counted.bind_snd]
  refine ⟨th_length H hH _ _ _, ?_⟩
  have hmem : ∀ p ∈ (Gen.wotsSecrets (counted H) P S l t leaf).1.zipIdx, p.1.length = N :=
    fun p hp ↦ secrets_mem_length H hH _ _ _ _ _ (List.fst_mem_of_mem_zipIdx hp)
  rw [wotsSecrets_calls H P S l t leaf hP hS, Counted.mapM_snd_const _ (W - 1) _ (fun p hp ↦ by
    simpa using (chain_calls H hH P l t leaf p.2 p.1 0 (W - 1) hP (hmem p hp)).2),
    List.length_zipIdx, Gen.wotsSecrets, secrets_length H hH, th_snd, List.length_append,
    List.length_append, hP, adrs_length, flatten_length_const N _ (fun x hx ↦ by
      rw [Counted.mapM_fst, List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact (chain_calls H hH P l t leaf p.2 p.1 0 (W - 1) hP (hmem p hp)).1),
    Counted.mapM_fst, List.length_map, List.length_zipIdx, secrets_length H hH]
  decide

/-! ### Trees -/

/-- The last of `n + 1` levels. -/
theorem getD_eq_getLastD {α : Type} (l : List α) (n : ℕ) (d : α) (h : l.length = n + 1) :
    l.getD n d = l.getLastD d := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, h,
    Nat.add_sub_cancel]

/-- Two children of `N` bytes. -/
theorem pair_length (low : List Bytes) (hmem : ∀ x ∈ low, x.length = N) (i : ℕ)
    (hi : i < low.length / 2) :
    (low.getD (2 * i) [] ++ low.getD (2 * i + 1) []).length = 2 * N := by
  rw [List.length_append, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _)]
  omega

/-- A path of siblings of `N` bytes: one call per sibling. -/
theorem climb_calls (node : ℕ → ℕ → Bytes → Counted Bytes)
    (hnode : ∀ z i x, x.length = 2 * N → (node z i x).1.length = N ∧ (node z i x).2 = 1)
    (value : Bytes) (index : ℕ) (path : List Bytes) (hv : value.length = N)
    (hp : ∀ x ∈ path, x.length = N) :
    (Gen.climb node value index path).1.length = N ∧
      (Gen.climb node value index path).2 = path.length := by
  unfold Gen.climb
  have key : ∀ f : Bytes → Bytes × ℕ → Counted Bytes,
      (∀ a ∈ path.zipIdx, ∀ b : Bytes, b.length = N → (f b a).1.length = N ∧ (f b a).2 = 1) →
      (path.zipIdx.foldlM f value).1.length = N ∧ (path.zipIdx.foldlM f value).2 = path.length :=
    fun f hf ↦ by
      have := Counted.foldlM_snd' f 1 (fun b ↦ b.length = N) path.zipIdx value hf hv
      rwa [List.length_zipIdx, Nat.mul_one] at this
  refine key _ ?_
  rintro ⟨s, z⟩ hsz b hb
  have hs := hp s (List.fst_mem_of_mem_zipIdx hsz)
  refine hnode _ _ _ ?_
  split <;> rw [List.length_append, hb, hs] <;> omega

theorem treeNode_calls (hH : H.Sized) (P : Bytes) (l t : ℕ) (hP : P.length = N) (z i : ℕ)
    (x : Bytes) (hx : x.length = 2 * N) :
    (Gen.treeNode (counted H) P l t z i x).1.length = N ∧
      (Gen.treeNode (counted H) P l t z i x).2 = 1 :=
  ⟨th_length H hH _ _ _, th_calls H _ _ _ hP (adrs_length ..) (by rw [hx]; decide)⟩

theorem forsNode_calls (hH : H.Sized) (P : Bytes) (t leaf c : ℕ) (hP : P.length = N) (z i : ℕ)
    (x : Bytes) (hx : x.length ≤ 2 * N) :
    (Gen.forsNode (counted H) P t leaf c z i x).1.length = N ∧
      (Gen.forsNode (counted H) P t leaf c z i x).2 = 1 :=
  ⟨th_length H hH _ _ _, th_calls H _ _ _ hP (adrs_length ..) (by
    have : 2 * N ≤ 93 := by decide
    omega)⟩

/-! ### Digits and digests -/

theorem digits_snd (P : Bytes) (l t leaf : ℕ) (M c : Bytes) :
    (Gen.digits (counted H) P l t leaf M c).2 =
      (P ++ adrs l t ENCODING leaf ++ M ++ c).length / 136 + 1 := rfl

theorem digits_calls (P : Bytes) (l t leaf : ℕ) (M c : Bytes) (hP : P.length = N)
    (hM : M.length = N) (hc : c.length = 4) : (Gen.digits (counted H) P l t leaf M c).2 = 1 := by
  rw [digits_snd, List.length_append, List.length_append, List.length_append, hP, adrs_length, hM,
    hc]
  decide

theorem digits_length (P : Bytes) (l t leaf : ℕ) (M c : Bytes) :
    (Id.run (Gen.digits H P l t leaf M c)).length = V := by
  show ((List.range V).map _).length = V
  rw [List.length_map, List.length_range]

theorem digest_snd (R P root m : Bytes) :
    (Gen.digest (counted H) R P root m).2 = (R ++ P ++ root ++ FRAME ++ m).length / 136 + 1 := rfl

theorem digest_calls (R P root m : Bytes) (hR : R.length = N) (hP : P.length = N)
    (hroot : root.length = N) (hm : m.length = MSG_LEN) :
    (Gen.digest (counted H) R P root m).2 = 1 := by
  rw [digest_snd, List.length_append, List.length_append, List.length_append, List.length_append,
    hR, hP, hroot, hm, FRAME_length]
  decide

theorem digest_indices_length (R P root m : Bytes) :
    (Id.run (Gen.digest H R P root m)).2.length = K := by
  show ((List.range K).map _).length = K
  rw [List.length_map, List.length_range]

end leanSphincs.Spec
