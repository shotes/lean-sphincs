module

public import Proof.Quantum.Games.Verifier
public import Proof.Spec.CountBlocks

@[expose] public section

/-! Permutation footprints of the honest key generation and signer, at fixed hash functions that
may vary with the permutation. `Foot π x y`: the counted run `x` at `π` is the value of `y π`, and
`y τ = y π` whenever `τ` answers like `π` on a list of at most `x.2` basis queries. Every block of
the scheme preserves `Foot` when the two hash functions do (`Leaves`). -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec

/-- The counted run `x` at `π` computes `y π`, and `y` is constant on the permutations that agree
with `π` on at most `x.2` basis queries. -/
def Foot (π : Equiv.Perm KeccakState) {α : Type} (x : Counted α)
    (y : Equiv.Perm KeccakState → Id α) : Prop :=
  x.1 = (y π).run ∧ ∃ L : List BasisQuery, L.length ≤ x.2 ∧
    ∀ τ, (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) → y τ = y π

namespace Foot

variable {π : Equiv.Perm KeccakState} {α β γ : Type}

/-- A family that does not depend on the permutation needs no query. -/
theorem const {x : Counted α} {y : Equiv.Perm KeccakState → Id α} (h : ∀ τ, y τ = y π)
    (e : x.1 = (y π).run) : Foot π x y :=
  ⟨e, [], Nat.zero_le _, fun τ _ ↦ h τ⟩

theorem of_pure (a : α) : Foot π (pure a) fun _ ↦ pure a :=
  const (fun _ ↦ rfl) rfl

/-- Same values, a larger count. -/
theorem weaken {x x' : Counted α} {y y' : Equiv.Perm KeccakState → Id α} (h : Foot π x y)
    (e : x'.1 = x.1) (hc : x.2 ≤ x'.2) (hy : ∀ τ, y' τ = y τ) : Foot π x' y' := by
  obtain ⟨h1, L, hL, hτ⟩ := h
  exact ⟨e.trans (h1.trans (congrArg Id.run (hy π).symm)), L, Nat.le_trans hL hc,
    fun τ hτ' ↦ (hy τ).trans ((hτ τ hτ').trans (hy π).symm)⟩

theorem bind {x : Counted α} {y : Equiv.Perm KeccakState → Id α} {f : α → Counted β}
    {g : Equiv.Perm KeccakState → α → Id β} (hx : Foot π x y)
    (hf : ∀ a, Foot π (f a) fun τ ↦ g τ a) : Foot π (x >>= f) fun τ ↦ y τ >>= g τ := by
  obtain ⟨e1, L1, h1, k1⟩ := hx
  obtain ⟨e2, L2, h2, k2⟩ := hf x.1
  refine ⟨?_, L1 ++ L2, ?_, fun τ hτ ↦ ?_⟩
  · rw [Counted.bind_fst, e2, e1]
    rfl
  · rw [List.length_append, Counted.bind_snd]
    omega
  · have hy : y τ = y π := k1 τ fun t ht ↦ hτ t (List.mem_append_left _ ht)
    have hg : g τ x.1 = g π x.1 := k2 τ fun t ht ↦ hτ t (List.mem_append_right _ ht)
    have : g τ (y τ).run = g π (y π).run := by
      rw [hy, ← e1]
      exact hg
    exact this

theorem map {x : Counted α} {y : Equiv.Perm KeccakState → Id α} (hx : Foot π x y) (f : α → β) :
    Foot π (f <$> x) fun τ ↦ f <$> y τ := by
  obtain ⟨e, L, h, k⟩ := hx
  exact ⟨congrArg f e, L, h, fun τ hτ ↦ congrArg (f <$> ·) (k τ hτ)⟩

theorem ite {c : Prop} {_ : Decidable c} {x x' : Counted α}
    {y y' : Equiv.Perm KeccakState → Id α} (h : Foot π x y) (h' : Foot π x' y') :
    Foot π (if c then x else x') fun τ ↦ if c then y τ else y' τ := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact h
  · simp only [hc, ↓reduceIte]
    exact h'

theorem mapM {f : γ → Counted β} {g : Equiv.Perm KeccakState → γ → Id β}
    (h : ∀ a, Foot π (f a) fun τ ↦ g τ a) (l : List γ) :
    Foot π (l.mapM f) fun τ ↦ l.mapM (g τ) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ of_pure _

theorem foldlM {f : β → γ → Counted β} {g : Equiv.Perm KeccakState → β → γ → Id β}
    (h : ∀ s a, Foot π (f s a) fun τ ↦ g τ s a) (l : List γ) (s : β) :
    Foot π (l.foldlM f s) fun τ ↦ l.foldlM (g τ) s := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

end Foot

/-- Both hash functions of the family `H` have footprints at `π`, within the counted calls. -/
structure Leaves (π : Equiv.Perm KeccakState) (H : Equiv.Perm KeccakState → Hashes Id) :
    Prop where
  keccak256 : ∀ x, Foot π ((Spec.counted (H π)).keccak256 x) fun τ ↦ (H τ).keccak256 x
  shake256 : ∀ x n, Foot π ((Spec.counted (H π)).shake256 x n) fun τ ↦ (H τ).shake256 x n

variable {π : Equiv.Perm KeccakState}

/-- `merkle` over a node function whose every value has a footprint. -/
theorem foot_merkle {node : ℕ → ℕ → Bytes → Counted Bytes}
    {node' : Equiv.Perm KeccakState → ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, Foot π (node z i x) fun τ ↦ node' τ z i x) : ∀ (height : ℕ) (leaves : List Bytes),
      Foot π (Gen.merkle node height leaves) fun τ ↦ Gen.merkle (node' τ) height leaves
  | 0, _ => Foot.of_pure _
  | height + 1, leaves => by
    simp only [Gen.merkle]
    exact (foot_merkle h height leaves).bind fun _ ↦
      (Foot.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ Foot.of_pure _

section Scheme

variable {H : Equiv.Perm KeccakState → Hashes Id} (hH : Leaves π H)
include hH

theorem foot_th (P address x : Bytes) :
    Foot π (Gen.th (Spec.counted (H π)) P address x) fun τ ↦ Gen.th (H τ) P address x :=
  (hH.keccak256 _).map _

theorem foot_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    Foot π (Gen.secrets (Spec.counted (H π)) P S count address)
      fun τ ↦ Gen.secrets (H τ) P S count address :=
  (hH.shake256 _ _).map _

theorem foot_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Foot π (Gen.chain (Spec.counted (H π)) P layer tree leaf i value start stop)
      fun τ ↦ Gen.chain (H τ) P layer tree leaf i value start stop :=
  Foot.foldlM (fun _ _ ↦ foot_th hH _ _ _) _ _

theorem foot_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Foot π (Gen.digits (Spec.counted (H π)) P layer tree leaf M counter)
      fun τ ↦ Gen.digits (H τ) P layer tree leaf M counter :=
  ((hH.keccak256 _).map _).bind fun _ ↦ Foot.of_pure _

theorem foot_wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) :
    Foot π (Gen.wotsSecrets (Spec.counted (H π)) P S layer tree leaf)
      fun τ ↦ Gen.wotsSecrets (H τ) P S layer tree leaf :=
  foot_secrets hH _ _ _ _

theorem foot_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    Foot π (Gen.wotsPk (Spec.counted (H π)) P S layer tree leaf)
      fun τ ↦ Gen.wotsPk (H τ) P S layer tree leaf :=
  (foot_wotsSecrets hH _ _ _ _ _).bind fun _ ↦
    (Foot.mapM (fun ⟨_, _⟩ ↦ foot_chain hH _ _ _ _ _ _ _ _) _).bind fun _ ↦ foot_th hH _ _ _

theorem foot_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    Foot π (Gen.wotsCounter (Spec.counted (H π)) P layer tree leaf M attempts c)
      fun τ ↦ Gen.wotsCounter (H τ) P layer tree leaf M attempts c
  | 0, _ => Foot.of_pure _
  | attempts + 1, c => by
    simp only [Gen.wotsCounter]
    exact (foot_digits hH _ _ _ _ _ _).bind fun _ ↦
      Foot.ite (Foot.of_pure _) (foot_wotsCounter P layer tree leaf M attempts (c + 1))

theorem foot_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    Foot π (Gen.wotsSign (Spec.counted (H π)) P S layer tree leaf M)
      fun τ ↦ Gen.wotsSign (H τ) P S layer tree leaf M := by
  unfold Gen.wotsSign
  exact (foot_wotsCounter hH _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Foot.of_pure _
    | some (_, _) => (foot_wotsSecrets hH _ _ _ _ _).bind fun _ ↦
        (Foot.mapM (fun ⟨_, _⟩ ↦ foot_chain hH _ _ _ _ _ _ _ _) _).bind fun _ ↦
          Foot.of_pure _

theorem foot_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    Foot π (Gen.treeNode (Spec.counted (H π)) P layer tree z i x)
      fun τ ↦ Gen.treeNode (H τ) P layer tree z i x :=
  foot_th hH _ _ _

theorem foot_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    Foot π (Gen.forsNode (Spec.counted (H π)) P tree leaf c z i x)
      fun τ ↦ Gen.forsNode (H τ) P tree leaf c z i x :=
  foot_th hH _ _ _

theorem foot_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    Foot π (Gen.forsSign (Spec.counted (H π)) P S tree leaf indices)
      fun τ ↦ Gen.forsSign (H τ) P S tree leaf indices :=
  (Foot.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (foot_secrets hH _ _ _ _).bind fun _ ↦
      (Foot.mapM (fun ⟨_, _⟩ ↦ foot_forsNode hH P tree leaf c _ _ _) _).bind fun _ ↦
        (foot_merkle (foot_forsNode hH P tree leaf c) _ _).bind fun _ ↦ Foot.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (foot_th hH _ _ _).bind fun _ ↦ Foot.of_pure _

theorem foot_digest (R P root m : Bytes) :
    Foot π (Gen.digest (Spec.counted (H π)) R P root m) fun τ ↦ Gen.digest (H τ) R P root m :=
  (hH.keccak256 _).bind fun _ ↦ Foot.of_pure _

theorem foot_keygen (S : Bytes) (b : ℕ) :
    Foot π (Gen.keygen (Spec.counted (H π)) S b) fun τ ↦ Gen.keygen (H τ) S b := by
  unfold Gen.keygen
  refine (hH.shake256 _ _).bind fun _ ↦
    (Foot.mapM (fun _ ↦ foot_wotsPk hH _ _ _ _ _) _).bind fun _ ↦
      (foot_merkle (foot_treeNode hH _ _ _) _ _).bind fun _ ↦
        Foot.ite ((foot_secrets hH _ _ _ _).bind fun _ ↦ ?_) ((Foot.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (Foot.foldlM (fun _ ⟨_, _⟩ ↦ foot_treeNode hH _ _ _ _ _ _) _ _).bind fun _ ↦
      Foot.of_pure _

theorem foot_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    Foot π (Gen.randomizer (Spec.counted (H π)) sk m attempts R)
      fun τ ↦ Gen.randomizer (H τ) sk m attempts R
  | 0, _ => Foot.of_pure _
  | attempts + 1, R => by
    simp only [Gen.randomizer]
    exact (foot_digest hH _ _ _ _).bind fun ⟨_, _⟩ ↦
      Foot.ite (Foot.of_pure _) (foot_randomizer sk m attempts _)

theorem foot_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    Foot π (Gen.signLayer (Spec.counted (H π)) sk index layer M)
      fun τ ↦ Gen.signLayer (H τ) sk index layer M := by
  unfold Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (foot_wotsSign hH _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Foot.of_pure _
    | some _ => Foot.ite
        ((Foot.mapM (fun _ ↦ foot_wotsPk hH _ _ _ _ _) _).bind fun _ ↦
          (foot_merkle (foot_treeNode hH _ _ _) _ _).bind fun _ ↦ Foot.of_pure _)
        (Foot.of_pure _)

theorem foot_sign (sk : SecretKey) (m : Bytes) :
    Foot π (Gen.sign (Spec.counted (H π)) sk m) fun τ ↦ Gen.sign (H τ) sk m := by
  unfold Gen.sign
  refine Foot.ite (Foot.of_pure _) ((hH.keccak256 _).bind fun _ ↦
    (foot_randomizer hH _ _ _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact Foot.of_pure _
  · exact (foot_forsSign hH _ _ _ _ _).bind fun ⟨_, _⟩ ↦
      (foot_signLayer hH _ _ _ _).bind fun r0 ↦
        match r0 with
        | none => Foot.of_pure _
        | some (_, _) => (foot_signLayer hH _ _ _ _).bind fun r1 ↦
            match r1 with
            | none => Foot.of_pure _
            | some (_, _) => (foot_signLayer hH _ _ _ _).bind fun r2 ↦
                match r2 with
                | none => Foot.of_pure _
                | some (_, _) => Foot.of_pure _

end Scheme

end leanSphincs.QuantumGame.Qrpm
