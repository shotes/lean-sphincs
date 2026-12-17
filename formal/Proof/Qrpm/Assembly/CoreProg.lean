module

public import Proof.Spec.LiftSpec
public import Scheme.Keccak

@[expose] public section

/-! # Honest algorithms as adaptive classical permutation programs

`Prog Q A` is the free monad of adaptive classical calls `Q → A`, in `Type → Type`, so that the
hash-parametric algorithms `Spec.Gen` run in it (`PermProg`: forward calls to one permutation of
`KeccakState`). `Prog.eval φ` answers every call by `φ`. `HashLifts` relates hashes in `Prog` to
hashes in `Id`; then every algorithm of `Spec.Gen` over
the `Prog` hashes evaluates to the same algorithm over the `Id` hashes (`lifts_keygen`,
`lifts_sign`, `lifts_verify`). Nothing is assumed about the permutation; the relation is pointwise
in `φ`. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open Spec Model

/-- Adaptive forward calls to one permutation. -/
inductive Prog (Q A : Type) (α : Type) : Type where
  | pure (a : α)
  | call (q : Q) (k : A → Prog Q A α)

namespace Prog

variable {Q A α β : Type}

def bind : Prog Q A α → (α → Prog Q A β) → Prog Q A β
  | .pure a, f => f a
  | .call q k, f => .call q fun y ↦ (k y).bind f

instance : Monad (Prog Q A) where
  pure := Prog.pure
  bind := Prog.bind

theorem bind_pure_comp_id (x : Prog Q A α) : x.bind (fun a ↦ Prog.pure a) = x := by
  induction x with
  | pure a => rfl
  | call q k ih => exact congrArg (Prog.call q) (funext ih)

theorem bind_assoc' {γ : Type} (x : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) :
    (x.bind f).bind g = x.bind fun a ↦ (f a).bind g := by
  induction x with
  | pure a => rfl
  | call q k ih => exact congrArg (Prog.call q) (funext ih)

instance : LawfulMonad (Prog Q A) := LawfulMonad.mk'
  (id_map := fun x ↦ bind_pure_comp_id x)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := fun x f g ↦ bind_assoc' x f g)

/-- One call. -/
def query (q : Q) : Prog Q A A := .call q .pure

/-- Answer every call by `φ`. -/
def eval (φ : Q → A) : Prog Q A α → α
  | .pure a => a
  | .call q k => eval φ (k (φ q))

variable (φ : Q → A)

theorem eval_bind (x : Prog Q A α) (f : α → Prog Q A β) :
    eval φ (x >>= f) = eval φ (f (eval φ x)) := by
  induction x with
  | pure a => rfl
  | call q k ih => exact ih (φ q)

theorem eval_pure (a : α) : eval φ (Pure.pure a : Prog Q A α) = a := rfl

theorem eval_map (f : α → β) (x : Prog Q A α) : eval φ (f <$> x) = f (eval φ x) :=
  eval_bind φ x _

end Prog

/-- The value of a program at `φ` is the value of an `Id` computation. -/
def Lifts {Q A : Type} (φ : Q → A) {α : Type} (x : Prog Q A α) (y : Id α) : Prop :=
  x.eval φ = Id.run y

section Lifts

variable {Q A : Type} {φ : Q → A} {α β γ : Type}

theorem Lifts.of_pure (a : α) : Lifts φ (Pure.pure a) (Pure.pure a) := rfl

theorem Lifts.bind {x : Prog Q A α} {y : Id α} {f : α → Prog Q A β} {g : α → Id β}
    (hx : Lifts φ x y) (hf : ∀ a, Lifts φ (f a) (g a)) : Lifts φ (x >>= f) (y >>= g) := by
  unfold Lifts at *
  rw [Prog.eval_bind, hx, hf]
  rfl

theorem Lifts.map {x : Prog Q A α} {y : Id α} (hx : Lifts φ x y) (f : α → β) :
    Lifts φ (f <$> x) (f <$> y) := by
  unfold Lifts at *
  rw [Prog.eval_map, hx]
  rfl

theorem Lifts.ite {c : Prop} {_ : Decidable c} {x x' : Prog Q A α} {y y' : Id α}
    (h : Lifts φ x y) (h' : Lifts φ x' y') :
    Lifts φ (if c then x else x') (if c then y else y') := by
  split <;> assumption

theorem Lifts.mapM {f : γ → Prog Q A β} {g : γ → Id β} (h : ∀ a, Lifts φ (f a) (g a)) (l : List γ) :
    Lifts φ (l.mapM f) (l.mapM g) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ Lifts.of_pure _

theorem Lifts.foldlM {f : β → γ → Prog Q A β} {g : β → γ → Id β} (h : ∀ s a, Lifts φ (f s a) (g s a))
    (l : List γ) (s : β) : Lifts φ (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

theorem Lifts.query (x : Q) : Lifts φ (Prog.query x) (Pure.pure (φ x)) := rfl

/-- Calls of one permutation of `KeccakState`. -/
abbrev PermProg := Prog KeccakState KeccakState

theorem Lifts.absorbWith {φ : KeccakState → KeccakState} {π : KeccakState → PermProg KeccakState}
    {π' : KeccakState → Id KeccakState}
    (h : ∀ x, Lifts φ (π x) (π' x)) (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
      Lifts φ (Keccak.absorbWith π first n s d) (Keccak.absorbWith π' first n s d)
  | 0, _, _ => h _
  | n + 1, _, _ => (h _).bind fun _ ↦ Lifts.absorbWith h first n _ _

theorem Lifts.keccak256With {φ : KeccakState → KeccakState}
    {π : KeccakState → PermProg KeccakState}
    {π' : KeccakState → Id KeccakState} (h : ∀ x, Lifts φ (π x) (π' x)) (data : List UInt8) :
    Lifts φ (Keccak.keccak256With π data) (Keccak.keccak256With π' data) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ Lifts.of_pure _

end Lifts

/-- Two hash interfaces related at `φ`. -/
structure HashLifts {Q A : Type} (φ : Q → A) (H : Hashes (Prog Q A)) (G : Hashes Id) : Prop where
  keccak256 : ∀ x, Lifts φ (H.keccak256 x) (G.keccak256 x)
  shake256 : ∀ x n, Lifts φ (H.shake256 x n) (G.shake256 x n)

/-- Keccak-256 over the called permutation. -/
def keccakProg (data : Bytes) : PermProg Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With Prog.query data

theorem lifts_keccakProg (σ : Equiv.Perm KeccakState) (data : Bytes) :
    Lifts σ (keccakProg data) ((hashesOf σ).keccak256 data) :=
  (Lifts.keccak256With (fun x ↦ Lifts.query x) data).map Keccak.digestBytes

namespace Gen

variable {Q A : Type} {φ : Q → A} {H : Hashes (Prog Q A)} {G : Hashes Id} (h : HashLifts φ H G)
include h

theorem lifts_th (P address x : Bytes) : Lifts φ (Gen.th H P address x) (Gen.th G P address x) :=
  (h.keccak256 _).map _

theorem lifts_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    Lifts φ (Gen.secrets H P S count address) (Gen.secrets G P S count address) :=
  (h.shake256 _ _).map _

omit h in
theorem lifts_merkle {node : ℕ → ℕ → Bytes → Prog Q A Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, Lifts φ (node z i x) (node' z i x)) : ∀ (height : ℕ) (leaves : List Bytes),
      Lifts φ (Gen.merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, _ => Lifts.of_pure _
  | height + 1, leaves => by
    rw [Gen.merkle, Gen.merkle]
    exact (lifts_merkle h height leaves).bind fun _ ↦
      (Lifts.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ Lifts.of_pure _

omit h in
theorem lifts_climb {node : ℕ → ℕ → Bytes → Prog Q A Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, Lifts φ (node z i x) (node' z i x)) (value : Bytes) (index : ℕ)
    (path : List Bytes) :
    Lifts φ (Gen.climb node value index path) (Gen.climb node' value index path) :=
  Lifts.foldlM (fun _ ⟨_, _⟩ ↦ h _ _ _) _ _

theorem lifts_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Lifts φ (Gen.chain H P layer tree leaf i value start stop)
      (Gen.chain G P layer tree leaf i value start stop) :=
  Lifts.foldlM (fun _ _ ↦ lifts_th h _ _ _) _ _

theorem lifts_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Lifts φ (Gen.digits H P layer tree leaf M counter) (Gen.digits G P layer tree leaf M counter) :=
  ((h.keccak256 _).map _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    Lifts φ (Gen.wotsPk H P S layer tree leaf) (Gen.wotsPk G P S layer tree leaf) :=
  (lifts_secrets h _ _ _ _).bind fun _ ↦
    (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain h _ _ _ _ _ _ _ _) _).bind fun _ ↦ lifts_th h _ _ _

theorem lifts_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    Lifts φ (Gen.wotsCounter H P layer tree leaf M attempts c)
      (Gen.wotsCounter G P layer tree leaf M attempts c)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, c => by
    rw [Gen.wotsCounter, Gen.wotsCounter]
    exact (lifts_digits h _ _ _ _ _ _).bind fun _ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_wotsCounter P layer tree leaf M attempts (c + 1))

theorem lifts_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    Lifts φ (Gen.wotsSign H P S layer tree leaf M) (Gen.wotsSign G P S layer tree leaf M) := by
  unfold Gen.wotsSign
  exact (lifts_wotsCounter h _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some (_, _) => (lifts_secrets h _ _ _ _).bind fun _ ↦
        (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain h _ _ _ _ _ _ _ _) _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    Lifts φ (Gen.wotsPkFromSig H P layer tree leaf M sig)
      (Gen.wotsPkFromSig G P layer tree leaf M sig) :=
  (lifts_digits h _ _ _ _ _ _).bind fun _ ↦
    Lifts.ite (Lifts.of_pure _)
      ((Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain h _ _ _ _ _ _ _ _) _).bind fun _ ↦
        (lifts_th h _ _ _).map _)

theorem lifts_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    Lifts φ (Gen.treeNode H P layer tree z i x) (Gen.treeNode G P layer tree z i x) :=
  lifts_th h _ _ _

theorem lifts_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    Lifts φ (Gen.forsNode H P tree leaf c z i x) (Gen.forsNode G P tree leaf c z i x) :=
  lifts_th h _ _ _

theorem lifts_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    Lifts φ (Gen.forsSign H P S tree leaf indices) (Gen.forsSign G P S tree leaf indices) :=
  (Lifts.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (lifts_secrets h _ _ _ _).bind fun _ ↦
      (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_forsNode h P tree leaf c _ _ _) _).bind fun _ ↦
        (lifts_merkle (lifts_forsNode h P tree leaf c) _ _).bind fun _ ↦ Lifts.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (lifts_th h _ _ _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    Lifts φ (Gen.forsPkFromSig H P tree leaf indices sig)
      (Gen.forsPkFromSig G P tree leaf indices sig) :=
  (Lifts.mapM (fun ⟨⟨_, _⟩, c⟩ ↦
    (lifts_forsNode h P tree leaf c _ _ _).bind fun _ ↦
      lifts_climb (lifts_forsNode h P tree leaf c) _ _ _) _).bind fun _ ↦ lifts_th h _ _ _

theorem lifts_digest (R P root m : Bytes) :
    Lifts φ (Gen.digest H R P root m) (Gen.digest G R P root m) :=
  (h.keccak256 _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_keygen (S : Bytes) (b : ℕ) :
    Lifts φ (Gen.keygen H S b) (Gen.keygen G S b) := by
  unfold Gen.keygen
  refine (h.shake256 _ _).bind fun _ ↦
    (Lifts.mapM (fun _ ↦ lifts_wotsPk h _ _ _ _ _) _).bind fun _ ↦
      (lifts_merkle (lifts_treeNode h _ _ _) _ _).bind fun _ ↦
        Lifts.ite ((lifts_secrets h _ _ _ _).bind fun _ ↦ ?_) ((Lifts.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (Lifts.foldlM (fun _ ⟨_, _⟩ ↦ lifts_treeNode h _ _ _ _ _ _) _ _).bind fun _ ↦
      Lifts.of_pure _

theorem lifts_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    Lifts φ (Gen.randomizer H sk m attempts R) (Gen.randomizer G sk m attempts R)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, R => by
    rw [Gen.randomizer, Gen.randomizer]
    exact (lifts_digest h _ _ _ _).bind fun ⟨_, _⟩ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_randomizer sk m attempts _)

theorem lifts_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    Lifts φ (Gen.signLayer H sk index layer M) (Gen.signLayer G sk index layer M) := by
  unfold Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsSign h _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => Lifts.ite
        ((Lifts.mapM (fun _ ↦ lifts_wotsPk h _ _ _ _ _) _).bind fun _ ↦
          (lifts_merkle (lifts_treeNode h _ _ _) _ _).bind fun _ ↦ Lifts.of_pure _)
        (Lifts.of_pure _)

theorem lifts_sign (sk : SecretKey) (m : Bytes) :
    Lifts φ (Gen.sign H sk m) (Gen.sign G sk m) := by
  unfold Gen.sign
  refine Lifts.ite (Lifts.of_pure _) ((h.keccak256 _).bind fun _ ↦
    (lifts_randomizer h _ _ _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact Lifts.of_pure _
  · dsimp only
    rcases position index 0 with ⟨tree, leaf⟩
    exact (lifts_forsSign h _ _ _ _ _).bind fun ⟨_, _⟩ ↦
      (lifts_signLayer h _ _ _ _).bind fun r0 ↦
        match r0 with
        | none => Lifts.of_pure _
        | some (_, _) => (lifts_signLayer h _ _ _ _).bind fun r1 ↦
            match r1 with
            | none => Lifts.of_pure _
            | some (_, _) => (lifts_signLayer h _ _ _ _).bind fun r2 ↦
                match r2 with
                | none => Lifts.of_pure _
                | some (_, _) => Lifts.of_pure _

theorem lifts_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    Lifts φ (Gen.verifyLayer H P index layer M sig) (Gen.verifyLayer G P index layer M sig) := by
  unfold Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsPkFromSig h _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => (lifts_climb (lifts_treeNode h _ _ _) _ _ _).map _

theorem lifts_verify (pk m sig : Bytes) :
    Lifts φ (Gen.verify H pk m sig) (Gen.verify G pk m sig) := by
  unfold Gen.verify
  refine Lifts.ite (Lifts.of_pure _) ((lifts_digest h _ _ _ _).bind fun ⟨index, indices⟩ ↦ ?_)
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (lifts_forsPkFromSig h _ _ _ _ _).bind fun _ ↦
    (lifts_verifyLayer h _ _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => Lifts.of_pure _
      | some _ => (lifts_verifyLayer h _ _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => Lifts.of_pure _
          | some _ => (lifts_verifyLayer h _ _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => Lifts.of_pure _
              | some _ => Lifts.of_pure _

end Gen

end leanSphincs.QuantumGame.Qrpm.Core
