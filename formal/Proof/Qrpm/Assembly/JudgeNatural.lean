module

public import Proof.Spec.Twin

@[expose] public section

/-!
# The byte verifier is natural in its monad

`Spec.Gen.verify` is written in any monad. A map `φ` of monads preserving `pure` and `>>=`
(`Natural φ`) carries the verifier over hashes `H` to the verifier over the hashes `H.map φ`
(`natural_verify`). This lets the verifier's Keccak-256 calls be read in one monad (e.g. as single
byte calls) and run in another (e.g. as permutation calls or as reads of a digest oracle).
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open Spec

variable {F G : Type → Type} [Monad F] [LawfulMonad F] [Monad G] [LawfulMonad G]

/-- A map of monads: `pure` and `>>=` are preserved. -/
structure Natural (φ : ∀ α : Type, F α → G α) : Prop where
  pure : ∀ {α : Type} (a : α), φ _ (Pure.pure a) = Pure.pure a
  bind : ∀ {α β : Type} (x : F α) (f : α → F β), φ _ (x >>= f) = φ _ x >>= fun a ↦ φ _ (f a)

/-- The hashes `H` mapped along `φ`. -/
def mapN (φ : ∀ α : Type, F α → G α) (H : Hashes F) : Hashes G where
  keccak256 x := φ _ (H.keccak256 x)
  shake256 x n := φ _ (H.shake256 x n)

variable {φ : ∀ α : Type, F α → G α} (hφ : Natural φ) (H : Hashes F)
include hφ

theorem Natural.map {α β : Type} (f : α → β) (x : F α) : φ _ (f <$> x) = f <$> φ _ x := by
  rw [map_eq_bind_pure_comp, hφ.bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ hφ.pure _)

theorem Natural.ite {α : Type} (c : Prop) [Decidable c] (x y : F α) :
    φ _ (if c then x else y) = if c then φ _ x else φ _ y := by
  split <;> rfl

theorem Natural.mapM {α β : Type} (f : α → F β) :
    ∀ l : List α, φ _ (l.mapM f) = l.mapM fun a ↦ φ _ (f a)
  | [] => by rw [List.mapM_nil, List.mapM_nil, hφ.pure]
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, hφ.bind]
    refine congrArg _ (funext fun b ↦ ?_)
    rw [hφ.bind, Natural.mapM f l]
    exact congrArg _ (funext fun bs ↦ hφ.pure _)

theorem Natural.foldlM {α β : Type} (f : β → α → F β) :
    ∀ (l : List α) (s : β), φ _ (l.foldlM f s) = l.foldlM (fun s a ↦ φ _ (f s a)) s
  | [], s => by rw [List.foldlM_nil, List.foldlM_nil, hφ.pure]
  | a :: l, s => by
    rw [List.foldlM_cons, List.foldlM_cons, hφ.bind]
    exact congrArg _ (funext fun b ↦ Natural.foldlM f l b)

theorem natural_th (P a x : Bytes) : φ _ (Gen.th H P a x) = Gen.th (mapN φ H) P a x :=
  hφ.map _ _

theorem natural_climb (node : ℕ → ℕ → Bytes → F Bytes) (value : Bytes) (index : ℕ)
    (path : List Bytes) :
    φ _ (Gen.climb node value index path) =
      Gen.climb (fun z i x ↦ φ _ (node z i x)) value index path :=
  hφ.foldlM _ _ _

theorem natural_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    φ _ (Gen.chain H P layer tree leaf i value start stop) =
      Gen.chain (mapN φ H) P layer tree leaf i value start stop := by
  unfold Gen.chain
  rw [hφ.foldlM]
  simp only [natural_th hφ H]

theorem natural_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    φ _ (Gen.digits H P layer tree leaf M counter) =
      Gen.digits (mapN φ H) P layer tree leaf M counter := by
  unfold Gen.digits
  rw [hφ.bind, hφ.map]
  exact congrArg _ (funext fun _ ↦ hφ.pure _)

theorem natural_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    φ _ (Gen.wotsPkFromSig H P layer tree leaf M sig) =
      Gen.wotsPkFromSig (mapN φ H) P layer tree leaf M sig := by
  unfold Gen.wotsPkFromSig
  rw [hφ.bind, natural_digits hφ H]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [hφ.ite, hφ.pure, hφ.bind, hφ.mapM]
  simp only [natural_chain hφ H]
  congr 2
  funext ends
  rw [hφ.map, natural_th hφ H]

theorem natural_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    φ _ (Gen.forsPkFromSig H P tree leaf indices sig) =
      Gen.forsPkFromSig (mapN φ H) P tree leaf indices sig := by
  unfold Gen.forsPkFromSig
  rw [hφ.bind, hφ.mapM]
  congr 1
  · congr 1
    funext c
    rw [hφ.bind]
    unfold Gen.forsNode
    rw [natural_th hφ H]
    congr 1
    funext v
    rw [natural_climb hφ]
    simp only [natural_th hφ H]
  · funext roots
    exact natural_th hφ H _ _ _

theorem natural_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    φ _ (Gen.verifyLayer H P index layer M sig) =
      Gen.verifyLayer (mapN φ H) P index layer M sig := by
  unfold Gen.verifyLayer
  rw [hφ.bind, natural_wotsPkFromSig hφ H]
  congr 1
  funext r
  rcases r with _ | pk
  · exact hφ.pure _
  · rw [hφ.map, natural_climb hφ]
    unfold Gen.treeNode
    simp only [natural_th hφ H]
    rfl

theorem natural_digest (R P root m : Bytes) :
    φ _ (Gen.digest H R P root m) = Gen.digest (mapN φ H) R P root m := by
  unfold Gen.digest
  rw [hφ.bind]
  exact congrArg _ (funext fun _ ↦ hφ.pure _)

/-- **The byte verifier is natural in its monad.** -/
theorem natural_verify (pk m sig : Bytes) :
    φ _ (Gen.verify H pk m sig) = Gen.verify (mapN φ H) pk m sig := by
  unfold Gen.verify
  rw [hφ.ite, hφ.pure]
  congr 1
  rw [hφ.bind, natural_digest hφ H]
  congr 1
  funext r
  rw [hφ.bind, natural_forsPkFromSig hφ H]
  congr 1
  funext M0
  rw [hφ.bind, natural_verifyLayer hφ H]
  congr 1
  funext r0
  rcases r0 with _ | M1
  · exact hφ.pure _
  rw [hφ.bind, natural_verifyLayer hφ H]
  congr 1
  funext r1
  rcases r1 with _ | M2
  · exact hφ.pure _
  rw [hφ.bind, natural_verifyLayer hφ H]
  congr 1
  funext r2
  rcases r2 with _ | M3
  · exact hφ.pure _
  · exact hφ.pure _

end leanSphincs.QuantumGame.Qrpm.Judge

end
