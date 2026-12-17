module

public import Proof.Qrpm.Foot
public import Proof.Quantum.Games.Private
public import Proof.Spec.CountKeygen
public import Proof.Spec.CountSign

@[expose] public section

/-! Footprints of honest key generation and signing in the middle (`r = none`) and detached
(`r = some R`) hash functions: the keccak calls go to the permutation, except the masked 112-byte
calls of the detached game; SHAKE is the private expansion. Key generation reads the permutation
on at most `2^30` basis queries and a signature on at most `2^35`. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private OracleComp OracleSpec

/-- The middle (`none`) and detached (`some R`) hash functions at a permutation. -/
def HH (π : Equiv.Perm KeccakState) (P : Word) (k : Seed) (T : Table) (r : Option Bases) :
    Hashes Id :=
  hashes (match r with
    | none => (Spec.hashesOf π).keccak256
    | some R => withBases (Spec.hashesOf π).keccak256 R) P k T

theorem sized_HH (π : Equiv.Perm KeccakState) (P : Word) (k : Seed) (T : Table)
    (r : Option Bases) : (HH π P k T r).Sized := by
  cases r with
  | none => exact Private.sized _ (hashesOf_sized π).keccak256 P k T
  | some R => exact Private.sized _ (length_withBases (hashesOf_sized π).keccak256 R) P k T

/-- Keccak-256 at `π` reads `π` on its counted blocks. -/
theorem foot_keccak (π : Equiv.Perm KeccakState) (x : Bytes) :
    Foot π ((Spec.counted (hashesOf π)).keccak256 x) fun τ ↦ (hashesOf τ).keccak256 x := by
  obtain ⟨L, hL, h⟩ := basis_footprint π (Spec.keccak256 x)
  have hd : ∀ σ, deterministic σ (Spec.keccak256 x) = (hashesOf σ).keccak256 x := fun σ ↦ by
    have e : simulateQ (permutationImpl σ) (Spec.keccak256 x) =
        pure (Id.run ((hashesOf σ).keccak256 x)) := lifts_keccak256 σ x
    rw [deterministic, e, evalWithAnswerFn_pure]
    rfl
  have ec : simulateQ (permutationImpl π) (withQueryCost permutationCallCost (Spec.keccak256 x)) =
      pure ((Spec.counted (hashesOf π)).keccak256 x).run := liftsC_keccak256 π x
  refine ⟨rfl, L, ?_, fun τ hτ ↦ (hd τ).symm.trans ((h τ hτ).symm.trans (hd π))⟩
  rw [hL, deterministic, ec, evalWithAnswerFn_pure]
  exact Nat.le_refl _

theorem withBases_long {G G' : Hash} (R : Bases) {x : Bytes} (hx : x.length = 112) :
    withBases G R x = withBases G' R x := by
  unfold withBases
  rw [dite_eq_left hx, dite_eq_left hx]

theorem withBases_short {G : Hash} (R : Bases) {x : Bytes} (hx : x.length ≠ 112) :
    withBases G R x = G x := by
  unfold withBases
  rw [dite_eq_right hx]

theorem leaves_HH (π : Equiv.Perm KeccakState) (P : Word) (k : Seed) (T : Table)
    (r : Option Bases) : Leaves π fun τ ↦ HH τ P k T r where
  keccak256 x := by
    cases r with
    | none => exact foot_keccak π x
    | some R =>
      by_cases hx : x.length = 112
      · exact Foot.const (fun τ ↦ withBases_long R hx) rfl
      · exact (foot_keccak π x).weaken (withBases_short R hx) (Nat.le_refl _)
          fun τ ↦ withBases_short R hx
  shake256 _ _ := Foot.const (fun _ ↦ rfl) rfl

theorem randomizerTries_le_attempts (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    ∀ attempts R, randomizerTries H sk m attempts R ≤ attempts
  | 0, _ => Nat.le_refl 0
  | attempts + 1, R => by
    rw [randomizerTries]
    split
    · exact Nat.le_add_left 1 attempts
    · rw [Nat.add_comm 1]
      exact Nat.succ_le_succ (randomizerTries_le_attempts H sk m attempts _)

theorem counterTries_le_attempts (H : Hashes Id) (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    ∀ attempts c, counterTries H P layer tree leaf M attempts c ≤ attempts
  | 0, _ => Nat.le_refl 0
  | attempts + 1, c => by
    rw [counterTries]
    split
    · exact Nat.le_add_left 1 attempts
    · rw [Nat.add_comm 1]
      exact Nat.succ_le_succ (counterTries_le_attempts H P layer tree leaf M attempts _)

/-- The shape of `signTries` over opaque parts: at most four bounded searches. -/
theorem signTries_shape (rt : ℕ → ℕ) (lt : ℕ → ℕ → Bytes → ℕ)
    (rd : ℕ → Id (Option (Bytes × ℕ × List ℕ))) (fs : ℕ → ℕ → List ℕ → Id (Bytes × Bytes))
    (sl : ℕ → ℕ → Bytes → Id (Option (Bytes × Bytes))) (o : Id Bytes) {A : ℕ}
    (hr : ∀ R, rt R ≤ A) (hl : ∀ index layer M, lt index layer M ≤ A) :
    (Id.run do
      let o ← o
      let tries := rt (toNat (o.take N))
      let some (_, index, indices) ← rd (toNat (o.take N)) | pure tries
      let (M, _) ← fs (position index 0).1 (position index 0).2 indices
      let tries := tries + lt index 0 M
      let some (_, M) ← sl index 0 M | pure tries
      let tries := tries + lt index 1 M
      let some (_, M) ← sl index 1 M | pure tries
      pure (tries + lt index 2 M)) ≤ 4 * A := by
  repeat' (first | simp only [Id.run_bind, Id.run_pure] | split)
  all_goals first
    | exact Nat.le_trans (hr _) (by omega)
    | exact Nat.le_trans (Nat.add_le_add (hr _) (hl _ _ _)) (by omega)
    | exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (hr _) (hl _ _ _)) (hl _ _ _)) (by omega)
    | exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hr _) (hl _ _ _))
        (hl _ _ _)) (hl _ _ _)) (by omega)

/-- At most four searches of `ATTEMPTS` attempts. The parts are generalized first: the kernel
must not unfold the searches of `2^32` attempts. -/
theorem signTries_le_attempts (H : Hashes Id) (sk : SecretKey) (m : Bytes) :
    signTries H sk m ≤ 4 * ATTEMPTS := by
  have hr := randomizerTries_le_attempts H sk m ATTEMPTS
  have hl : ∀ index layer M, layerTries H sk index layer M ≤ ATTEMPTS :=
    fun _ _ _ ↦ counterTries_le_attempts ..
  unfold signTries
  generalize randomizerTries H sk m ATTEMPTS = rt at hr ⊢
  generalize layerTries H sk = lt at hl ⊢
  generalize Gen.randomizer H sk m ATTEMPTS = rd
  generalize Gen.forsSign H sk.P sk.S = fs
  generalize Gen.signLayer H sk = sl
  generalize H.keccak256 (sk.prf ++ sk.P ++ FRAME ++ m) = o
  generalize ATTEMPTS = A at hr hl ⊢
  exact signTries_shape rt lt rd fs sl o hr hl

theorem keygenCalls_le (p : Profile) : keygenCalls p.b ≤ 2 ^ 30 := by
  cases p <;> decide

theorem profile_b_le (p : Profile) : p.b ≤ 20 := by
  cases p <;> decide

/-- Key generation at the fixed zero seed reads `π` on at most `2^30` basis queries. -/
theorem key_footprint (π : Equiv.Perm KeccakState) (P : Word) (k : Seed) (T : Table)
    (r : Option Bases) (p : Profile) :
    ∃ L : List BasisQuery, L.length ≤ 2 ^ 30 ∧ ∀ τ : Equiv.Perm KeccakState,
      (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) →
        (Gen.keygen (HH π P k T r) zeros.toList p.b).run =
          (Gen.keygen (HH τ P k T r) zeros.toList p.b).run := by
  obtain ⟨-, L, hL, h⟩ := foot_keygen (leaves_HH π P k T r) zeros.toList p.b
  refine ⟨L, Nat.le_trans hL (Nat.le_trans (Nat.le_of_eq ?_) (keygenCalls_le p)),
    fun τ hτ ↦ (h τ hτ).symm⟩
  exact keygen_calls _ (sized_HH π P k T r) _ Vector.length_toList _ (profile_b_le p)

/-- A signature under a well-formed key reads `π` on at most `2^35` basis queries. -/
theorem sign_footprint (π : Equiv.Perm KeccakState) (P : Word) (k : Seed) (T : Table)
    (r : Option Bases) (sk : SecretKey) (hsk : sk.WellFormed) (m : Req) :
    ∃ L : List BasisQuery, L.length ≤ 2 ^ 35 ∧ ∀ τ : Equiv.Perm KeccakState,
      (∀ t ∈ L, basisAnswer π t = basisAnswer τ t) →
        (Gen.sign (HH π P k T r) sk m.toList).run = (Gen.sign (HH τ P k T r) sk m.toList).run := by
  obtain ⟨-, L, hL, h⟩ := foot_sign (leaves_HH π P k T r) sk m.toList
  refine ⟨L, ?_, fun τ hτ ↦ (h τ hτ).symm⟩
  have hc : (Gen.sign (Spec.counted (HH π P k T r)) sk m.toList).2 ≤
      signFixed + signTries (HH π P k T r) sk m.toList :=
    sign_calls_le _ (sized_HH π P k T r) sk hsk m.toList Vector.length_toList
  have ht := signTries_le_attempts (HH π P k T r) sk m.toList
  have hf := sign_signFixed
  have hA : 77807 + 4 * ATTEMPTS ≤ 2 ^ 35 := by decide
  omega

end leanSphincs.QuantumGame.Qrpm
