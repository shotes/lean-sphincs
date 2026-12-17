module

public import Proof.Spec.Twin

@[expose] public section

/-!
# Randomizer windows

The standard randomizer search reads `H_msg` at consecutive randomizers `R, R + 1, …` modulo
`2^160`. `WindowHit H P root b L` says that for a fixed public pair `P ‖ root`, **every** message and
**every** start `R` reach a landing index (`(position index 2).2 < 2^b`) within `L` consecutive
randomizers. It is a property of the hash functions alone; it does not change the signer.
-/

namespace leanSphincs.Quantum.Windows

open leanSphincs.Spec

/-- The index of the hypertree leaf that a digest `d` selects (as in `Spec.digest`). -/
def digestIndex (d : Bytes) : ℕ :=
  toNat ((d.drop 22).take 4) % 2 ^ 25 * 2 ^ 5 + (d.getD 26 0).toNat % 2 ^ 5

/-- The digest `d` lands in the first `2^b` leaves of the top tree. -/
def Lands (b : ℕ) (d : Bytes) : Prop := (position (digestIndex d) 2).2 < 2 ^ b

instance (b : ℕ) : DecidablePred (Lands b) := fun _ ↦ inferInstanceAs (Decidable (_ < _))

/-- The input of `H_msg` at randomizer `R`. -/
def hmsgInput (R : ℕ) (P root m : Bytes) : Bytes := be N R ++ P ++ root ++ FRAME ++ m

/-- Every message of `MSG_LEN` bytes and every start reach a landing randomizer within `L`
consecutive randomizers (modulo `2^(8 N)`). -/
def WindowHit (H : Hashes Id) (P root : Bytes) (b L : ℕ) : Prop :=
  ∀ m : Bytes, m.length = MSG_LEN → ∀ R < 2 ^ (8 * N), ∃ k < L,
    (position (Id.run (Gen.digest H (be N ((R + k) % 2 ^ (8 * N))) P root m)).1 2).2 < 2 ^ b

/-- `Gen.digest`'s index is `digestIndex` of the `H_msg` output. -/
theorem digest_fst (H : Hashes Id) (R P root m : Bytes) :
    (Id.run (Gen.digest H R P root m)).1 = digestIndex (H.keccak256 (R ++ P ++ root ++ FRAME ++ m)) :=
  rfl

theorem windowHit_iff (H : Hashes Id) (P root : Bytes) (b L : ℕ) :
    WindowHit H P root b L ↔ ∀ m : Bytes, m.length = MSG_LEN → ∀ R < 2 ^ (8 * N), ∃ k < L,
      Lands b (H.keccak256 (hmsgInput ((R + k) % 2 ^ (8 * N)) P root m)) :=
  Iff.rfl

/-- Automated (`b = 20`): every digest lands, so one randomizer always suffices. -/
theorem lands_twenty (d : Bytes) : Lands 20 d := by
  simp only [Lands, position, LAYERS]
  exact Nat.mod_lt _ (by positivity)

theorem windowHit_automated (H : Hashes Id) (P root : Bytes) : WindowHit H P root 20 1 :=
  fun _ _ _ _ ↦ ⟨0, Nat.one_pos, lands_twenty _⟩

end leanSphincs.Quantum.Windows
