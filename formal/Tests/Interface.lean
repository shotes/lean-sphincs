import leanSphincs
/-!
# The interface, instantiated

The main theorems of the transfer (`Proof/Transfer/`) applied with Keccak-256 read as a little-endian
number and SHAKE256 read through any `XofReading`. The examples show the hypotheses a scheme
provides; they prove nothing new.
-/

open OracleComp OracleSpec leanSphincs.Model leanSphincs.Transfer
open scoped ENNReal

namespace Tests

variable {R₂ K Seed PK SK Req Resp F : Type} [SampleableType R₂] {nb n₂ : ℕ}
  (R : XofReading R₂ K 136 nb n₂)
  (S : SchemeWithTwoHashes (BitVec 256) R₂ K Seed PK SK Req Resp F)

/-- A random-oracle bound in the total number of hash calls, in the statement's model. -/
example (ε : ℕ → ℝ≥0∞)
    (hrom : ∀ (q : ℕ) (main : PK → OracleComp (World (BitVec 256) R₂ + (Req →ₒ Resp)) F),
      (∀ r ∈ support (romExperiment R.cut S main), r.2 ≤ q) →
        Pr{let r ← romExperiment R.cut S main}[r.1 = true] ≤ ε q)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) (Q : ℕ)
    (hQ : QueryCostAtMost
      (forgeryGameWithWin (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)
      permutationCallCost Q) :
    Pr{let b ← runWithRandomPermutation (forgeryGameWithWin
        (S.overPermutation digestBytesEquivBitVec R.len R.rd) main)}[b = true] ≤
      ε Q + (Q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  rpm_bound digestBytesEquivBitVec R S ε hrom main Q hQ

/-- A random-oracle bound at the adversary's own count, at 159 bits (an instance of the general
theorem), with the cap `k = 159` (`2 · 159 + 2 + 159 ≤ 509`). -/
example {slack maxRequests Kg s V : ℕ} (hrom : RomBoundAdv R.cut S 159 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).generateKeys seed)
      permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).verify pk f)
      permutationCallCost V)
    (hsmall : Kg + maxRequests * s + V ≤ 2 ^ 159) :
    StronglyUnforgeableWithWin (S.overPermutation digestBytesEquivBitVec R.len R.rd)
      maxRequests (slack + 1) 159 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec R S (k := 159)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- The same instance at 128 bits with the cap `k = 128`. -/
example {slack maxRequests Kg s V : ℕ} (hrom : RomBoundAdv R.cut S 128 slack maxRequests)
    (hK : ∀ seed, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).generateKeys seed)
      permutationCallCost Kg)
    (hs : ∀ sk r, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).sign sk r)
      permutationCallCost s)
    (hV : ∀ pk f, QueryCostAtMost
      ((S.overPermutation digestBytesEquivBitVec R.len R.rd).verify pk f)
      permutationCallCost V)
    (hsmall : Kg + maxRequests * s + V ≤ 2 ^ 128) :
    StronglyUnforgeableWithWin (S.overPermutation digestBytesEquivBitVec R.len R.rd)
      maxRequests (slack + 1) 128 :=
  stronglyUnforgeable_of_romBoundAdv digestBytesEquivBitVec R S (k := 128)
    (by norm_num) (by norm_num) hrom hK hs hV hsmall

/-- One Keccak-256 call on 52 bytes and one SHAKE256 call on 84 bytes read to 300 bytes (three
blocks) make four permutation calls. -/
example (a b : List UInt8) (ha : a.length = 52) (hb : b.length = 84) (k : K)
    (hk : R.len k = 300) :
    QueryCostAtMost (simulateQ (twoHashOverPermutation digestBytesEquivBitVec R.len R.rd)
      (do
        let x ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inl a)) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) (BitVec 256))
        let y ← (liftM ((TwoHashSpec (BitVec 256) R₂ K).query (.inr (b, k))) :
          OracleComp (TwoHashSpec (BitVec 256) R₂ K) R₂)
        pure (x, y))) permutationCallCost 4 := by
  refine simulateQ_twoHashOverPermutation_cost _ _ _ ?_
  refine ((isWeightBound_query (hashPermutationCost R.len) (.inl a)).bind fun _ ↦
    (isWeightBound_query (hashPermutationCost R.len) (.inr (b, k))).bind fun _ ↦
      isWeightBound_pure _ _ 0).mono ?_
  simp [hashPermutationCost, ha, hb, hk]

end Tests
