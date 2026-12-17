module

public import Proof.Quantum.StaticWave.Pass

@[expose] public section

/-!
# Keyed memos of the private signing words

The private words of all signers form one uniform table `K → Word` over an arbitrary finite key
type. For `n` users the key of a signing request is the pair `(u, m)` (`Key n`). The memo records
the words of the keys already requested. A miss splits the uniform table into the fresh word of
the key and its restriction to the complement (`miss`); every hit reads the recorded word.
-/

namespace leanSphincs.QuantumGame.Multi.Keyed

open Private
open scoped ENNReal

/-- The memo of requested keys. -/
abbrev Memo (K : Type) := K → Option Word

/-- The signing key of a tagged request: the user and the exact message. -/
abbrev Key (n : ℕ) := Fin n × Req

variable {K : Type} [DecidableEq K]

theorem memoFill_hit {t : Memo K} {k : K} {w : Word} (h : t k = some w) (r : K → Word) :
    memoFill t r k = w := by
  simp [memoFill, h]

variable [Fintype K]

/-- **Resample only on a miss.** At a key not yet requested, the uniform completion of the memo
is the fresh word of that key followed by the uniform completion of the updated memo. `f` may
depend on the entire completed table. -/
theorem miss (t : Memo K) (k : K) (hk : t k = none) (f : (K → Word) → ℝ≥0∞) :
    avg (fun r ↦ f (memoFill t r)) =
      avg fun w ↦ avg fun r ↦ f (memoFill (Function.update t k (some w)) r) := by
  rw [avg_memo_update k, avg_comm]
  simp only [memoFill_update t hk]

end leanSphincs.QuantumGame.Multi.Keyed
