module

public import Proof.MultiUser.Cover.ForsMoments
public meta import Proof.MultiUser.Cover.ForsMoments
public import Mathlib.Tactic.Eval

@[expose] public section

/-!
# FORS with 17 trees of height 10: the table of moments

`table_17_10` holds the moments 1 to 8 of the fraction of the selections that `ℓ ≤ 40`
signatures cover at one instance, rounded up to 49 bits. The compiler evaluates it; the kernel
checks that it lies above the moments (`table_17_10_above`).

A certificate with the last level `L` reads the rows up to `L` and counts an instance with more
signatures as covered entirely. Both profiles sign less than once per kept instance on average
(`130687 / 2^20` and `33981680 / 2^30`), so 40 rows reach far enough.
-/

namespace leanSphincs.MultiUser.Cover.Fors

set_option maxRecDepth 100000 in
/-- Row `ℓ` holds the moments `1, …, 8` at `ℓ` signatures, as pairs `(m, e)` for `m / 2^e`. -/
def table_17_10 : List (List (ℕ × ℕ)) := eval% roundedTable (momentTable 17 10) 40 8

set_option maxRecDepth 100000 in
theorem table_17_10_above : TableAbove (momentTable 17 10) table_17_10 := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
