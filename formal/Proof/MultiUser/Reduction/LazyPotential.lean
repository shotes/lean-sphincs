module

public import Proof.MultiUser.Reduction.LazySign

@[expose] public section

/-!
# Potentials of the game with the lazy table

A potential of the game is a function of its state whose expectation no query of the adversary
raises, as long as the invariant `LInv` holds (`Reduction/LazyInvariant.lean`). The queries are a
sample, a hash call within the budget, a hash call beyond the budget, and a signing request
(`expectedValue_lazyStack_le`). With `expectedValue_play_le` (`Reduction/SignFrame.lean`) the value of
a potential at the start bounds the expectation of whatever it bounds at the end.

Two potentials:

* the cost of the guesses, plus `2N / 2^256 + 2 · sharing pk / 2^160` per hash call that the
  adversary and the verification still have (`costPot`);
* the flag, plus `sharing pk / 2^160` per hash call that they still have (`flagPot`).

Here `sharing pk` bounds the number of users with one parameter (`Reduction/LazyHash.lean`). A
signature changes neither the cost nor the flag (`cost_flag_of_mem_signVia`).
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete leanSphincs.MultiUser.Sim leanSphincs.MultiUser.Hidden RandomOracleModel

variable [Params] {N : ℕ} {pk : Fin N → PublicKey}

/-! ## The steps of a potential -/

/-- **The steps of a potential.** A function of the state that a hash call within the budget, a
hash call beyond the budget and a signature for a request not answered before do not raise in
expectation, from a state with `LInv pk`, is not raised by any query of the adversary from such a
state. A sample changes the state of neither the game nor the simulator. -/
theorem expectedValue_lazyStack_le (qH : ℕ) (Φ : GameState N × SimState N → ℝ≥0∞)
    (hhash : ∀ (x : D) (g : GameState N) (z : SimState N), LInv pk (g, z) → g.hashes < qH →
      expectedValue ((lazyHash (builder N).graph x).run z)
        (fun w => Φ (({ g with hashes := g.hashes + 1 } : GameState N), w.2)) ≤ Φ (g, z))
    (hover : ∀ (g : GameState N) (z : SimState N), LInv pk (g, z) →
      Φ (({ g with over := true } : GameState N), z) ≤ Φ (g, z))
    (hsign : ∀ (request : Fin N × Message) (g : GameState N) (z : SimState N), LInv pk (g, z) →
      g.answer request = none →
      expectedValue ((simulateQ lazyGame (signVia (pk request.1) request.1 request.2)).run z)
        (fun w => Φ (g.after request w.1, w.2)) ≤ Φ (g, z)) :
    ∀ t s, LInv pk s → expectedValue ((lazyStack qH pk t).run s) (fun w => Φ w.2) ≤ Φ s := by
  rintro ((n | x) | request) ⟨g, z⟩ h
  · change expectedValue ((lazyWorld qH (.inl n)).run (g, z)) _ ≤ _
    rw [lazyWorld_sample_run, expectedValue_map, lazySample_run, Eager.sampleStep_run,
      Functor.map_map, expectedValue_map]
    exact expectedValue_le_of_le _ fun _ => le_rfl
  · change expectedValue ((lazyWorld qH (.inr x)).run (g, z)) _ ≤ _
    rw [lazyWorld_hash_run]
    by_cases hlt : g.hashes < qH
    · rw [ite_eq_left hlt, expectedValue_map]
      exact hhash x g z h hlt
    · rw [ite_eq_right hlt, expectedValue_pure]
      exact hover g z h
  · rw [lazyStack_sign_run]
    cases hans : g.answer request with
    | some answer =>
      dsimp only
      rw [expectedValue_pure]
    | none =>
      dsimp only
      rw [expectedValue_map]
      exact hsign request g z h hans

/-- **A potential bounds the game.** A function of the state that no query of the adversary raises
in expectation from a state with `LInv pk` bounds, at the start, the expectation of every function
of the outcome that it bounds at the end. -/
theorem expectedValue_lazy_play_le (qH : ℕ) (A : Main N) (Φ : GameState N × SimState N → ℝ≥0∞)
    (hstep : ∀ t s, LInv pk s → expectedValue ((lazyStack qH pk t).run s) (fun w => Φ w.2) ≤ Φ s)
    {z : SimState N} (hz : LInv pk ({}, z)) (f : Outcome N × SimState N → ℝ≥0∞)
    (hf : ∀ (forgery : (Fin N × SignedMessage) × Bool) (s : GameState N × SimState N), LInv pk s →
      f ((forgery, s.1), s.2) ≤ Φ s) :
    expectedValue ((simulateQ lazyGame (play qH A pk)).run z) f ≤ Φ ({}, z) :=
  expectedValue_play_le lazyGame qH A pk (LInv pk) (preservesInv_lazyStack qH)
    (preservesInv_lazyWorld qH) Φ hstep hz f hf

/-- The budget that is left, one hash call later. -/
theorem budget_succ {qH n : ℕ} (h : n < qH) (c : ℝ≥0∞) :
    ((qH - n : ℕ) : ℝ≥0∞) * c = ((qH - (n + 1) : ℕ) : ℝ≥0∞) * c + c := by
  obtain ⟨k, hk⟩ : ∃ k, qH - n = k + 1 := ⟨qH - n - 1, by omega⟩
  have hk' : qH - (n + 1) = k := by omega
  rw [hk, hk', Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-! ## The cost of the guesses -/

/-- The potential of the cost of the guesses: the cost so far, and `2N / 2^256 + 2 · sharing pk /
2^160` for every hash call left in the budget. -/
noncomputable def costPot (pk : Fin N → PublicKey) (qH : ℕ) (s : GameState N × SimState N) :
    ℝ≥0∞ :=
  s.2.2.cost + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 160)

/-- No query of the adversary raises the potential of the cost in expectation. -/
theorem costPot_step (qH : ℕ) :
    ∀ t (s : GameState N × SimState N), LInv pk s →
      expectedValue ((lazyStack qH pk t).run s) (fun w => costPot pk qH w.2) ≤ costPot pk qH s := by
  refine expectedValue_lazyStack_le qH (costPot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => ?_) (fun request g z h _ => ?_)
  · refine expectedValue_le_of_mem_support fun w hw => ?_
    have hcost := cost_le_of_mem_lazyHash h.1.params hw
    change w.2.2.cost + ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * _ ≤
      z.2.cost + ((qH - g.hashes : ℕ) : ℝ≥0∞) * _
    rw [budget_succ hlt, ← add_assoc, add_right_comm]
    exact add_le_add_left hcost _
  · exact le_rfl
  · refine expectedValue_le_of_mem_support fun w hw => ?_
    change w.2.2.cost + _ ≤ z.2.cost + _
    rw [(cost_flag_of_mem_signVia hw).1]
    rfl

/-- **The cost of the guesses in the game**: at most `2N / 2^256 + 2 · sharing pk / 2^160` per
hash call of the adversary and of the verification, above the cost at the start. -/
theorem expectedValue_cost_le (qH : ℕ) (A : Main N) {z : SimState N} (hz : LInv pk ({}, z)) :
    expectedValue ((simulateQ lazyGame (play qH A pk)).run z) (fun b => b.2.2.cost) ≤
      z.2.cost + (qH : ℝ≥0∞) * (2 * N / 2 ^ 256 + 2 * sharing pk / 2 ^ 160) :=
  expectedValue_lazy_play_le qH A (costPot pk qH) (costPot_step qH) hz _
    fun _ _ _ => le_self_add

/-! ## The flag -/

/-- The potential of the flag: the flag, and `sharing pk / 2^160` for every hash call left in the
budget. -/
noncomputable def flagPot (pk : Fin N → PublicKey) (qH : ℕ) (s : GameState N × SimState N) :
    ℝ≥0∞ :=
  (if s.2.1.flag = true then 1 else 0) + ((qH - s.1.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)

/-- No query of the adversary raises the potential of the flag in expectation. -/
theorem flagPot_step (qH : ℕ) :
    ∀ t (s : GameState N × SimState N), LInv pk s →
      expectedValue ((lazyStack qH pk t).run s) (fun w => flagPot pk qH w.2) ≤ flagPot pk qH s := by
  refine expectedValue_lazyStack_le qH (flagPot pk qH) (fun x g z h hlt => ?_)
    (fun g z _ => ?_) (fun request g z h _ => ?_)
  · change expectedValue _ (fun w : Rng × SimState N =>
        (if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) +
        ((qH - (g.hashes + 1) : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)) ≤
      (if z.1.flag = true then 1 else 0) + ((qH - g.hashes : ℕ) : ℝ≥0∞) * (sharing pk / 2 ^ 160)
    rw [expectedValue_add, budget_succ hlt, ← add_assoc, add_right_comm, expectedValue_const]
    exact add_le_add_left (expectedValue_flag_lazyHash_le h.1.params h.1.fresh x) _
  · exact le_rfl
  · refine expectedValue_le_of_mem_support fun w hw => ?_
    change (if w.2.1.flag = true then (1 : ℝ≥0∞) else 0) + _ ≤
      (if z.1.flag = true then 1 else 0) + _
    rw [(cost_flag_of_mem_signVia hw).2]
    rfl

/-- **The flag in the game**: set with probability at most `sharing pk / 2^160` per hash call of
the adversary and of the verification, if not set at the start. -/
theorem expectedValue_flag_le (qH : ℕ) (A : Main N) {z : SimState N} (hz : LInv pk ({}, z)) :
    expectedValue ((simulateQ lazyGame (play qH A pk)).run z)
        (fun b => if b.2.1.flag = true then 1 else 0) ≤
      (if z.1.flag = true then 1 else 0) + (qH : ℝ≥0∞) * (sharing pk / 2 ^ 160) :=
  expectedValue_lazy_play_le qH A (flagPot pk qH) (flagPot_step qH) hz _
    fun _ _ _ => le_self_add

end leanSphincs.MultiUser.Core

end
