module

public import Proof.Qrpm.Parallel.ShortLocal

@[expose] public section

/-!
# The `k`, `k'` ports and a single-row witness

The nonlocal `k`, `k'` groups of the mixed transition (§5.1) are charged through a positive
witness of the event: a bad output basis state fixes at most 28 `k` (resp. `k'`) keys such that a
change of any other single row keeps the state bad (`KWit`, `K'Wit`). A scalar call of the
hardwired `k` port changes only the queried row of the live `k` database and keeps the other two
databases, the actual hardwired cells and the memory (`eraseCell_of_spongeHardwired_U_ne_zero`).

**Theorem** (`portWitness_live_k`, `portWitness_live_k'`). For an event read on `union F D`, a
nonzero entry of the hardwired `k` port from `s` into a bad `s'` either queries a witness key of
`s'` or starts from a bad `s`:

`portOp C kRead (q', s') (q, s) ≠ 0 → bad s' → q.1 ∈ wit s' ∨ bad s`.

This is the scalar statement from which the representatives' count of the collapsed layer
follows: representatives have distinct addresses, so at most 28 of them address a witness key.
A frozen row masks the live row in the union, so a live change below it does not change the event
at all; the actual hardwired cells only switch the port between the database operation and the
response translation, and both change at most the queried live row.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Parallel

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z]

/-- **The `k` port against a single-row witness.** -/
theorem portWitness_live_k {S7 : Set (Dbs X Z)} {wk : Dbs X Z → Finset X} (hw : KWit S7 wk)
    (F : Hw X Z) (q q' : X × Z) (s s' : HwReg X Z M)
    (h : portOp (compressReg X Z M) (fun (s : HwReg X Z M) x ↦ (s.2.1.2.1 x).getD
      (s.1.2.1.lookup x)) (q', s') (q, s) ≠ 0)
    (hs' : liveEv F S7 s') : q.1 ∈ wk (union F s'.1) ∨ liveEv F S7 s := by
  by_cases hx : q.1 ∈ wk (union F s'.1)
  · exact .inl hx
  refine .inr ?_
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero s.2.1 s.2.2 .k q q' s s' h
  simp only [eraseCell, Prod.mk.injEq] at hD
  obtain ⟨hh, hk, hk'⟩ := hD
  have he : union F s.1 = ({ union F s'.1 with
      k := Function.update (union F s'.1).k q.1 ((union F s.1).k q.1) } : Dbs X Z) := by
    refine eq_update_k ?_ ?_ fun x hxq ↦ ?_
    · rw [union_h, union_h, hh]
    · rw [union_k', union_k', hk']
    · have h1 := congrFun hk x
      simp only [Function.update_of_ne hxq] at h1
      show (F.2.1 x).or (s.1.2.1 x) = (F.2.1 x).or (s'.1.2.1 x)
      rw [h1]
  unfold liveEv
  rw [he]
  exact hw.upd _ hs' _ hx _

/-- **The `k'` port against a single-row witness.** -/
theorem portWitness_live_k' {S7 : Set (Dbs X Z)} {wk : Dbs X Z → Finset X} (hw : K'Wit S7 wk)
    (F : Hw X Z) (q q' : X × Z) (s s' : HwReg X Z M)
    (h : portOp (compressReg X Z M) (fun (s : HwReg X Z M) x ↦ (s.2.1.2.2 x).getD
      (s.1.2.2.lookup x)) (q', s') (q, s) ≠ 0)
    (hs' : liveEv F S7 s') : q.1 ∈ wk (union F s'.1) ∨ liveEv F S7 s := by
  by_cases hx : q.1 ∈ wk (union F s'.1)
  · exact .inl hx
  refine .inr ?_
  obtain ⟨-, -, hD⟩ := eraseCell_of_spongeHardwired_U_ne_zero s.2.1 s.2.2 .k' q q' s s' h
  simp only [eraseCell, Prod.mk.injEq] at hD
  obtain ⟨hh, hk, hk'⟩ := hD
  have he : union F s.1 = ({ union F s'.1 with
      k' := Function.update (union F s'.1).k' q.1 ((union F s.1).k' q.1) } : Dbs X Z) := by
    refine eq_update_k' ?_ ?_ fun x hxq ↦ ?_
    · rw [union_h, union_h, hh]
    · rw [union_k, union_k, hk]
    · have h1 := congrFun hk' x
      simp only [Function.update_of_ne hxq] at h1
      show (F.2.2 x).or (s.1.2.2 x) = (F.2.2 x).or (s'.1.2.2 x)
      rw [h1]
  unfold liveEv
  rw [he]
  exact hw.upd _ hs' _ hx _

end leanSphincs.QuantumGame.Parallel.Qrpm

end
