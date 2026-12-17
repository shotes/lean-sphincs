module

public import Proof.Qrpm.Multi.ShortEvent

@[expose] public section

/-!
# The `h` read of a stopped digest call never enters the joint short event

A scanned digest call of user `i` at the pair `(m, R)` reads the `h` row at the capacity of its
explicit one-block tail `[x₀]`, `[x₀] = blocks (H_msg input of i at (m, R))`. In a short good
union the only short tail of that capacity is `[x₀]` (`Good7`), and `[x₀]` hits nothing:

* no structural target of any user (`strAt_hmsg`: a digest input is no owned graph or encoding
  input);
* no coverage tail of another user (its parameter bytes are `A i`, `covAt_hmsg_of_signed`);
* no coverage tail of `i` itself once the pair is visited (`signed i m R`).

So the read keeps every state outside the event off it, at every value (`η_H = 0`): the newly
visited pair has been removed from the child event, which is why the whole stopped trajectory is
saved.

* `not_mem_hitBad7_updateH_of_tail7`: generic, one hit-free short tail at a free cell;
* `not_keyBad7ₙ_updateH_of_tail7`: on the union with a frozen register, any free live `h` update;
* `tail7_singleton`: the explicit singleton tail of a one-block call held by the union;
* `hitFree_hmsg`, `not_mem_bad7ₙ_readH`: the digest call of user `i`, under the signed vector of
  the pushed journals.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
open _root_.Quantum.Qrom (Bits)

/-! ## One hit-free short tail -/

section Generic

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {hit : List X → X → Prop}

/-- **One hit-free short tail at `c` suffices**: in a short good database the only short tail of
`c` is `t0`, so a new `h` row at the free cell `c` yields no new hit. -/
theorem not_mem_hitBad7_updateH_of_tail7 {U : Dbs X Z} (hU : U ∉ HitBad7 π hit) {c : Z}
    (hc : U.h c = none) {t0 : List X} (ht0 : Tail7 π U t0 c) (hs : ∀ x, ¬hit t0 x) (v : X) :
    ({ U with h := Function.update U.h c (some v) } : Dbs X Z) ∉ HitBad7 π hit := by
  obtain ⟨hG, hT⟩ := not_mem_hitBad7_iff.1 hU
  refine not_mem_hitBad7_iff.2 ⟨(good7_update_h_iff _).2 hG, fun t x ht hr ↦ ?_⟩
  rcases (reaches_updateH_iff hc).1 hr.1 with hr' | ⟨xi, hi, -⟩
  · exact hT t x ht ⟨hr', hr.2⟩
  · obtain rfl := hG.tail7_unique ⟨hi.isTail, hr.2⟩ ht0
    exact hs x ht

/-- **The explicit singleton tail of a one-block call**: its `k` row at the block and its `k'` row
at the intermediate rate. -/
theorem tail7_singleton {U : Dbs X Z} {x₀ : X} {a b : Z} (hk : U.k x₀ = some a)
    (hk' : U.k' (π (x₀, a)).1 = some b) : Tail7 π U [x₀] ((π (x₀, a)).2 + b) := by
  have h := IsTail.snoc (π := π) (D := U) (t := []) (zp := 0) IsTail.nil hk
    (show π (x₀, 0 + a) = ((π (x₀, a)).1, (π (x₀, a)).2) by rw [zero_add]) hk'
  rw [List.nil_append] at h
  exact ⟨h, by simp⟩

end Generic

/-! ## On the union with a frozen register -/

section Union

variable {X Z M : Type} [AddCommGroup X] [AddCommGroup Z] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {hit : List X → X → Prop} {F : Hw X Z}

/-- **One hit-free short tail at `c` keeps the union off the event** when a free live `D.h c`
changes to any value (or is erased). A cell hardwired in `F` is invisible. -/
theorem not_mem_liveHit7_updateH_of_tail7 {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (hD : (D, W, m) ∉ liveHit7 (M := M) π F hit) {c : Z} (hc : D.1 c = none) {t0 : List X}
    (ht0 : Tail7 π (union F D) t0 c) (hs : ∀ x, ¬hit t0 x) (u : Option X) :
    ((Function.update D.1 c u, D.2.1, D.2.2), W', m') ∉ liveHit7 (M := M) π F hit := by
  change union F (Function.update D.1 c u, D.2.1, D.2.2) ∉ HitBad7 π hit
  cases hF : F.1 c with
  | some w =>
    rw [leanSphincs.QuantumGame.Qrpm.Event.union_updateH_of_hw F hF]
    exact hD
  | none =>
    cases u with
    | none =>
      rw [Function.update_eq_self_iff.2 hc.symm]
      exact hD
    | some v =>
      have hUc : (union F D).h c = none := by
        show (F.1 c).or (D.1 c) = none
        rw [hF, hc]
        rfl
      rw [leanSphincs.QuantumGame.Qrpm.Event.union_updateH F hF]
      exact not_mem_hitBad7_updateH_of_tail7 hD hUc ht0 hs v

end Union

/-! ## The digest call of a user -/

section World

open Spec Private StaticWave leanSphincs.QuantumGame.Qrpm leanSphincs.Security
open leanSphincs.QuantumGame.Qrpm.Paths (Round)

variable {M : Type} {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {n : ℕ}
  {A : Fin n → Word} {T : Fin n → Table} {y : Fin n → @Round p.params → QuantumBridge.X}

/-- **The digest input of user `i` at a signed pair hits nothing**, for every selection vector,
disclosure vector and every user. -/
theorem hitFree_hmsg (hA : Function.Injective A) (sel : Fin n → @Qrom.Assembly.SelMem p.params)
    {signed : Fin n → Message → @Randomness p.params → Prop} {i : Fin n} {m : Message}
    {R : @Randomness p.params} (hs : signed i m R)
    (d : Fin n → Multiset (@ForsPrice.View p.params)) (x : QuantumBridge.X) :
    letI := p.params
    ¬hitₙ (strAt p A T y sel) (covAt p A T y signed) d
      (QuantumBridge.blocks (messageDigestInput (parOf p A T i) (dataOf p A T y i).root m R))
      x := by
  let _ := p.params
  rintro ⟨j, hj | ⟨hc, -⟩⟩
  · rw [strAt_hmsg] at hj
    cases hj
  · rw [covAt_hmsg_of_signed hA hs j] at hc
    cases hc

/-- **The `h` read of a stopped digest call of user `i` keeps a basis state off `B7`**: the call's
one-block input `[x₀]` is the digest input of `i` at a pair `signed i` visits (the pushed journal),
its `k` and `k'` rows are held by the union, and the `h` cell `c` of its capacity is free. Any
answer, at every actual register and memory. -/
theorem not_mem_bad7ₙ_readH (hA : Function.Injective A) {F : Hw QuantumBridge.X QuantumBridge.Z}
    {sel : Fin n → @Qrom.Assembly.SelMem p.params}
    {signed : Fin n → Message → @Randomness p.params → Prop}
    {d : Fin n → Multiset (@ForsPrice.View p.params)} {i : Fin n} {m : Message}
    {R : @Randomness p.params} (hs : signed i m R) {x₀ : QuantumBridge.X}
    (hx₀ : letI := p.params
      [x₀] = QuantumBridge.blocks (messageDigestInput (parOf p A T i) (dataOf p A T y i).root m R))
    {D : DbReg QuantumBridge.X QuantumBridge.Z} {W W' : Hw QuantumBridge.X QuantumBridge.Z}
    {m₀ m₁ : M} (hD : (D, W, m₀) ∉ bad7ₙ (M := M) π p A T y F sel signed d)
    {a b : QuantumBridge.Z} (hk : (union F D).k x₀ = some a)
    (hk' : (union F D).k' (π (x₀, a)).1 = some b) (hc : D.1 ((π (x₀, a)).2 + b) = none)
    (u : Option QuantumBridge.X) :
    ((Function.update D.1 ((π (x₀, a)).2 + b) u, D.2.1, D.2.2), W', m₁) ∉
      bad7ₙ (M := M) π p A T y F sel signed d := by
  let _ := p.params
  refine not_mem_liveHit7_updateH_of_tail7 hD hc (tail7_singleton hk hk') (fun x ↦ ?_) u
  rw [hx₀]
  exact hitFree_hmsg hA sel hs d x

end World

end leanSphincs.QuantumGame.Multi.Qrpm

end
