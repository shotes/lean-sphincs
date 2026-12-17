module

public import Proof.Quantum.Stopped.Interaction
public import Proof.Quantum.Stopped.Scan
public import Proof.Quantum.Stopped.Kept
public import Proof.Quantum.Expectation.Certified

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped.Engine

open scoped ENNReal
open leanSphincs.Security.ForsPrice leanSphincs.Quantum.Expectation

variable {D Y V W : Type}

theorem cells_nodup (e : Engine D Y V) (hi : ∀ m, Function.Injective (e.addr m))
    (m : Req) (b : Base) : (e.cells m b).Nodup := by
  apply window_nodup (hi m)
  cases e.profile <;> decide

variable [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] [Fintype V] [Nonempty V]

theorem balanced (e : Engine D Y V) (hi : ∀ m, Function.Injective (e.addr m)) {c : ℕ}
    (hc : Fibers e.hit e.view c) : e.Balanced := by
  intro m b g
  let ds := e.cells m b
  let k (o : Option V) := avg fun z ↦ g (o.getD z)
  refine (avg_kept hc (e.cells_nodup hi m b) k).trans ?_
  have hs : (avg fun v ↦ k (some v)) = avg g := avg_congr fun v ↦ avg_const (T := V) (g v)
  have hn : k none = avg g := rfl
  have hle : miss e.hit ^ ds.length ≤ 1 := pow_le_one₀ zero_le (miss_le_one _)
  rw [hs, hn, ← add_mul, add_tsub_cancel_of_le hle, one_mul]

/-- The *unconditional* coverage price of the disclosures, including paths on which
some signatures fail. `price` already includes landing. -/
theorem stopped_price [Params] (e : Engine D Y View) (hi : ∀ m, Function.Injective (e.addr m))
    {c : ℕ} (hc : Fibers e.hit e.view c) (a : Policy D Y View W) (n : ℕ) (f : D → Y) (w : W) :
    e.run a (fun t _ ↦ price t.seen) n (start f) w ≤ streamPrice n := by
  refine (e.run_le (e.balanced hi hc) a n f w price (fun {_ _} h ↦ price_mono _ _ h)).trans_eq ?_
  simp only [streamPrice, disclosedOf, leanSphincs.Base.Domination.freshAvg, Finset.card_univ, avg]

theorem automated_price (e : Engine D Y (@View automatedUsersKey))
    (hi : ∀ m, Function.Injective (e.addr m)) {c : ℕ} (hc : Fibers e.hit e.view c)
    (a : Policy D Y (@View automatedUsersKey) W) (n : ℕ) (hn : n ≤ Spec.Profile.limit .automated)
    (f : D → Y) (w : W) : e.run a (fun t _ ↦ @price automatedUsersKey t.seen) n (start f) w ≤
      ENNReal.ofReal (15668 / 10000 / 2 ^ 160) :=
  (@stopped_price D Y W _ _ _ _ automatedUsersKey e hi _ hc a n f w).trans
    (streamPrice_automated_le_of_le hn)

theorem standard_price (e : Engine D Y (@View standardUsersKey))
    (hi : ∀ m, Function.Injective (e.addr m)) {c : ℕ} (hc : Fibers e.hit e.view c)
    (a : Policy D Y (@View standardUsersKey) W) (n : ℕ) (hn : n ≤ Spec.Profile.limit .standard)
    (f : D → Y) (w : W) : e.run a (fun t _ ↦ @price standardUsersKey t.seen) n (start f) w ≤
      ENNReal.ofReal (4242 / 10000 / 2 ^ 160) :=
  (@stopped_price D Y W _ _ _ _ standardUsersKey e hi _ hc a n f w).trans
    (streamPrice_standard_le_of_le hn)

end leanSphincs.QuantumGame.Stopped.Engine
