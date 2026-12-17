module

public import Proof.Quantum.StaticWave.StoppedPay

@[expose] public section

/-!
# Forecast completions over a user vector

A forecast completes the journal disclosures `d : Fin n → Multiset V` of eligible users by
appending independent uniform kept views drawn from a finite tape. The residual capacity `r : Res`
fixes the tape type and the eligible users. A request at `u` is allowed by `Allows r u` and
changes the residual to `step r u`, even if `u` is no longer eligible as a forgery target.

`Tapes.expect r d Φ` is the finite average of a payoff `Φ` of the completed vector over the tape.
It dominates any quantity bounded by the payoff on every extension of the eligible disclosures.
For monotone payoffs it is monotone in the disclosures and satisfies the one-request law: averaging
the disclosure of a stopped search on fresh cells at `u` against the next completion is at most
the current completion (`Tapes.request`). This follows from the one-view law `head`. Memo hits
(`Tapes.memo`) and the reserve form (`Tapes.reserve_request`) follow, without a separate proof
per forecast.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open Stopped StaticWave.Cut Base.Domination

/-- A forecast completion of user-tagged disclosures by finite uniform tapes. -/
structure Tapes (n : ℕ) (V : Type) [Fintype V] where
  /-- The residual capacity, a classical parameter. -/
  Res : Type
  /-- The unused uniform views at a residual capacity. -/
  Tape : Res → Type
  fintype : ∀ r, Fintype (Tape r)
  nonempty : ∀ r, Nonempty (Tape r)
  /-- The users whose current disclosures must be retained in the completion. -/
  Eligible : Res → Fin n → Prop
  /-- The completed disclosures. -/
  complete : (r : Res) → Tape r → (Fin n → Multiset V) → Fin n → Multiset V
  le_complete : ∀ r t d u, Eligible r u → d u ≤ complete r t d u
  complete_mono : ∀ r t, Monotone (complete r t)
  /-- A request at a user is within the residual capacity. -/
  Allows : Res → Fin n → Prop
  /-- The residual capacity after a request, successful, failed or repeated. -/
  step : Res → Fin n → Res
  /-- Disclosing one uniform view and stepping cannot increase the average payoff. -/
  head : ∀ r u, Allows r u → ∀ (d : Fin n → Multiset V) (Φ : (Fin n → Multiset V) → ℝ≥0∞),
    Monotone Φ →
      (avg fun v : V => @avg (Tape (step r u)) (fintype _)
        fun t => Φ (complete (step r u) t (Function.update d u (d u + {v})))) ≤
        @avg (Tape r) (fintype r) fun t => Φ (complete r t d)

attribute [instance] Tapes.fintype Tapes.nonempty

namespace Tapes

variable {n : ℕ} {V : Type} [Fintype V] (T : Tapes n V)

/-- The completion average of a payoff of the completed disclosures. -/
noncomputable def expect (r : T.Res) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) : ℝ≥0∞ :=
  avg fun t : T.Tape r => Φ (T.complete r t d)

variable {T} {r : T.Res} {d d' : Fin n → Multiset V} {Φ Ψ : (Fin n → Multiset V) → ℝ≥0∞}

theorem expect_mono (h : ∀ e, Φ e ≤ Ψ e) : T.expect r d Φ ≤ T.expect r d Ψ :=
  avg_mono fun _ => h _

theorem expect_const (c : ℝ≥0∞) : T.expect r d (fun _ => c) = c := avg_const c

theorem expect_add : T.expect r d (fun e => Φ e + Ψ e) = T.expect r d Φ + T.expect r d Ψ :=
  avg_add _ _

theorem expect_mul (c : ℝ≥0∞) : T.expect r d (fun e => c * Φ e) = c * T.expect r d Φ :=
  avg_mul _ _

theorem expect_mul_right (c : ℝ≥0∞) : T.expect r d (fun e => Φ e * c) = T.expect r d Φ * c := by
  simp only [mul_comm _ c]
  exact expect_mul c

/-- It suffices to dominate `x` on extensions of the eligible users' disclosures. -/
theorem le_expect {x : ℝ≥0∞} (h : ∀ e, (∀ u, T.Eligible r u → d u ≤ e u) → x ≤ Φ e) :
    x ≤ T.expect r d Φ := by
  rw [← expect_const (T := T) (r := r) (d := d) x]
  exact avg_mono fun t => h _ (T.le_complete r t d)

/-- More current disclosures complete to more. -/
theorem expect_mono_left (hΦ : Monotone Φ) (h : d ≤ d') : T.expect r d Φ ≤ T.expect r d' Φ :=
  avg_mono fun t => hΦ (T.complete_mono r t h)

theorem monotone_expect (hΦ : Monotone Φ) : Monotone fun d => T.expect r d Φ :=
  fun _ _ h => expect_mono_left hΦ h

theorem expect_le (hΦ : ∀ e, Φ e ≤ 1) : T.expect r d Φ ≤ 1 := avg_le fun _ => hΦ _

theorem expect_ne_top (hΦ : ∀ e, Φ e ≠ ⊤) : T.expect r d Φ ≠ ⊤ := by
  unfold expect avg
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero))
    (ENNReal.sum_ne_top.2 fun _ _ => hΦ _)

/-- Finite Minkowski on the common completion: a pointwise root bound on completed disclosures
survives the average. -/
theorem expect_two {Φ Ψ Θ : (Fin n → Multiset V) → ℝ≥0∞}
    (h : ∀ e, Φ e ^ (2⁻¹ : ℝ) ≤ Ψ e ^ (2⁻¹ : ℝ) + Θ e ^ (2⁻¹ : ℝ)) :
    T.expect r d Φ ^ (2⁻¹ : ℝ) ≤ T.expect r d Ψ ^ (2⁻¹ : ℝ) + T.expect r d Θ ^ (2⁻¹ : ℝ) :=
  Compare.avg_two _ _ _ fun _ => h _

variable {u : Fin n}

/-- The completion after one more disclosure at `u`, as a monotone function of `u`'s multiset. -/
theorem monotone_update (hΦ : Monotone Φ) (r' : T.Res) :
    Monotone' fun m => T.expect r' (Function.update d u m) Φ :=
  fun _ _ h => expect_mono_left hΦ fun w => by
    by_cases hw : w = u
    · subst hw; simpa only [Function.update_self] using h
    · simp only [Function.update_of_ne hw, le_rfl]

variable [Nonempty V]

/-- **Memo hit**: the request consumes capacity and discloses nothing; the unused head is
discarded by monotonicity. -/
theorem memo (hr : T.Allows r u) (hΦ : Monotone Φ) : T.expect (T.step r u) d Φ ≤ T.expect r d Φ := by
  refine le_trans ?_ (T.head r u hr d Φ hΦ)
  rw [← avg_const (T := V) (T.expect (T.step r u) d Φ)]
  refine avg_mono fun v => ?_
  have h := monotone_update (T := T) (d := d) (u := u) hΦ (T.step r u) (d u)
    (d u + {v}) (Multiset.le_add_right _ _)
  simp only [Function.update_eq_self] at h
  exact h

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  {hit : Y → Bool} {view : Y → V} {c : ℕ} {ds : List D}

/-- **One request at `u`**, against fresh cells: the trajectory law of a stopped search (all
rejections and a first hit, or exhaustion) disclosing its kept view to `u` and consuming
capacity is dominated by the current completion, for every monotone payoff. -/
theorem request (hc : Fibers hit view c) (hs : ds.Nodup) (hr : T.Allows r u) (hΦ : Monotone Φ) :
    (∑' tr, trajectory hit ds tr *
        T.expect (T.step r u) (Function.update d u (d u + disclose (kept hit view tr))) Φ) ≤
      T.expect r d Φ := by
  rw [trajectory_sum hit ds
    (fun tr => T.expect (T.step r u) (Function.update d u (d u + disclose (kept hit view tr))) Φ)]
  exact (avg_kept_le hc hs (monotone_update (T := T) (d := d) (u := u) hΦ (T.step r u)) (d u)).trans
    (T.head r u hr d Φ hΦ)

/-- **The reserve form of one request.** Branch bounds with the same completion for the event,
the rate and the weight combine before taking roots; every request costs no additive amplitude. -/
theorem reserve_request (hc : Fibers hit view c) (hs : ds.Nodup) (hr : T.Allows r u)
    {φ ε : (Fin n → Multiset V) → ℝ≥0∞} (hφ : Monotone φ) (hε : Monotone ε)
    {f : List (D × Y) → ℝ≥0∞} {k e w : ℝ≥0∞}
    (h : ∀ tr, f tr ^ (2⁻¹ : ℝ) ≤
      reserve (trajectory hit ds tr *
          T.expect (T.step r u) (Function.update d u (d u + disclose (kept hit view tr))) φ)
        (trajectory hit ds tr *
          (T.expect (T.step r u) (Function.update d u (d u + disclose (kept hit view tr))) ε * w))
        (trajectory hit ds tr * w) k e) :
    (∑' tr, f tr) ^ (2⁻¹ : ℝ) ≤ reserve (T.expect r d φ) (T.expect r d ε * w) w k e := by
  refine (reserve_tsum h).trans ?_
  refine reserve_mono (request hc hs hr hφ) ?_ (sum_trajectory _ _ _).le le_rfl le_rfl
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (request hc hs hr hε) _

end Tapes

end leanSphincs.QuantumGame.Multi
