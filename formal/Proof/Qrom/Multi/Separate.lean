module

public import Proof.Qrom.Multi.Tapes

@[expose] public section

/-!
# The separate forecast

For `k u = s + 1 - used u`, user `u` is eligible exactly when `0 < k u`. An eligible user's
disclosures are completed with `k u - 1` independent kept views. An ineligible user's disclosures
are masked to zero and its tape is empty. Every request decrements the corresponding residual
with saturation; requests need not stop when a user loses eligibility.

The spectator streams are averaged first (`sepAvg_split`), splitting off the requested stream by
`Equiv.piSplitAt`. While the requested user stays eligible, its next view is a uniform head.
Otherwise the tape lengths do not change and masking can only decrease a monotone payoff.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open StaticWave.Cut

variable {n : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The completion average of independent per-user streams of lengths `k`. -/
noncomputable def sepAvg (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) : ℝ≥0∞ :=
  avg fun t : (u : Fin n) → Fin (k u) → V => Φ fun u => d u + (List.ofFn (t u) : Multiset V)

/-- The disclosures with `m` at `u` and the spectators' completed streams elsewhere. -/
def splitVec (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ} (m : Multiset V)
    (s : (w : {w // w ≠ u}) → Fin (κ w) → V) : Fin n → Multiset V :=
  fun w => if hw : w = u then m else d w + (List.ofFn (s ⟨w, hw⟩) : Multiset V)

/-- The spectator average at `u`, a function of `u`'s multiset. -/
noncomputable def spectate (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (m : Multiset V) : ℝ≥0∞ :=
  avg fun s : (w : {w // w ≠ u}) → Fin (κ w) → V => Φ (splitVec d u m s)

theorem splitVec_update (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ}
    (x m : Multiset V) (s : (w : {w // w ≠ u}) → Fin (κ w) → V) :
    splitVec (Function.update d u x) u m s = splitVec d u m s := by
  funext w
  unfold splitVec
  split_ifs with hw
  · rfl
  · rw [Function.update_of_ne hw]

theorem spectate_update (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (x : Multiset V) :
    spectate (Function.update d u x) u κ Φ = spectate d u κ Φ := by
  funext m
  simp only [spectate, splitVec_update]

theorem splitVec_mono (d : Fin n → Multiset V) (u : Fin n) {κ : {w // w ≠ u} → ℕ}
    {m m' : Multiset V} (h : m ≤ m') (s : (w : {w // w ≠ u}) → Fin (κ w) → V) :
    splitVec d u m s ≤ splitVec d u m' s := fun w => by
  unfold splitVec
  split_ifs
  · exact h
  · exact le_rfl

theorem spectate_mono (d : Fin n → Multiset V) (u : Fin n) (κ : {w // w ≠ u} → ℕ)
    {Φ : (Fin n → Multiset V) → ℝ≥0∞} (hΦ : Monotone Φ) :
    Base.Domination.Monotone' (spectate d u κ Φ) :=
  fun _ _ h => avg_mono fun s => hΦ (splitVec_mono d u h s)

/-- **Average the spectator streams first.** The completion average is the scalar forecast of
the requested user's stream against the spectator average. -/
theorem sepAvg_split (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (u : Fin n) :
    sepAvg k d Φ = forecast (spectate d u (fun w => k w.1) Φ) (d u) (k u) := by
  unfold sepAvg forecast spectate
  calc _ = avg fun t : (w : Fin n) → Fin (k w) → V =>
        (fun p : (Fin (k u) → V) × ((w : {w // w ≠ u}) → Fin (k w.1) → V) =>
          Φ (splitVec d u (d u + (List.ofFn p.1 : Multiset V)) p.2))
          (Equiv.piSplitAt u (fun w => Fin (k w) → V) t) := by
        refine avg_congr fun t => congrArg Φ (funext fun w => ?_)
        simp only [Equiv.piSplitAt, Equiv.coe_fn_mk, splitVec]
        split_ifs with hw
        · subst hw; rfl
        · rfl
    _ = _ := (avg_equiv (Equiv.piSplitAt u (fun w => Fin (k w) → V))
        (fun p : (Fin (k u) → V) × ((w : {w // w ≠ u}) → Fin (k w.1) → V) =>
          Φ (splitVec d u (d u + (List.ofFn p.1 : Multiset V)) p.2))).trans (avg_prod _)

/-- The head of `u`'s stream is one uniform view; spectators are unchanged. -/
theorem sepAvg_head (k : Fin n → ℕ) (u : Fin n) (hk : 0 < k u) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) :
    (avg fun v : V => sepAvg (Function.update k u (k u - 1)) (Function.update d u (d u + {v})) Φ) =
      sepAvg k d Φ := by
  have hκ : (fun w : {w // w ≠ u} => Function.update k u (k u - 1) w.1) = fun w => k w.1 :=
    funext fun w => Function.update_of_ne w.2 _ _
  simp only [sepAvg_split _ _ Φ u, hκ, spectate_update, Function.update_self]
  rw [← forecast_succ, Nat.sub_add_cancel hk]

/-- Discard the journal disclosures of users no longer eligible to win. -/
def eligibleViews (k : Fin n → ℕ) (d : Fin n → Multiset V) : Fin n → Multiset V :=
  fun u => if 0 < k u then d u else 0

/-- Split off a uniform head if one remains, and otherwise drop the requested coordinate. -/
theorem sepAvg_masked_head (k : Fin n → ℕ) (u : Fin n) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) (hΦ : Monotone Φ) :
    let k' := Function.update k u (k u - 1)
    (avg fun v : V => sepAvg (fun w => k' w - 1)
      (eligibleViews k' (Function.update d u (d u + {v}))) Φ) ≤
      sepAvg (fun w => k w - 1) (eligibleViews k d) Φ := by
  intro k'
  by_cases hu : 0 < k u - 1
  · have hlen : (fun w => k' w - 1) =
        Function.update (fun w => k w - 1) u (k u - 1 - 1) := by
      funext w
      by_cases hw : w = u
      · simp only [hw, k', Function.update_self]
      · simp only [k', Function.update_of_ne hw]
    have hmask (v : V) : eligibleViews k' (Function.update d u (d u + {v})) =
        Function.update (eligibleViews k d) u (eligibleViews k d u + {v}) := by
      funext w
      by_cases hw : w = u
      · simp only [hw, eligibleViews, k', Function.update_self, ite_eq_left hu,
          ite_eq_left (show 0 < k u by omega)]
      · simp only [eligibleViews, k', Function.update_of_ne hw]
    simp only [hlen, hmask]
    exact (sepAvg_head (fun w => k w - 1) u hu (eligibleViews k d) Φ).le
  · have hlen : (fun w => k' w - 1) = fun w => k w - 1 := by
      funext w
      by_cases hw : w = u
      · simp only [hw, k', Function.update_self, Nat.eq_zero_of_not_pos hu]
      · simp only [k', Function.update_of_ne hw]
    rw [hlen, ← avg_const (T := V) (sepAvg (fun w => k w - 1) (eligibleViews k d) Φ)]
    refine avg_mono fun v => avg_mono fun t => hΦ fun w => add_le_add_left ?_ _
    by_cases hw : w = u
    · simp only [hw, eligibleViews, k', Function.update_self, ite_eq_right hu]
      exact Multiset.zero_le _
    · simp only [eligibleViews, k', Function.update_of_ne hw, le_rfl]

/-- The separate forecast at residual budget vector `k`. -/
@[reducible] def Tapes.separate (n : ℕ) (V : Type) [Fintype V] [Nonempty V] : Tapes n V where
  Res := Fin n → ℕ
  Tape k := (u : Fin n) → Fin (k u - 1) → V
  fintype _ := inferInstance
  nonempty _ := inferInstance
  Eligible k u := 0 < k u
  complete k t d := fun u => eligibleViews k d u + (List.ofFn (t u) : Multiset V)
  le_complete _ _ _ _ hu := by
    rw [eligibleViews, ite_eq_left hu]
    exact Multiset.le_add_right _ _
  complete_mono k _ _ _ h u := by
    refine add_le_add_left ?_ _
    unfold eligibleViews
    split_ifs
    · exact h u
    · exact le_rfl
  Allows _ _ := True
  step k u := Function.update k u (k u - 1)
  head k u _ d Φ hΦ := sepAvg_masked_head k u d Φ hΦ

/-- The separate completion averages the remaining streams after masking. -/
theorem separate_expect (k : Fin n → ℕ) (d : Fin n → Multiset V)
    (Φ : (Fin n → Multiset V) → ℝ≥0∞) :
    (Tapes.separate n V).expect k d Φ = sepAvg (fun u => k u - 1) (eligibleViews k d) Φ := rfl

theorem separate_eligible {k : Fin n → ℕ} {u : Fin n} :
    (Tapes.separate n V).Eligible k u ↔ 0 < k u := Iff.rfl

theorem separate_step (k : Fin n → ℕ) (u : Fin n) :
    (Tapes.separate n V).step k u = Function.update k u (k u - 1) := rfl

end leanSphincs.QuantumGame.Multi
