module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.Budget.Stop

@[expose] public section

/-!
# Stopping the multi-user adversary

`stopFrom rq rb s used` stops before the first command exceeding the remaining depth `rq` or
signing total `rb`. It tracks the requests to each user in `used`, but tests the individual
cap `s` only at a returning leaf, against the selected user. Either failure has zero mass
(`QuantumGame.abort`). Requests to other users never make the target ineligible.

* `bounded_stopFrom`, `bounded_stop`: the stopped program is bounded on every path;
* `stopFrom_eq_self`, `stop_eq_of_bounded`: stopping changes nothing in a program already bounded
  on every path;
* `length_logAfter`, `logCount_logAfter`: each command appends exactly its signing charge to the log,
  and its charge to user `u` to that user's entries, also when the signer answers `none`;
* `branch_run_countFrom_stopFrom`: against every runtime, the counted logged run of the stopped
  program is that of the original program restricted, branch by branch, to the leaves whose
  totals and target log count fit the budgets;
* `countLawOf_signCount_ne_length`, `length_eq_sum_userCount`: the number of signing requests is
  the length of the log on almost every path, and the length of the log is the sum of the
  per-user counts.

Charges are classical functions of the commands, so nothing is measured to enforce a budget, and
nothing requires losslessness.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {J : Type} {T : J → QReg} {n : ℕ}

theorem charge_onQueries (cost : TaggedPort n J → ℕ) :
    Charge.OnQueries (spec := taggedSpec n T) (charge cost) :=
  fun _ _ ↦ rfl

/-- The entries of a log addressed to user `u`. -/
def logCount (u : Fin n) (log : Log n) : ℕ :=
  (log.filter fun e => decide (e.1 = u)).length

theorem userCount_eq (u : Fin n) (z : GameResult n) : userCount u z = logCount u z.1.2 := rfl

/-- Stop before exceeding either global budget. Reject an over-budget target only at return. -/
noncomputable def stopFrom : {A : QReg} → ℕ → ℕ → ℕ → (Fin n → ℕ) →
    IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf U (Forgery n)) A →
    IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf U (Forgery n)) A
  | _, _, _, s, used, IFreeM.pure x => if used x.2.1 ≤ s then IFreeM.pure x else abort
  | _, rq, rb, s, used, IFreeM.liftBind c k =>
      if charge direct _ c ≤ rq ∧ charge signing _ c ≤ rb then
        IFreeM.liftBind c fun b ↦ stopFrom (rq - charge direct _ c) (rb - charge signing _ c) s
          (fun u ↦ used u + charge (atUser u) _ c) (k b)
      else abort

/-- Start with the full depth and signing budgets and no requests to any user. -/
noncomputable def stop (q B s : ℕ) (a : TaggedAdversary n T) : TaggedAdversary n T :=
  fun pk ↦ stopFrom q B s 0 (a pk)

section
variable {A : QReg}

/-- The stopped program respects both global budgets and returns only eligible targets. -/
theorem bounded_stopFrom (rq rb s : ℕ) (used : Fin n → ℕ)
    (x : QComp (taggedSpec n T) A U (Forgery n)) :
    IFreeM.IsChargeBound (stopFrom rq rb s used x) (charge direct) rq ∧
    IFreeM.IsChargeBound (stopFrom rq rb s used x) (charge signing) rb ∧
    TargetBound s used (stopFrom rq rb s used x) := by
  induction x using IFreeM.inductionOn generalizing rq rb used with
  | pure _ l =>
      rw [stopFrom]
      split_ifs with h
      · exact ⟨by trivial, by trivial, h⟩
      · exact ⟨isChargeBound_abort (charge_onQueries _) rq,
          isChargeBound_abort (charge_onQueries _) rb, fun b ↦ b.down.elim⟩
  | liftBind _ c k ih =>
      rw [stopFrom]
      split_ifs with h
      · refine ⟨(IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.1, fun b ↦ ?_⟩,
          (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.2, fun b ↦ ?_⟩, fun b ↦ ?_⟩
        · exact (ih b _ _ _).1
        · exact (ih b _ _ _).2.1
        · exact (ih b _ _ _).2.2
      · exact ⟨isChargeBound_abort (charge_onQueries _) rq,
          isChargeBound_abort (charge_onQueries _) rb, fun b ↦ b.down.elim⟩

/-- Stopping changes nothing in a program bounded on every path. -/
theorem stopFrom_eq_self {x : QComp (taggedSpec n T) A U (Forgery n)} {rq rb s : ℕ}
    {used : Fin n → ℕ} (hq : IFreeM.IsChargeBound x (charge direct) rq)
    (hb : IFreeM.IsChargeBound x (charge signing) rb) (hs : TargetBound s used x) :
    stopFrom rq rb s used x = x := by
  induction x using IFreeM.inductionOn generalizing rq rb used with
  | pure _ l => rw [stopFrom, ite_eq_left (show used l.2.1 ≤ s from hs)]
  | liftBind _ c k ih =>
      replace hq := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hq
      replace hb := (IFreeM.isChargeBound_liftBind_iff _ _ _).1 hb
      rw [stopFrom, ite_eq_left ⟨hq.1, hb.1⟩]
      exact congrArg (IFreeM.liftBind c) (funext fun b ↦ ih b (hq.2 b) (hb.2 b) (hs b))

end

variable {P : ℕ} {I : Type} {R : I → QReg}

/-- The stopped adversary is bounded by `q` rounds, `B` signing requests overall and `s` requests
for the user selected at each returning leaf. -/
theorem bounded_stop (q B s : ℕ) (a : Adversary n P R) : Bounded (stop q B s a) q B s :=
  fun pk ↦ bounded_stopFrom q B s 0 (a pk)

/-- Stopping a bounded adversary changes nothing. -/
theorem stop_eq_of_bounded {q B s : ℕ} {a : Adversary n P R} (ha : Bounded a q B s) :
    stop q B s a = a :=
  funext fun pk ↦ stopFrom_eq_self (ha pk).1 (ha pk).2.1 (ha pk).2.2

/-! ## Logging -/



/-- The failing program logs nothing. -/
theorem logSigns_abort {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) {A : QReg}
    (log : Log n) :
    logSigns leaf (abort (spec := taggedSpec n T) (X := X) (A := A)) log = abort :=
  congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)



theorem length_logAfter {A : QReg} (c : (Cmds (taggedSpec n T)).A A)
    (b : (Cmds (taggedSpec n T)).B A c) (log : Log n) :
    (logAfter c b log).length = log.length + charge signing A c := by
  rcases c with _ | ⟨_ | _, _, _⟩
  · rfl
  · rfl
  · exact List.length_append

theorem logCount_logAfter (u : Fin n) {A : QReg} (c : (Cmds (taggedSpec n T)).A A)
    (b : (Cmds (taggedSpec n T)).B A c) (log : Log n) :
    logCount u (logAfter c b log) = logCount u log + charge (atUser u) A c := by
  rcases c with _ | ⟨_ | ⟨v, m⟩, _, _⟩
  · rfl
  · rfl
  · change (List.filter _ (log ++ [(v, m, b.down)])).length = _ + (if v = u then 1 else 0)
    rw [List.filter_append, List.length_append]
    by_cases hv : v = u <;> simp [hv, logCount]

/-- The length of a log is the sum of its per-user counts. -/
theorem length_eq_sum_logCount (log : Log n) : log.length = ∑ u, logCount u log := by
  induction log with
  | nil => simp [logCount]
  | cons e log ih =>
      have hu : ∀ u : Fin n, logCount u (e :: log) = logCount u log + if e.1 = u then 1 else 0 := by
        intro u
        by_cases h : e.1 = u <;> simp [logCount, h]
      rw [List.length_cons, ih, Finset.sum_congr rfl fun u _ ↦ hu u]
      simp [Finset.sum_add_distrib]

theorem length_eq_sum_userCount (z : GameResult n) : z.1.2.length = ∑ u, userCount u z :=
  length_eq_sum_logCount z.1.2

/-! ## Runs -/

section
variable (Rt : QuantumRuntime (taggedSpec n T)) {B : QReg} {α : Type}

/-- The leaf of a logged program. -/
abbrev logLeaf (u : QReg) (l : QuantumComp₂.Leaf B α u) (log : Log n) :
    QuantumComp₂.Leaf B (α × Log n) u :=
  ⟨l.1, (l.2, log)⟩



/-- The signing count grows with the log along every path. -/
theorem branch_run_countFrom_logSigns_length {A : QReg}
    (x : IFreeM (Cmds (taggedSpec n T)) (QuantumComp₂.Leaf B α) A) (log : Log n) (d b : ℕ)
    (p : Σ u, QuantumComp₂.Leaf B ((α × Log n) × ℕ × ℕ) u)
    (hp : p.2.2.2.2 + log.length ≠ p.2.2.1.2.length + b) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns logLeaf x log) (d, b))).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log d b with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun e ↦ hp ?_
      subst e
      exact Nat.add_comm _ _
  | liftBind _ c k ih =>
      exact branch_run_liftBind_eq_zero Rt c _ p fun r ↦ ih r _ _ _ fun e ↦ hp (by
        have hl := length_logAfter c r log
        dsimp only at e
        omega)

/-- **Stopping restricts the counted logged run.** From prefix `log` and totals `(d, b)`, keep
exactly the leaves with at most `d + rq` direct rounds, `b + rb` signing requests and `s` requests
to the selected user in the full log. -/
theorem branch_run_countFrom_stopFrom {A : QReg}
    (x : QComp (taggedSpec n T) A U (Forgery n)) (log : Log n) (d b rq rb s : ℕ)
    (p : Σ u, QuantumComp₂.Leaf U (GameResult n) u) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns logLeaf (stopFrom rq rb s (fun u ↦ logCount u log) x) log) (d, b))).branch p =
      if directCount p.2.2 ≤ d + rq ∧ signCount p.2.2 ≤ b + rb ∧
          userCount p.2.2.1.1.1 p.2.2 ≤ s then
        (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
          (logSigns logLeaf x log) (d, b))).branch p
      else 0 := by
  induction x using IFreeM.inductionOn generalizing log d b rq rb with
  | pure _ l =>
      rw [stopFrom]
      by_cases ht : logCount l.2.1 log ≤ s
      · rw [ite_eq_left ht]
        split_ifs with hp
        · rfl
        · refine DSubInstrument.branch_ret_of_ne _ fun h ↦ hp ?_
          subst h
          exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, ht⟩
      · rw [ite_eq_right ht, logSigns_abort]
        refine (branch_run_countFrom_abort Rt countLeaf (d, b) p).trans ?_
        split_ifs with hp
        · symm
          refine DSubInstrument.branch_ret_of_ne _ fun h ↦ ht ?_
          subst h
          exact hp.2.2
        · rfl
  | liftBind _ c k ih =>
      rw [stopFrom]
      by_cases hc : charge direct _ c ≤ rq ∧ charge signing _ c ≤ rb
      · rw [ite_eq_left hc]
        have step := fun r ↦ ih r (logAfter c r log) (d + charge direct _ c)
          (b + charge signing _ c) (rq - charge direct _ c) (rb - charge signing _ c)
        simp only [logCount_logAfter, Nat.add_assoc, Nat.add_sub_of_le hc.1,
          Nat.add_sub_of_le hc.2] at step
        split_ifs with hp
        · exact branch_run_liftBind_congr Rt c _ _ p fun r ↦ (step r).trans (ite_eq_left hp)
        · exact branch_run_liftBind_eq_zero Rt c _ p fun r ↦ (step r).trans (ite_eq_right hp)
      · rw [ite_eq_right hc, logSigns_abort]
        refine (branch_run_countFrom_abort Rt countLeaf (d, b) p).trans ?_
        split_ifs with hp
        · exact (branch_run_liftBind_eq_zero Rt c _ p fun _ ↦
            branch_run_countFrom_of_not_le Rt _ _ p (by
              unfold directCount signCount at hp
              dsimp only
              omega)).symm
        · rfl

end

/-- The number of signing requests is the length of the log, except on a null set. -/
theorem countLawOf_signCount_ne_length (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) :
    countLawOf O h a {z | signCount z ≠ z.1.2.length} = 0 := by
  let : MeasurableSpace (GameResult n) := ⊤
  change ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments _).outcomeMeasure _ _ = 0
  rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_eq_zero_iff.2 fun z ↦ ?_
  by_cases hz : signCount z ≠ z.1.2.length
  · have h0 : ((runtimeOf O (fun u => (h u).sign)).run₂ .instruments
        (counted (logged (a (fun u => (h u).pk))))).branch z = 0 :=
      branch_run_countFrom_logSigns_length _ _ _ _ _ _ (by simpa [signCount] using hz)
    rw [h0]
    simp
  · rw [Set.indicator_of_notMem hz, mul_zero]

/-- The number of signing requests is the sum of the per-user counts, except on a null set. -/
theorem countLawOf_signCount_ne_sum (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) :
    countLawOf O h a {z | signCount z ≠ ∑ u, userCount u z} = 0 := by
  simp only [← length_eq_sum_userCount]
  exact countLawOf_signCount_ne_length O h a

end leanSphincs.QuantumGame.Multi

end
