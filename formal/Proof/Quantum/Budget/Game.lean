module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Budget.Stop

@[expose] public section

/-!
# Stopping the quantum SUF-CMA adversary

`stop q s a` runs the adversary `a` of `Proof/Quantum/Compat/Game.lean` until its first command that would
be its `q + 1`-st direct call or its `s + 1`-st signing request, and fails there with no mass. The
test is on the classical port of a command; no query input is measured, and the adversary need not
be lossless.

`countLawOf O h a` (`Proof/Quantum/Compat/Game.lean`) is the joint law of the output (forgery and signing
log) and the numbers of direct calls and signing requests on the path, against any direct oracle
`O`. Then:

* `countLawOf_stop`: the counted law of the stopped adversary is the counted law of `a`
  restricted to at most `q` direct calls and at most `s` signing requests; `lawOf_stop` and
  `winOf_stop` read off the output law and the winning mass;
* `bounded_stop`, `stop_eq_of_bounded`: the stopped adversary is `Bounded` by `q` and `s`, and an
  adversary already `Bounded` is its own stopping, so its counted law is already restricted
  (`countLawOf_eq_restrict_of_bounded`);
* `countLawOf_signs_ne_length`: the number of signing requests is the length of the log on almost
  every path, including requests answered by `none` and repeated messages;
* `winWithin_eq_stop`, `sampledWinWithin_eq_stop`: the in-budget winning mass of `a` is the
  winning mass of `stop q s a`, in every world with the same stopped adversary;
* `secure_iff_bounded`: `Secure` is equivalent to the same bound on the winning mass of every
  adversary `Bounded` on all paths. `Secure.of_bounded` and `Secure.apply_bounded` are its two
  directions.

Budgets `0` are included: `stop 0 0 a` fails at its first call.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame

open _root_.Quantum

variable {I : Type} {R : I → QReg}

theorem charge_onQueries (cost : Port I → ℕ) : Charge.OnQueries (spec := spec R) (charge cost) :=
  fun _ _ ↦ rfl

/-- The adversary stopped before its first direct call beyond `q` or signing request beyond `s`. -/
noncomputable def stop (q s : ℕ) (a : Adversary R) : Adversary R :=
  fun pk ↦ stopBy (charge direct) (charge signing) q s (a pk)

/-! ## Programs -/

theorem logSigns_stopFrom {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) {A : QReg}
    (x : IFreeM (Cmds (spec R)) X A) (q s : ℕ) (log : Log) :
    logSigns leaf (stopFrom (charge direct) (charge signing) q s x) log =
      stopFrom (charge direct) (charge signing) q s (logSigns leaf x log) := by
  induction x using IFreeM.inductionOn generalizing q s log with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      change _ = stopFrom (charge direct) (charge signing) q s
        (.liftBind a fun b ↦ logSigns leaf (k b) (logAfter a b log))
      by_cases hb : charge direct _ a ≤ q ∧ charge signing _ a ≤ s
      · rw [stopFrom_liftBind_of_le hb, stopFrom_liftBind_of_le hb]
        exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _ _ _)
      · rw [stopFrom_liftBind_of_not hb, stopFrom_liftBind_of_not hb]
        exact congrArg (IFreeM.liftBind _) (funext fun b ↦ b.down.elim)

/-- Logging commutes with stopping. -/
theorem logged_stopBy {A B : QReg} {α : Type} (x : QComp (spec R) A B α) (q s : ℕ) :
    logged (stopBy (charge direct) (charge signing) q s x) =
      stopBy (charge direct) (charge signing) q s (logged x) :=
  logSigns_stopFrom _ x q s []

/-- The stopped adversary is bounded by `q` direct calls and `s` signing requests on every path. -/
theorem bounded_stop (q s : ℕ) (a : Adversary R) : Bounded (stop q s a) q s := fun pk ↦
  ⟨isChargeBound_stopFrom_left (charge_onQueries _) q s (a pk),
    isChargeBound_stopFrom_right (charge_onQueries _) q s (a pk)⟩

/-- Stopping a bounded adversary changes nothing. -/
theorem stop_eq_of_bounded {q s : ℕ} {a : Adversary R} (ha : Bounded a q s) : stop q s a = a :=
  funext fun pk ↦ stopFrom_eq_self _ _ (ha pk).1 (ha pk).2

/-! ## Laws -/

variable (O : QuantumRuntime (directSpec R)) (h : Honest)

/-- The output law forgets the counts. -/
theorem lawOf_eq_map (a : Adversary R) :
    lawOf O h a = @Measure.map _ _ ⊤ ⊤ Prod.fst (countLawOf O h a) := by
  let : MeasurableSpace Output := ⊤
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  change (QuantumRuntime.run₂ _ _ (logged (a h.pk))).outcomeMeasure _ =
    ((QuantumRuntime.run₂ _ _ (counted (logged (a h.pk)))).outcomeMeasure _).map Prod.fst
  rw [← SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    ← QuantumRuntime.run₂_map]
  exact congrArg (fun x ↦ ((runtimeOf O h.sign).run₂ .instruments x).outcomeMeasure _)
    (countBy_map_fst _ _ (logged (a h.pk))).symm

/-- **Stopping restricts the counted law** to at most `q` direct calls and `s` signing
requests. -/
theorem countLawOf_stop (q s : ℕ) (a : Adversary R) :
    countLawOf O h (stop q s a) =
      @Measure.restrict _ ⊤ (countLawOf O h a) {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} := by
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  change (runtimeOf O h.sign).evalDist₂ .instruments
      (counted (logged (stopBy (charge direct) (charge signing) q s (a h.pk))))
      (SubState.basis ()) = _
  rw [logged_stopBy]
  exact evalDist₂_countBy_stopBy _ _ q s _

/-- A bounded adversary's counted law is already restricted to its budgets. -/
theorem countLawOf_eq_restrict_of_bounded {q s : ℕ} {a : Adversary R} (ha : Bounded a q s) :
    countLawOf O h a = @Measure.restrict _ ⊤ (countLawOf O h a) {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} := by
  conv_lhs => rw [← stop_eq_of_bounded ha]
  exact countLawOf_stop O h q s a

/-- The output law of the stopped adversary. -/
theorem lawOf_stop (q s : ℕ) (a : Adversary R) :
    lawOf O h (stop q s a) =
      @Measure.map _ _ ⊤ ⊤ Prod.fst
        (@Measure.restrict _ ⊤ (countLawOf O h a) {o | o.2.1 ≤ q ∧ o.2.2 ≤ s}) := by
  rw [lawOf_eq_map, countLawOf_stop]

/-- The output law of the stopped adversary on an event: the mass of the paths with output in the
event within budget. -/
theorem lawOf_stop_apply (q s : ℕ) (a : Adversary R) (S : Set Output) :
    lawOf O h (stop q s a) S = countLawOf O h a {o | o.1 ∈ S ∧ o.2.1 ≤ q ∧ o.2.2 ≤ s} := by
  let : MeasurableSpace Output := ⊤
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  rw [lawOf_stop, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top,
    Measure.restrict_apply MeasurableSpace.measurableSet_top]
  rfl

/-- The winning mass is the counted mass of the winning outputs. -/
theorem winOf_eq_countLawOf (a : Adversary R) :
    winOf O h a = countLawOf O h a {o | wins h o.1} := by
  let : MeasurableSpace Output := ⊤
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  rw [winOf, lawOf_eq_map, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

/-- **The stopped adversary wins exactly on the winning paths within budget.** -/
theorem winOf_stop (q s : ℕ) (a : Adversary R) :
    winOf O h (stop q s a) = countLawOf O h a {o | wins h o.1 ∧ o.2.1 ≤ q ∧ o.2.2 ≤ s} :=
  lawOf_stop_apply O h q s a _

theorem winOf_stop_le (q s : ℕ) (a : Adversary R) : winOf O h (stop q s a) ≤ winOf O h a := by
  rw [winOf_stop, winOf_eq_countLawOf]
  exact measure_mono fun _ ho ↦ ho.1

/-- `countLawOf_stop` at the unitary oracle of `act`. -/
theorem countLaw_stop (act : Action R) (q s : ℕ) (a : Adversary R) :
    countLaw act h (stop q s a) =
      @Measure.restrict _ ⊤ (countLaw act h a) {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} :=
  countLawOf_stop _ h q s a

/-- `winOf_stop` at the unitary oracle of `act`. -/
theorem win_stop (act : Action R) (q s : ℕ) (a : Adversary R) :
    win act h (stop q s a) = countLaw act h a {o | wins h o.1 ∧ o.2.1 ≤ q ∧ o.2.2 ≤ s} :=
  winOf_stop _ h q s a

theorem win_stop_le (act : Action R) (q s : ℕ) (a : Adversary R) :
    win act h (stop q s a) ≤ win act h a :=
  winOf_stop_le _ h q s a

/-! ## Signing requests and the log -/

theorem length_logAfter {A : QReg} (c : QuantumComp.Cmd .instruments (spec R) A) (b : c.Resp)
    (log : Log) : (logAfter c b log).length = log.length + charge signing A c := by
  rcases c with _ | ⟨_ | m, _, _⟩
  · rfl
  · rfl
  · exact List.length_append

/-- Along every path the count of signing requests grows with the log. -/
theorem branch_run_countFrom_logSigns (Rt : QuantumRuntime (spec R)) {B : QReg} {α : Type}
    {A : QReg} (x : IFreeM (Cmds (spec R)) (QuantumComp₂.Leaf B α) A) (log : Log) (n : ℕ × ℕ)
    (p : Σ u, QuantumComp₂.Leaf B ((α × Log) × ℕ × ℕ) u)
    (hp : p.2.2.2.2 + log.length ≠ p.2.2.1.2.length + n.2) :
    (Rt.run .instruments (countFrom (charge direct) (charge signing) countLeaf
      (logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x log) n)).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing log n with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun e ↦ hp ?_
      subst e
      exact Nat.add_comm _ _
  | liftBind _ a k ih =>
      exact branch_run_liftBind_eq_zero Rt a _ p fun b ↦ ih b _ _ fun e ↦ hp (by
        have hl := length_logAfter (R := R) a b log
        dsimp only at e
        omega)

/-- The number of signing requests is the length of the log, except on a null set. -/
theorem countLawOf_signs_ne_length (a : Adversary R) :
    countLawOf O h a {o | o.2.2 ≠ o.1.2.length} = 0 := by
  let : MeasurableSpace (Output × ℕ × ℕ) := ⊤
  change ((runtimeOf O h.sign).run₂ .instruments _).outcomeMeasure _ _ = 0
  rw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  refine tsum_eq_zero_iff.2 fun o ↦ ?_
  by_cases ho : o.2.2 ≠ o.1.2.length
  · have h0 : ((runtimeOf O h.sign).run₂ .instruments (counted (logged (a h.pk)))).branch o = 0 :=
      branch_run_countFrom_logSigns _ _ _ _ _ (by simpa using ho)
    rw [h0]
    simp
  · rw [Set.indicator_of_notMem ho, mul_zero]

/-! ## Averages and security -/

/-- The sampled winning mass of the stopped adversary. -/
theorem sampledWin_stop {Ω : Type} (μ : Distribution Ω) (O : Ω → QuantumRuntime (directSpec R))
    (h : Ω → Honest) (q s : ℕ) (a : Adversary R) :
    sampledWin μ O h (stop q s a) =
      ∑' ω, μ.val ω * countLawOf (O ω) (h ω) a {o | wins (h ω) o.1 ∧ o.2.1 ≤ q ∧ o.2.2 ≤ s} := by
  simp only [sampledWin, winOf_stop]

/-! ## Counted observations -/

/-- **The in-budget winning mass is the winning mass of the stopped adversary.** -/
theorem winWithin_eq_stop (O : QuantumRuntime (directSpec R)) (h : Honest) (q s : ℕ)
    (a : Adversary R) : winWithin O h q s a = winOf O h (stop q s a) :=
  (winOf_stop O h q s a).symm

/-- `winWithin_eq_stop` in every sampled world, with the same stopped adversary. -/
theorem sampledWinWithin_eq_stop {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) (q s : ℕ) (a : Adversary R) :
    sampledWinWithin μ O h q s a = sampledWin μ O h (stop q s a) :=
  tsum_congr fun ω ↦ congrArg (μ.val ω * ·) (winWithin_eq_stop (O ω) (h ω) q s a)

theorem winWithin_le_winOf (O : QuantumRuntime (directSpec R)) (h : Honest) (q s : ℕ)
    (a : Adversary R) : winWithin O h q s a ≤ winOf O h a := by
  rw [winWithin_eq_stop]
  exact winOf_stop_le O h q s a

/-- A bounded adversary wins within its budgets exactly when it wins. -/
theorem winWithin_eq_of_bounded (O : QuantumRuntime (directSpec R)) (h : Honest) {q s : ℕ}
    {a : Adversary R} (ha : Bounded a q s) : winWithin O h q s a = winOf O h a := by
  rw [winWithin_eq_stop, stop_eq_of_bounded ha]

theorem sampledWinWithin_eq_of_bounded {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) {q s : ℕ} {a : Adversary R}
    (ha : Bounded a q s) : sampledWinWithin μ O h q s a = sampledWin μ O h a := by
  rw [sampledWinWithin_eq_stop, stop_eq_of_bounded ha]

section secure

variable {Ω : Type} {μ : Distribution Ω} {O : Ω → QuantumRuntime (directSpec R)}
  {h : Ω → Honest} {limit : ℕ} {bound : ℕ → ℝ≥0∞}

/-- **Counted and all-path security agree.** A bound on the in-budget winning mass of every
adversary is the same bound on the winning mass of every adversary bounded on all paths. -/
theorem secure_iff_bounded :
    Secure μ O h limit bound ↔
      ∀ (q : ℕ) (a : Adversary R), Bounded a q limit → sampledWin μ O h a ≤ bound q := by
  refine ⟨fun hs q a ha ↦ ?_, fun hb q a ↦ ?_⟩
  · rw [← sampledWinWithin_eq_of_bounded μ O h ha]
    exact hs q a
  · rw [sampledWinWithin_eq_stop]
    exact hb q _ (bounded_stop q limit a)

/-- Security from a bound on every adversary bounded on all paths. -/
theorem Secure.of_bounded
    (hb : ∀ (q : ℕ) (a : Adversary R), Bounded a q limit → sampledWin μ O h a ≤ bound q) :
    Secure μ O h limit bound :=
  secure_iff_bounded.2 hb

/-- Security bounds the winning mass of every adversary bounded on all paths. -/
theorem Secure.apply_bounded (hs : Secure μ O h limit bound) (q : ℕ) (a : Adversary R)
    (ha : Bounded a q limit) : sampledWin μ O h a ≤ bound q :=
  secure_iff_bounded.1 hs q a ha

end secure

end leanSphincs.QuantumGame

end
