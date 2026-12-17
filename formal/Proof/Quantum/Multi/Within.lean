module

public import Proof.Quantum.Multi.Stop

@[expose] public section

/-!
# Counted multi-user security is all-path security

`countLawOf O h a` (`Proof/Quantum/Compat/MultiSufCma.lean`) is the joint law of the output (user,
forgery and tagged signing log) and the numbers of direct rounds and signing requests on the path,
against any direct runtime `O`. The per-user counts are read from the very same log. Then:

* `countLawOf_stop`: the counted law of `stop q B s a` is the counted law of `a` restricted to at
  most `q` rounds, `B` signing requests and `s` requests to the selected user; `lawOf_stop_apply` and
  `winOf_stop` read off the output law and the winning mass;
* `countLawOf_eq_restrict_of_bounded`: a `Bounded` adversary's counted law is already restricted;
* `winWithin_eq_stop`, `sampledWinWithin_eq_stop`: the in-budget winning mass of `a` is the raw
  winning mass of `stop q B s a`, in every world with the same stopped adversary;
* `secure_iff_bounded`: `Secure` is equivalent to the same bound on the raw winning mass of every
  adversary `Bounded` on all paths. `Secure.of_bounded` and `Secure.apply_bounded` are its two
  directions.

Nothing is assumed of the runtime: no losslessness, purity or independence of responses.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

variable {J : Type} {T : J → QReg} {n : ℕ}

/-! ## Laws -/

section
variable (O : QuantumRuntime (directSpec T)) (h : Honest n)

/-- **Stopping restricts the counted law** to at most `q` direct rounds, `B` signing requests and
`s` requests to the selected user. -/
theorem countLawOf_stop (q B s : ℕ) (a : TaggedAdversary n T) :
    countLawOf O h (stop q B s a) =
      @Measure.restrict _ ⊤ (countLawOf O h a)
        {z | directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s} := by
  let : MeasurableSpace (GameResult n) := ⊤
  ext S hS
  rw [Measure.restrict_apply hS, countLawOf, countLawOf, QuantumRuntime.evalDist₂,
    QuantumRuntime.evalDist₂, DSubInstrument.outcomeMeasure_apply _ _ hS,
    DSubInstrument.outcomeMeasure_apply _ _ (hS.inter trivial)]
  refine tsum_congr fun z ↦ ?_
  have e : ((runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
        (counted (logged (stop q B s a fun u ↦ (h u).pk)))).branch z =
      if directCount z ≤ 0 + q ∧ signCount z ≤ 0 + B ∧ userCount z.1.1.1 z ≤ s then
        ((runtimeOf O fun u ↦ (h u).sign).run₂ .instruments
          (counted (logged (a fun u ↦ (h u).pk)))).branch z
      else 0 :=
    branch_run_countFrom_stopFrom _ (a fun u ↦ (h u).pk) [] 0 0 q B s ⟨_, rfl, z⟩
  simp only [zero_add] at e
  rw [e]
  by_cases hz : directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s
  · rw [ite_eq_left hz]
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem (Set.mem_inter hzS hz)]
    · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem
        (show z ∉ S ∩ {z | directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s} from
          fun hm ↦ hzS hm.1)]
  · rw [ite_eq_right hz, Set.indicator_of_notMem
      (show z ∉ S ∩ {z | directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s} from
        fun hm ↦ hz hm.2)]
    simp

/-- A bounded adversary's counted law is already restricted to its budgets. -/
theorem countLawOf_eq_restrict_of_bounded {P : ℕ} {I : Type} {R : I → QReg}
    (O : QuantumRuntime (directSpec (Parallel.reg P R))) {q B s : ℕ} {a : Adversary n P R}
    (ha : Bounded a q B s) :
    countLawOf O h a = @Measure.restrict _ ⊤ (countLawOf O h a)
      {z | directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s} := by
  conv_lhs => rw [← stop_eq_of_bounded ha]
  exact countLawOf_stop O h q B s a

/-- The output law forgets the counts. -/
theorem lawOf_eq_map (a : TaggedAdversary n T) :
    lawOf O h a = @Measure.map _ _ ⊤ ⊤ resultOutput (countLawOf O h a) := by
  let : MeasurableSpace (Output n) := ⊤
  let : MeasurableSpace (GameResult n) := ⊤
  change ((runtimeOf O fun u ↦ (h u).sign).run₂ _ (logged (a fun u ↦ (h u).pk))).outcomeMeasure _ =
    (((runtimeOf O fun u ↦ (h u).sign).run₂ _
      (counted (logged (a fun u ↦ (h u).pk)))).outcomeMeasure _).map Prod.fst
  rw [← SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    ← QuantumRuntime.run₂_map]
  exact congrArg (fun x ↦ ((runtimeOf O fun u ↦ (h u).sign).run₂ .instruments x).outcomeMeasure _)
    (countBy_map_fst _ _ (logged (a fun u ↦ (h u).pk))).symm

/-- The output law of the stopped adversary on an event: the mass of the paths with output in the
event within all three budgets. -/
theorem lawOf_stop_apply (q B s : ℕ) (a : TaggedAdversary n T) (S : Set (Output n)) :
    lawOf O h (stop q B s a) S = countLawOf O h a
      {z | resultOutput z ∈ S ∧ directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s} := by
  let : MeasurableSpace (Output n) := ⊤
  let : MeasurableSpace (GameResult n) := ⊤
  rw [lawOf_eq_map, countLawOf_stop, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, Measure.restrict_apply MeasurableSpace.measurableSet_top]
  rfl

/-- The winning mass is the counted mass of the winning outputs. -/
theorem winOf_eq_countLawOf (a : TaggedAdversary n T) :
    winOf O h a = countLawOf O h a {z | wins h (resultOutput z)} := by
  let : MeasurableSpace (Output n) := ⊤
  let : MeasurableSpace (GameResult n) := ⊤
  rw [winOf, lawOf_eq_map, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

/-- **The stopped adversary wins exactly on the winning paths within budget.** -/
theorem winOf_stop (q B s : ℕ) (a : TaggedAdversary n T) :
    winOf O h (stop q B s a) = countLawOf O h a {z | winsWithin h q B s z} :=
  lawOf_stop_apply O h q B s a _

theorem winOf_stop_le (q B s : ℕ) (a : TaggedAdversary n T) :
    winOf O h (stop q B s a) ≤ winOf O h a := by
  rw [winOf_stop, winOf_eq_countLawOf]
  exact measure_mono fun _ hz ↦ hz.1

/-- **The in-budget winning mass is the raw winning mass of the stopped adversary.** -/
theorem winWithin_eq_stop (q B s : ℕ) (a : TaggedAdversary n T) :
    winWithin O h q B s a = winOf O h (stop q B s a) :=
  (winOf_stop O h q B s a).symm

theorem winWithin_le_winOf (q B s : ℕ) (a : TaggedAdversary n T) :
    winWithin O h q B s a ≤ winOf O h a := by
  rw [winWithin_eq_stop]
  exact winOf_stop_le O h q B s a

/-- A bounded adversary wins within its budgets exactly when it wins. -/
theorem winWithin_eq_of_bounded {P : ℕ} {I : Type} {R : I → QReg}
    (O : QuantumRuntime (directSpec (Parallel.reg P R))) {q B s : ℕ} {a : Adversary n P R}
    (ha : Bounded a q B s) : winWithin O h q B s a = winOf O h a := by
  rw [winWithin_eq_stop, stop_eq_of_bounded ha]

end

/-! ## Averages and security -/

section
variable {P : ℕ} {I Ω : Type} {R : I → QReg}

/-- `winWithin_eq_stop` in every sampled world, with the same stopped adversary. -/
theorem sampledWinWithin_eq_stop (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n) (q B s : ℕ)
    (a : Adversary n P R) :
    sampledWinWithin μ O h q B s a = sampledWin μ O h (stop q B s a) :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winWithin_eq_stop (O w) (h w) q B s a)

theorem sampledWinWithin_eq_of_bounded (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → Honest n) {q B s : ℕ}
    {a : Adversary n P R} (ha : Bounded a q B s) :
    sampledWinWithin μ O h q B s a = sampledWin μ O h a := by
  rw [sampledWinWithin_eq_stop, stop_eq_of_bounded ha]

variable {μ : Distribution Ω} {O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))}
  {h : Ω → Honest n} {B s : ℕ} {bound : ℕ → ℝ≥0∞}

/-- **Counted and all-path security agree.** A bound on the in-budget winning mass of every
adversary is the same bound on the raw winning mass of every adversary bounded on all paths. -/
theorem secure_iff_bounded :
    Secure n P R μ O h B s bound ↔
      ∀ (q : ℕ) (a : Adversary n P R), Bounded a q B s → sampledWin μ O h a ≤ bound q := by
  refine ⟨fun hs q a ha ↦ ?_, fun hb q a ↦ ?_⟩
  · rw [← sampledWinWithin_eq_of_bounded μ O h ha]
    exact hs q a
  · rw [sampledWinWithin_eq_stop]
    exact hb q _ (bounded_stop q B s a)

/-- Security from a bound on every adversary bounded on all paths. -/
theorem Secure.of_bounded
    (hb : ∀ (q : ℕ) (a : Adversary n P R), Bounded a q B s → sampledWin μ O h a ≤ bound q) :
    Secure n P R μ O h B s bound :=
  secure_iff_bounded.2 hb

/-- Security bounds the raw winning mass of every adversary bounded on all paths. -/
theorem Secure.apply_bounded (hs : Secure n P R μ O h B s bound) (q : ℕ) (a : Adversary n P R)
    (ha : Bounded a q B s) : sampledWin μ O h a ≤ bound q :=
  secure_iff_bounded.1 hs q a ha

end

end leanSphincs.QuantumGame.Multi

end
