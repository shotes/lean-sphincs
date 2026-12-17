module

public import Proof.Quantum.Multi.Inline
public import Proof.Quantum.Compile.Basic
public import Proof.Quantum.Parallel.Compare

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum IPFunctor MeasureTheory
open scoped ENNReal

variable {I Θ α : Type} {R : I → QReg} {n q : ℕ}

namespace Test

def judge : QuantumGame.Honest where
  pk := []
  sign _ := none
  verify f := f.2.isEmpty

noncomputable def code (event : α → Prop) (o : α) : F := by
  classical
  exact (Vector.replicate _ 0, if event o then [] else [0])

theorem wins_code (event : α → Prop) (o : α) :
    QuantumGame.wins judge (code event o, []) ↔ event o := by
  classical
  by_cases h : event o <;> simp [QuantumGame.wins, QuantumGame.fresh, judge, code, h]

def embedded (x : QComp (directSpec R) U U α) : QComp (QuantumGame.spec R) U U α :=
  QuantumGame.embed x

noncomputable def tester (x : QComp (directSpec R) U U α) (event : α → Prop) :
    QuantumGame.Adversary R := fun _ ↦ (embedded x).bind fun y ↦ QuantumComp₂.pure (code event y)

theorem bounded {x : QComp (directSpec R) U U α} (event : α → Prop)
    (hx : QuantumComp.IsTotalQueryBound x q) : QuantumGame.Bounded (tester x event) q 0 := by
  intro _
  unfold tester
  constructor
  · apply IFreeM.IsChargeBound.mono _ (Nat.add_zero q).le
    apply FreeM₂.isChargeBound_bind
    · exact isChargeBound_embed_direct hx
    · intro; trivial
  · apply FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0)
    · exact isChargeBound_embed_signing x 0
    · intro; trivial

theorem test_log (x : QComp (directSpec R) U U α) (event : α → Prop) :
    QuantumGame.logged (tester x event judge.pk) =
      (embedded x).map (fun y ↦ (code event y, ([] : QuantumGame.Log))) := by
  rw [QuantumComp₂.map_eq_bind_pure]
  unfold QuantumGame.logged tester embedded
  unfold QuantumComp₂.bind FreeM₂.bind
  erw [QuantumGame.logSigns_embed_bind]
  refine congrArg (IFreeM.bind _) (funext fun A ↦ funext fun z ↦ ?_)
  obtain ⟨e,y⟩ := z
  subst e
  rfl

theorem win_eq (O : QuantumRuntime (directSpec R)) (x : QComp (directSpec R) U U α)
    (event : α → Prop) : QuantumGame.winOf O judge (tester x event) =
      (letI : MeasurableSpace α := ⊤
       O.evalDist₂ .instruments x (SubState.basis ()) {y | event y}) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace QuantumGame.Output := ⊤
  have he : QuantumGame.lawOf O judge (tester x event) =
      (O.evalDist₂ .instruments x (SubState.basis ())).map
        (fun y ↦ (code event y, ([] : QuantumGame.Log))) := by
    unfold QuantumGame.lawOf QuantumRuntime.evalDist₂
    rw [test_log, QuantumRuntime.run₂_map, embedded]
    erw [QuantumGame.run₂_embed O judge.sign .instruments x,
      SubInstrument.outcomeMeasure_map_eq_map measurable_from_top]
    rfl
  rw [QuantumGame.winOf, he, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top]
  exact congrArg _ (Set.ext (wins_code event))

end Test

variable [Fintype Θ] [Nonempty Θ]

theorem compare_hidden (A : Action R) (C : Θ → Action R) (h : Honest n)
    {a : TaggedAdversary n R} (ha : ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q)
    {δ : ℝ≥0∞} (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ C t i x)) ≤ δ) :
    avg (fun t ↦ winOf (unitaryOracle (C t)) h a) ^ (2⁻¹ : ℝ) ≤
      winOf (unitaryOracle A) h a ^ (2⁻¹ : ℝ) + 2 * q * δ ^ (2⁻¹ : ℝ) := by
  have eq (B : Action R) :
      QuantumGame.win B Test.judge (Test.tester (directProgram h a) (wins h)) =
        winOf (unitaryOracle B) h a := by
    rw [QuantumGame.win, Test.win_eq, winOf, lawOf_eq]
  simpa only [eq] using Compare.compare_hidden A C Test.judge
    (Test.bounded (wins h) (directProgram_bound h ha)) hb

theorem winOf_le_one (O : QuantumRuntime (directSpec R)) (h : Honest n)
    (a : TaggedAdversary n R) : winOf O h a ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  have hi : IsSubprobabilityMeasure (lawOf O h a) := by unfold lawOf; infer_instance
  exact (measure_mono (Set.subset_univ _)).trans hi.1

end leanSphincs.QuantumGame.Multi
