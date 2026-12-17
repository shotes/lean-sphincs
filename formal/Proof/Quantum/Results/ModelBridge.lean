module

public import Proof.Quantum.Results.Translate
public import Proof.Quantum.Results.Transcript
public import Proof.Qrpm.Multi.One
import Proof.Quantum.Results.HonestCalls
import Proof.Quantum.Results.SeedVector

/-!
# From the scheme's forgery game to the coherent permutation estimates

First compare the two tests on each run at a fixed permutation and seed vector. Then average
with the actual seed law of `Spec.scheme`. For one key, erasing the unique user index also
preserves the exact mass, without a loss in width, rounds or signing requests.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open MeasureTheory _root_.Quantum
open scoped ENNReal

variable {n P : ℕ}

/-- Relabelling recorded runs by the verification test preserves the accepting event. -/
private theorem fixed_win (p : Spec.Profile) (w : Multi.PermWorld n) (s B q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) (E : Set Model.Quantum.GameResult)
    (hE : ∀ h (r : Run n), judge h r ∈ E ↔ Multi.winsWithin h q B s (pack r)) :
    letI : MeasurableSpace Model.Quantum.GameResult := ⊤
    let h := Multi.permHonest p w
    let sk := fun u ↦ (deterministic w.1 ((Spec.scheme p).generateKeys (w.2 u))).2
    let x := Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk))
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ .instruments
        (x.map (judge h)) (SubState.basis ()) E =
      Multi.winWithin (Multi.choicePermutations P w) h q B s (translate a) := by
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  let : MeasurableSpace (Run n) := ⊤
  intro h sk x
  refine Eq.trans ?_ (run_eq p w h sk (fun A u m ↦ run_sign P w.1 p (sk u) m (B := A)) a
    {z | Multi.winsWithin h q B s z})
  have tests : judge h ⁻¹' E = pack ⁻¹' {z | Multi.winsWithin h q B s z} :=
    Set.ext (hE h)
  rw [QuantumRuntime.evalDist₂, QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map
    (f := judge h) measurable_from_top, Measure.map_apply measurable_from_top
    MeasurableSpace.measurableSet_top, tests]
  rfl

/-- A test agreeing on every recorded run has exactly the coherent game's winning mass. -/
private theorem event_eq (p : Spec.Profile) (s B q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) (E : Set Model.Quantum.GameResult)
    (hE : ∀ h (r : Run n), judge h r ∈ E ↔ Multi.winsWithin h q B s (pack r)) :
    Model.Quantum.runWithRandomPermutation P (Model.Quantum.forgeryGame (Spec.scheme p) P a) E =
      Multi.rpmChoiceWinWithin p q B s (translate a) := by
  rw [Multi.rpmChoiceWinWithin, Multi.sampledWinWithin_uniform, avg_prod]
  let : MeasurableSpace Model.Quantum.GameResult := ⊤
  change avg (fun σ : Equiv.Perm Model.KeccakState ↦
    (Model.Quantum.permutationRuntime P σ).evalDist₂ .instruments
      (Model.Quantum.forgeryGame (Spec.scheme p) P a) (SubState.basis ()) E) = _
  refine avg_congr fun σ ↦ ?_
  rw [Model.Quantum.forgeryGame, QuantumComp₂.bind_eq]
  rw [seed_vector (n := n) (P := P) σ p
    (fun z ↦ Model.Quantum.runClassical ((Spec.scheme p).generateKeys z))
    (fun z ↦ deterministic σ ((Spec.scheme p).generateKeys z))
    (fun z ↦ run_generate P σ p z)]
  refine avg_congr fun z ↦ Eq.trans ?_ (fixed_win p (σ, z) s B q a E hE)
  simp only [QuantumRuntime.evalDist₂, QuantumComp₂.bind_eq, QuantumRuntime.run₂_bind,
    run_verify, SubInstrument.pure_bind, QuantumComp₂.pure_eq, QuantumRuntime.run₂_pure,
    QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  rfl

/-- Charging rounds and signing requests together bounds each count by `q` on every
accepting run, without changing the forged user's signing budget. -/
theorem advantage_le (p : Spec.Profile) (s q : ℕ)
    (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s {.direct, .sign} q a ≤
      Multi.rpmChoiceWinWithin p q q s (translate a) := by
  rw [Model.Quantum.advantage, ← event_eq p s q q a
    {r | r.won = true ∧ r.counts .direct ≤ q ∧ r.counts .sign ≤ q ∧ r.counts .signTarget ≤ s}
    (fun h ↦ test_iff h s q q)]
  unfold Model.Quantum.runWithRandomPermutation
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ ↦ measure_mono ?_)
  rintro r ⟨hw, hq, hs⟩
  simp [Model.Quantum.QueryCounts.work] at hq
  exact ⟨hw, (Nat.le_add_right _ _).trans hq, (Nat.le_add_left _ _).trans hq, hs⟩

/-- At one user no signing budget is lost in passing to the single-key estimate. -/
theorem advantage_one (p : Spec.Profile) (s q : ℕ)
    (a : Model.Quantum.Adversary 1 P PK Req Spec.Bytes) :
    Model.Quantum.advantage (Spec.scheme p) P s {.direct} q a =
      Parallel.rpmChoiceWinWithin p q s (Multi.toParallel (translate a)) := by
  unfold Model.Quantum.advantage
  refine (event_eq p s s q a _ ?_).trans ?_
  · intro h r
    simp [← test_iff, signTarget_one, Model.Quantum.QueryCounts.work]
  · rw [Multi.rpmChoiceWinWithin_one, min_self]

end leanSphincs.QuantumGame.ModelBridge
