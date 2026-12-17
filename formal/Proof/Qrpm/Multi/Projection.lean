module

public import Proof.Qrpm.Multi.Monitored
public import Proof.Qrpm.Multi.Sources
public import Proof.Qrpm.Multi.Template
public import Proof.Qrpm.Assembly.PrunedGame

@[expose] public section

/-!
# From the monitored game to the grouped hidden comparison

The monitored joint game `monitoredJ` runs every user's read program against the **one** frozen
hardware `frozenJ` of the whole structural forest, on worlds with injective joint capacities, with
the outer flag `Function.Injective A`. Here it is compared with the linked tagged program of all
users against the global extra layer `layerₙ` of `Sources`, then with the bare program.

* `frozenJ_eq_union`: on injective joint capacities the frozen forest is the left-biased union of
  every user's frozen masks, the hardware `allMasksₙ` whose hidden cells have sources.
* `avg_keys_disabled_le`, `disabled_le`: the global layer is disabled for at most
  `disabledCost n (singleBound n) = n 2^-68 + S² 2^-1087 + S³ 2^-1024` (`S = n·2^221`) of the
  permutations and joint keys, for injective public words: the world average is rewritten by
  `avg_world` and `fs_assign` to the joint keys, where `Single.avg_keys_not_enabled_le` keeps the
  entering key outside and `π`, `k'` uniform inside.
* `monitoredAt_le`: **real to restricted**. At a world, the monitored payoff is at most the
  restricted payoff of the linked program plus the disabled flag, given the identity of the read
  program with the realized program on the frozen hardware (`hbr`).
* `monitoredJ_le`: for any comparison amplitude `c` of the restricted and bare programs at fixed
  injective words, `π` and bases,
  `monitoredJ ≤ (√compressedJ + c)² + disabledCost n (singleBound n)`; the flag
  `Function.Injective A` stays outside the averages (`compressedJ`). `monitoredJ_le_proj`: the
  same with the ledger cost `projectionCost p n (singleBound n)`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged _root_.leanSphincs.QuantumGame.Qrpm.Load
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Spec Private
open _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint (frozen_h_isSome
  frozen_k_isSome frozen_k'_isSome)
open scoped ENNReal Classical

variable {n P : ℕ}

/-! ## The frozen forest is the union of the frozen masks -/

section union

variable [Params] (M : Fin n → Mat) (π : Equiv.Perm (X × Z)) (y : Fin n → Paths.Round → X)
  {f : JointKey}

private theorem opt_eq {α : Type} {a b : Option α} (h1 : a ≠ none → b ≠ none)
    (h2 : ∀ v, b = some v → a = some v) : a = b := by
  cases b with
  | none => cases a with
    | none => rfl
    | some v => exact absurd rfl (h1 (Option.some_ne_none v))
  | some v => exact h2 v rfl

private theorem joinDb_some {κ ν : Type} {g : Fin n → κ → Option ν} {a : κ} {v : ν}
    (h : joinDb g a = some v) : ∃ i, g i a = some v := by
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨i, hi⟩

/-- **The frozen forest is the union of the users' frozen masks** on injective joint capacities. -/
theorem frozenJ_eq_union (hi : Function.Injective (capJ M π y f)) :
    frozenJ M π y f = unionMasks π M y f := by
  refine Prod.ext (funext fun z ↦ opt_eq (fun hz ↦ ?_) fun v hv ↦ ?_)
    (Prod.ext (funext fun x ↦ opt_eq (fun hx ↦ ?_) fun v hv ↦ ?_)
      (funext fun x ↦ opt_eq (fun hx ↦ ?_) fun v hv ↦ ?_))
  · by_cases h : ∃ u, capJ M π y f u = z
    · obtain ⟨u, hu⟩ := h
      refine joinDb_ne_none.mpr ⟨u.1, Option.isSome_iff_ne_none.mp ?_⟩
      exact (frozen_h_isSome (M u.1) π (y u.1) f z).mpr ⟨u.2, hu⟩
    · exact absurd (frozenJ_h_none M π y f fun u hu ↦ h ⟨u, hu⟩) hz
  · obtain ⟨i, h⟩ := joinDb_some hv
    exact progOf_frozenJ M π y hi i (.programH z v) h
  · by_cases h : ∃ u, xpJ M y u = x
    · obtain ⟨u, hu⟩ := h
      refine joinDb_ne_none.mpr ⟨u.1, Option.isSome_iff_ne_none.mp ?_⟩
      exact (frozen_k_isSome (M u.1) π (y u.1) f x).mpr ⟨u.2, hu⟩
    · exact absurd (frozenJ_k_none M π y f fun u hu ↦ h ⟨u, hu⟩) hx
  · obtain ⟨i, h⟩ := joinDb_some hv
    exact progOf_frozenJ M π y hi i (.programK x v) h
  · by_cases h : ∃ u, (midJ M π y f u).1 = x
    · obtain ⟨u, hu⟩ := h
      refine joinDb_ne_none.mpr ⟨u.1, Option.isSome_iff_ne_none.mp ?_⟩
      exact (frozen_k'_isSome (M u.1) π (y u.1) f x).mpr ⟨u.2, hu⟩
    · exact absurd (frozenJ_k'_none M π y f fun u hu ↦ h ⟨u, hu⟩) hx
  · obtain ⟨i, h⟩ := joinDb_some hv
    exact progOf_frozenJ M π y hi i (.programK' x v) h

end union

/-! ## The disabled layer, averaged over the permutation and the joint keys -/

section disabled

variable (p : Profile) (A : Fin n → Word)

/-- **The joint masks are disabled for at most `disabledCost n (singleBound n)`** of the
permutations and joint keys, for injective public words. -/
theorem avg_keys_disabled_le (hA : Function.Injective A) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun f : JointKey ↦
        flag (¬@EnabledMasks p.params n (paramₙ p A) π f)) ≤
      disabledCost n (singleBound n) :=
  avg_keys_not_enabled_param p hA

/-- **The disabled layer costs `disabledCost n (singleBound n)`** for injective public words: the
world average is the average over tables, rounds and joint keys (`avg_world`, `fs_assign`), and
the disabled flag reads only the joint keys. -/
theorem disabled_le (hA : Function.Injective A) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun w : @World p.params n ↦ flag (¬enabledₙ π p A w)) ≤
      disabledCost n (singleBound n) := by
  let _ := p.params
  refine le_of_eq_of_le (avg_congr fun π ↦ ?_) (avg_keys_disabled_le p A hA)
  have h := avg_world (n := n) fun _ _ f ↦ flag (¬EnabledMasks (paramₙ p A) π f)
  simp only [avg_const] at h
  exact h.symm

end disabled

/-! ## Restricted and bare payoffs of the linked program -/

section game

variable (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) {M : Type} [Fintype M]
  [DecidableEq M] (m₀ : Fin n → M)

/-- The restricted payoff: the linked program against the global extra layer. -/
noncomputable def restrictedₙ (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (w : @World p.params n) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output n × Bool) := ⊤
  (runtime1R X Z (layerₙ π p A w) ((∅ : Finset (@Coord p.params n)), m₀)).evalDist₂ .instruments
    (realizeT w x) (SubState.basis ()) (graphWon n)

/-- The bare payoff: the linked program against the empty hardwired register. -/
noncomputable def bareₙ (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (w : @World p.params n) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output n × Bool) := ⊤
  (runtimeR (X := X) (Z := Z) ((∅ : Finset (@Coord p.params n)), m₀)).evalDist₂ .instruments
    (realizeT w x) (SubState.basis ()) (graphWon n)

/-- **The compressed joint game** of a family of linked programs: the bare payoff, with the outer
flag of injective public words. -/
noncomputable def compressedJ
    (x : (Fin n → Word) → Equiv.Perm (X × Z) → (Fin n → Bases) →
      QComp (@Kitₙ p.params M n) U U (Output n × Bool)) : ℝ≥0∞ :=
  letI := p.params
  avg fun A : Fin n → Word ↦ flag (Function.Injective A) * avg fun π ↦ avg fun R ↦
    avg (bareₙ p m₀ (x A π R))

variable (b : Adversary n P Parallel.Rpm) (R : Fin n → Bases)

/-- **Real to restricted.** If the read program on the frozen forest is the realized linked
program against the frozen forest as extra layer (on injective joint capacities), the monitored
payoff is at most the restricted payoff plus the disabled flag. -/
theorem monitoredAt_le (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (w : @World p.params n)
    (hbr : letI := p.params; letI : MeasurableSpace (Output n × Bool) := ⊤
      Function.Injective (capJ (mats p A (table w)) π (ys w) (fs w)) →
      (spongeHardwiredReadRuntime X Z (frozenJ (mats p A (table w)) π (ys w) (fs w)) ()).evalDist₂
          .instruments (graphRead p π A (table w) (ys w) b R) (SubState.basis ()) (graphWon n) ≤
        (runtime1R X Z (frozenJ (mats p A (table w)) π (ys w) (fs w))
          ((∅ : Finset (@Coord p.params n)), m₀)).evalDist₂ .instruments (realizeT w x)
          (SubState.basis ()) (graphWon n)) :
    monitoredAt p A b π R w ≤ restrictedₙ π p A m₀ x w + flag (¬enabledₙ π p A w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  unfold monitoredAt
  dsimp only
  by_cases hi : Function.Injective (capJ (mats p A (table w)) π (ys w) (fs w))
  · rw [flag_true hi, one_mul]
    by_cases he : enabledₙ π p A w
    · refine ((hbr hi).trans_eq ?_).trans le_self_add
      unfold restrictedₙ layerₙ
      rw [ite_eq_left he, allMasksₙ, frozenJ_eq_union _ _ _ hi]
      rfl
    · rw [flag_true he]
      refine le_trans ?_ le_add_self
      exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
        (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)
  · rw [flag_false hi, zero_mul]
    exact zero_le

private theorem forget_flag (a : Prop) (t c e : ℝ≥0∞) (g : ℝ≥0∞)
    (h : a → t ≤ (g ^ (2⁻¹ : ℝ) + c) ^ 2 + e) :
    flag a * t ≤ ((flag a * g) ^ (2⁻¹ : ℝ) + c) ^ 2 + e := by
  by_cases ha : a
  · rw [flag_true ha, one_mul, one_mul]; exact h ha
  · rw [flag_false ha, zero_mul]; exact zero_le

/-- **The monitored joint game against the grouped comparison.** For any amplitude `c` bounding
the restricted against the bare payoff of the linked programs at injective words, the monitored
game is at most `(√compressedJ + c)²` plus the sharp disabled cost. -/
theorem monitoredJ_le
    (x : (Fin n → Word) → Equiv.Perm (X × Z) → (Fin n → Bases) →
      QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (hbr : ∀ A : Fin n → Word, Function.Injective A → ∀ π R (w : @World p.params n),
      letI := p.params; letI : MeasurableSpace (Output n × Bool) := ⊤
      Function.Injective (capJ (mats p A (table w)) π (ys w) (fs w)) →
      (spongeHardwiredReadRuntime X Z (frozenJ (mats p A (table w)) π (ys w) (fs w)) ()).evalDist₂
          .instruments (graphRead p π A (table w) (ys w) b R) (SubState.basis ()) (graphWon n) ≤
        (runtime1R X Z (frozenJ (mats p A (table w)) π (ys w) (fs w))
          ((∅ : Finset (@Coord p.params n)), m₀)).evalDist₂ .instruments (realizeT w (x A π R))
          (SubState.basis ()) (graphWon n))
    {c : ℝ≥0∞}
    (hh : ∀ A : Fin n → Word, Function.Injective A → ∀ π R,
      avg (restrictedₙ π p A m₀ (x A π R)) ≤ (avg (bareₙ p m₀ (x A π R)) ^ (2⁻¹ : ℝ) + c) ^ 2) :
    monitoredJ p b ≤ (compressedJ p m₀ x ^ (2⁻¹ : ℝ) + c) ^ 2 + disabledCost n (singleBound n) := by
  let _ := p.params
  unfold monitoredJ compressedJ
  refine Pruning.combine _ _ (fun _ ↦ disabledCost n (singleBound n)) c
    (fun A ↦ ?_) |>.trans (add_le_add le_rfl (avg_const _).le)
  refine forget_flag _ _ _ _ _ fun hA ↦ ?_
  let err := fun π : Equiv.Perm (X × Z) ↦ avg fun w : World n ↦ flag (¬enabledₙ π p A w)
  refine le_trans ?_ (add_le_add le_rfl (disabled_le p A hA))
  refine Pruning.combine _ _ err c fun π ↦ ?_
  refine le_trans ?_ (add_le_add le_rfl (avg_const (T := Fin n → Bases) (err π)).le)
  refine Pruning.combine _ _ (fun _ ↦ err π) c fun R ↦ ?_
  refine (avg_mono fun w ↦ monitoredAt_le π p A m₀ b R (x A π R) w
    (hbr A hA π R w)).trans ?_
  rw [avg_add]
  exact add_le_add (hh A hA π R) le_rfl

/-- **The projection row**: the same with the ledger cost `E_proj = projectionCost p n
(singleBound n)`, which also allows `n · publicLoss`. -/
theorem monitoredJ_le_proj
    (x : (Fin n → Word) → Equiv.Perm (X × Z) → (Fin n → Bases) →
      QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (hbr : ∀ A : Fin n → Word, Function.Injective A → ∀ π R (w : @World p.params n),
      letI := p.params; letI : MeasurableSpace (Output n × Bool) := ⊤
      Function.Injective (capJ (mats p A (table w)) π (ys w) (fs w)) →
      (spongeHardwiredReadRuntime X Z (frozenJ (mats p A (table w)) π (ys w) (fs w)) ()).evalDist₂
          .instruments (graphRead p π A (table w) (ys w) b R) (SubState.basis ()) (graphWon n) ≤
        (runtime1R X Z (frozenJ (mats p A (table w)) π (ys w) (fs w))
          ((∅ : Finset (@Coord p.params n)), m₀)).evalDist₂ .instruments (realizeT w (x A π R))
          (SubState.basis ()) (graphWon n))
    {c : ℝ≥0∞}
    (hh : ∀ A : Fin n → Word, Function.Injective A → ∀ π R,
      avg (restrictedₙ π p A m₀ (x A π R)) ≤ (avg (bareₙ p m₀ (x A π R)) ^ (2⁻¹ : ℝ) + c) ^ 2) :
    monitoredJ p b ≤
      (compressedJ p m₀ x ^ (2⁻¹ : ℝ) + c) ^ 2 + projectionCost p n (singleBound n) :=
  (monitoredJ_le p m₀ b x hbr hh).trans (add_le_add le_rfl le_self_add)

end game

end leanSphincs.QuantumGame.Multi.Qrpm

end
