module

public import Proof.Qrpm.Assembly.Book
public import Proof.Qrpm.Assembly.MixedTarget
public import Proof.Qrpm.Assembly.RoomExposure

@[expose] public section

/-!
# The QRPM shadow ledger event

`bad π p P T y f t j d` is the shadow QRPM event (`Shadow.shadowBad`) at `2^79` hardwired cells of
the initial hardwire `startHw` (frozen structural rows over the static trial rows of
`t = (h, k, k')`), with the mixed structural target at the static selection and the digest tails of
the pairs no page of the journal `j` visits.

* `mem_bad_blind`: membership reads neither the actual hardwired cells nor the memory.
* `mem_bad_congr_reg`: databases agreeing off the static registry
  `(trialCaps, trialRates, trialXis)` have the same membership (`startHw` covers the registry).
* `bad_mono`: inflation in `d`; `bad_anti_pages`: more journal pages, a smaller event.
* `predicted_access_bad`, `predicted_access_bad_grade`: `Cut.predicted_access` with charge
  `6 · qrpmRate (2^79 + (2^79 - 1)) d` per sponge call, from database grade (resp. `Pruning.grade`)
  at most `N` with `N + 1 ≤ 2^79 - 1`, e.g. `2^72` (`predicted_access_bad_grade72`).
* `initial_not_bad`: for a separated skeleton and a digest parameter apart from the structural
  addresses, databases supported on the static registry are outside the event, for every `d`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.SkeletonMixed

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Paths FixedTrial
open _root_.Quantum _root_.Quantum.Sponge

variable [Params] {M : Mat} {y : Round → X} {π : Equiv.Perm (X × Z)} {f : JointKey}
  {T T' : X → Z} {H : Z → X}

theorem startHw_h_isSome {z : Z} (hz : z ∈ trialCaps M y π T T') :
    ((startHw M y π f T T' H).1 z).isSome := by
  change (((frozen M π y f).1 z).or (if z ∈ trialCaps M y π T T' then some (H z) else none)).isSome
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
  cases (frozen M π y f).1 z <;> rfl

theorem startHw_k_isSome {x : X} (hx : x ∈ trialRates M y) :
    ((startHw M y π f T T' H).2.1 x).isSome := by
  change (((frozen M π y f).2.1 x).or (if x ∈ trialRates M y then some (T x) else none)).isSome
  rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
  cases (frozen M π y f).2.1 x <;> rfl

theorem startHw_k'_isSome {x : X} (hx : x ∈ trialXis M y π T) :
    ((startHw M y π f T T' H).2.2 x).isSome := by
  change (((frozen M π y f).2.2 x).or (if x ∈ trialXis M y π T then some (T' x) else none)).isSome
  rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
  cases (frozen M π y f).2.2 x <;> rfl

/-- **The view of `startHw` ignores the databases on the static registry.** -/
theorem hwView_startHw_congr {D D' : DbReg X Z}
    (h1 : ∀ z ∉ trialCaps M y π T T', D.1 z = D'.1 z)
    (h2 : ∀ x ∉ trialRates M y, D.2.1 x = D'.2.1 x)
    (h3 : ∀ x ∉ trialXis M y π T, D.2.2 x = D'.2.2 x) :
    hwView (startHw M y π f T T' H) D = hwView (startHw M y π f T T' H) D' := by
  have key {α β : Type} {w d d' : α → Option β} {S : α → Prop} (hw : ∀ a, S a → (w a).isSome)
      (hd : ∀ a, ¬S a → d a = d' a) : (fun a ↦ (w a).or (d a)) = fun a ↦ (w a).or (d' a) := by
    funext a
    by_cases ha : S a
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hw a ha)
      rw [hv, Option.some_or, Option.some_or]
    · rw [hd a ha]
  exact Prod.ext (key (fun _ ↦ startHw_h_isSome) h1)
    (Prod.ext (key (fun _ ↦ startHw_k_isSome) h2) (key (fun _ ↦ startHw_k'_isSome) h3))

/-- Databases supported on the static registry add nothing to the view of `startHw`. -/
theorem hwView_startHw_of_reg {D : DbReg X Z}
    (h1 : ∀ z, (D.1 z).isSome → z ∈ trialCaps M y π T T')
    (h2 : ∀ x, (D.2.1 x).isSome → x ∈ trialRates M y)
    (h3 : ∀ x, (D.2.2 x).isSome → x ∈ trialXis M y π T) :
    hwView (startHw M y π f T T' H) D = startHw M y π f T T' H :=
  hwView_eq_self (fun z hz ↦ startHw_h_isSome (h1 z hz)) (fun x hx ↦ startHw_k_isSome (h2 x hx))
    (fun x hx ↦ startHw_k'_isSome (h3 x hx))

end leanSphincs.QuantumGame.Qrpm.SkeletonMixed

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit
open GraphRuntime.Staged.Pruning (Store)

/-- **The shadow ledger event** of the world `(π, p, P, T, y, f)`, the static keys
`t = (h, k, k')`, the journal `j` and the disclosure `d`. -/
noncomputable abbrev bad {M : Type} (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z) (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) : Set (Store p M) :=
  letI := p.params
  Shadow.shadowBad π (2^79) (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1)
    (fun _ _ ↦ MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1)))
    (fun _ _ ↦ Event.pairTail (material p P T).P (data p P T y).root (visited p j)) d

variable {M : Type} {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word} {T : Table}
  {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z} {j : @Journal p.params}
  {d : Multiset (@Security.ForsPrice.View p.params)}

/-- **Memory- and hardwire-blind.** -/
theorem mem_bad_blind {D : DbReg X Z} {W W' : Hw X Z} {m m' : Finset (@Joint.Coord p.params) × M} :
    (D, W, m) ∈ bad (M := M) π p P T y f t j d ↔ (D, W', m') ∈ bad (M := M) π p P T y f t j d :=
  Iff.rfl

/-- **The static registry is reserved**: databases agreeing off `(trialCaps, trialRates, trialXis)`
have the same membership. -/
theorem mem_bad_congr_reg {D D' : DbReg X Z} {W : Hw X Z} {m : Finset (@Joint.Coord p.params) × M}
    (h1 : letI := p.params; ∀ z ∉ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2,
      D.1 z = D'.1 z)
    (h2 : letI := p.params; ∀ x ∉ SkeletonMixed.trialRates (material p P T) y, D.2.1 x = D'.2.1 x)
    (h3 : letI := p.params; ∀ x ∉ SkeletonMixed.trialXis (material p P T) y π t.2.1,
      D.2.2 x = D'.2.2 x) :
    (D, W, m) ∈ bad (M := M) π p P T y f t j d ↔ (D', W, m) ∈ bad (M := M) π p P T y f t j d := by
  let _ := p.params
  have e : union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D =
      union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D' := by
    rw [union, union, SkeletonMixed.hwView_startHw_congr h1 h2 h3]
  simp only [Shadow.mem_shadowBad_iff, Event.qrpmBad, Set.mem_union, Event.mem_hwTargetBad_iff, e]

/-- **Inflation**: more disclosed views, a larger event. -/
theorem bad_mono {d' : Multiset (@Security.ForsPrice.View p.params)} (h : d ≤ d') :
    bad (M := M) π p P T y f t j d ⊆ bad (M := M) π p P T y f t j d' :=
  letI := p.params
  fun ⟨_, _, _⟩ hx ↦
    Shadow.mem_shadowBad_iff.2 (Room.qrpmBad_mono h (Shadow.mem_shadowBad_iff.1 hx))

/-- **Shrinking**: a journal with more pages exempts more pairs, a smaller event. -/
theorem bad_anti_pages {j' : @Journal p.params} (h : letI := p.params; j.pages ⊆ j'.pages) :
    bad (M := M) π p P T y f t j' d ⊆ bad (M := M) π p P T y f t j d := by
  let _ := p.params
  refine fun ⟨_, _, _⟩ hx ↦ Shadow.mem_shadowBad_iff.2 (Room.qrpmBad_shrink le_rfl
    (fun _ _ _ _ h ↦ h) (fun _ _ t ht ↦ ?_) d (Shadow.mem_shadowBad_iff.1 hx))
  obtain ⟨m, ρ, rfl, hn⟩ := Event.pairTail_eq_true_iff.1 ht
  refine Event.pairTail_eq_true_iff.2 ⟨m, ρ, rfl, fun ⟨r, hr, hv⟩ ↦ hn ⟨r, h hr, hv⟩⟩

/-! ## One sponge call -/

section access

open scoped Classical
open StaticWave.Cut

variable [Fintype M] [DecidableEq M]

/-- **`predicted_access` for the ledger event**, charge `6 · qrpmRate (2^79 + (2^79 - 1)) d`, from
database grade `N` with `N + 1 ≤ 2^79 - 1`. -/
theorem predicted_access_bad (hπ : PermGood π 18) (m₀ : Finset (@Joint.Coord p.params) × M)
    (i : SpongePort) {A : QReg} (E : QReg) (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Store p M)) (d : Multiset (@Security.ForsPrice.View p.params))
    (n : ℕ) {N : ℕ}
    (hN : N + 1 ≤ 2^79 - 1)
    (hg : QuerySupportedOn (fun a : A × Store p M ↦ dbGrade a.2.1) (Set.Iic N) ρ.matrix) :
    letI := p.params;
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ bad (M := M) π p P T y f t j d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ bad (M := M) π p P T y f t j d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  letI := p.params
  predicted_access m₀ i E e ρ _ d n (fun d' ↦ Event.qrpmRate (2^79 + (2^79 - 1)) d')
    (fun _ W m ↦ Shadow.upClosed_slice_shadowBad W m) (fun d' ↦ Event.qrpmRate_ne_top _ d')
    (fun _ W m ↦ (Shadow.freshBound_slice_shadowBad hπ (2^79 - 1) W m).mono hN) hg

/-- The same from the actual grade `Pruning.grade` at most `N`. -/
theorem predicted_access_bad_grade (hπ : PermGood π 18) (m₀ : Finset (@Joint.Coord p.params) × M)
    (i : SpongePort) {A : QReg} (E : QReg) (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Store p M)) (d : Multiset (@Security.ForsPrice.View p.params))
    (n : ℕ) {N : ℕ}
    (hN : N + 1 ≤ 2^79 - 1)
    (hg : letI := p.params;
      QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π (material p P T) y f a.2)
        (Set.Iic N) ρ.matrix) :
    letI := p.params;
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ bad (M := M) π p P T y f t j d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ bad (M := M) π p P T y f t j d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  predicted_access_bad hπ m₀ i E e ρ d n hN
    (Room.supported_live_grade p (material p P T) π y f hg)

/-- **At geometric grade at most `2^72`.** -/
theorem predicted_access_bad_grade72 (hπ : PermGood π 18)
    (m₀ : Finset (@Joint.Coord p.params) × M)
    (i : SpongePort) {A : QReg} (E : QReg) (e : A ≃ spongeIn KeccakRate KeccakCapacity i × E)
    (ρ : SubState (A × Store p M)) (d : Multiset (@Security.ForsPrice.View p.params))
    (n : ℕ)
    (hg : letI := p.params;
      QuerySupportedOn (fun a ↦ GraphRuntime.Staged.Pruning.grade π (material p P T) y f a.2)
        (Set.Iic (2^72)) ρ.matrix) :
    letI := p.params;
    predicted (A := QReg.of (spongeIn KeccakRate KeccakCapacity i × E))
        (fun d' ↦ bad (M := M) π p P T y f t j d') d n (accessed m₀ i E e ρ) ^ (2⁻¹ : ℝ) ≤
      predicted (fun d' ↦ bad (M := M) π p P T y f t j d') d n ρ ^ (2⁻¹ : ℝ) +
        (forecast (fun d' ↦ 6 * Event.qrpmRate (2^79 + (2^79 - 1)) d') d n * wt ρ) ^ (2⁻¹ : ℝ) :=
  predicted_access_bad_grade hπ m₀ i E e ρ d n (by norm_num) hg

end access

/-! ## The initial state -/

/-- **Initially not bad**: for a separated skeleton and a digest parameter apart from the
structural addresses, databases supported on the static registry are outside the event, for every
disclosure `d`, actual hardwire `W` and memory `m`. -/
theorem initial_not_bad
    (hg : letI := p.params; Skeleton.Separated (SkeletonMixed.xIn (material p P T) y)
      SkeletonMixed.prevIn π (SkeletonMixed.aIn (material p P T) y π f t.2.1)
      (SkeletonMixed.capIn (material p P T) y π f t.2.1 t.2.2))
    (hP : letI := p.params; MixedTarget.ParamApart (material p P T).P) {D : DbReg X Z}
    (h1 : letI := p.params; ∀ z, (D.1 z).isSome →
      z ∈ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2)
    (h2 : letI := p.params; ∀ x, (D.2.1 x).isSome → x ∈ SkeletonMixed.trialRates (material p P T) y)
    (h3 : letI := p.params; ∀ x, (D.2.2 x).isSome →
      x ∈ SkeletonMixed.trialXis (material p P T) y π t.2.1)
    (W : Hw X Z) (m : Finset (@Joint.Coord p.params) × M)
    (d : Multiset (@Security.ForsPrice.View p.params)) :
    (D, W, m) ∉ bad (M := M) π p P T y f t j d := by
  let _ := p.params
  have hv := SkeletonMixed.hwView_startHw_of_reg (f := f) (H := t.1) h1 h2 h3
  have key {Y : Type} (out : X → Y) (tgt : List X → Option Y)
      (ht : ∀ i, tgt (SkeletonMixed.pathIn (material p P T) y (some i)) = none) :
      union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D ∉
        TargetBad π out tgt :=
    SkeletonMixed.union_not_bad_start t.1 hg hv out tgt ht
  have hmix : ∀ i, MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
      (SkeletonMixed.pathIn (material p P T) y (some i)) = none := by
    rintro (r | q)
    · rw [SkeletonMixed.pathIn_eq_take]
      exact MixedTarget.mixed_take_honTail _ _ _ _ _
    · exact MixedTarget.mixed_trial _ _ _ q.2
  have hcov : ∀ i, Event.covTgt
      (fun _ _ ↦ Event.pairTail (material p P T).P (data p P T y).root (visited p j))
      (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) m
      (SkeletonMixed.pathIn (material p P T) y (some i)) = none := by
    intro i
    have hf : Event.pairTail (material p P T).P (data p P T y).root (visited p j)
        (SkeletonMixed.pathIn (material p P T) y (some i)) = false := by
      rcases i with r | q
      · rw [SkeletonMixed.pathIn_eq_take]
        exact MixedTarget.pairTail_take_honTail _ _ hP _ _
      · exact MixedTarget.pairTail_trial _ _ _ _
    simp only [Event.covTgt, hf, Bool.false_eq_true, ↓reduceIte]
  rintro (⟨-, hb⟩ | ⟨-, hb⟩)
  · exact key _ _ hmix hb
  · exact key _ _ hcov hb

end leanSphincs.QuantumGame.Qrpm.Book

end
