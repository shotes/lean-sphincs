module

public import Proof.Qrpm.Assembly.SkeletonMixed
public import Proof.Qrpm.Assembly.JointCoords

@[expose] public section

/-!
# The initial hardwire of the mixed static skeleton (QRPM)

The initial hardwire `startHw` is the frozen structural rows over the static trial rows: `T` at the
trial rates, `T'` at the trial middle rates and `H` at the trial caps (`static`). Its `k, k'`
cells are the rows of the skeleton `SkeletonMixed` (`rows_start`), with canonical paths `pathIn`:
prefixes of the honest tails (`pathIn_eq_take`) and trial singletons. Hence, for a separated
skeleton, it is good (`good_start`), it reaches only canonical paths (`reaches_start`) and it is
not target-bad for a target vanishing on them (`not_bad_start`), also below databases supported on
its cells (`union_not_bad_start`, `hwView_eq_self`). It has at most `R + #trials ≤ 2^80` cells
per function (`dbGrade_start_le`, `dbGrade_start_profile`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.SkeletonMixed

open leanSphincs.QuantumBridge leanSphincs.Security leanSphincs.Security.GraphView Concrete
  Paths FixedTrial leanSphincs.Quantum.Selection GraphTarget
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.QuantumGame.Qrom.Assembly.Commit
open GraphRuntime.Staged.Joint (frozen_k_witness frozen_k'_witness frozen_h_isSome)

/-! ## Generic facts on the hardwired view -/

theorem size_le_of {A Y : Type} [Fintype A] {D : Database A Y} {S : Finset A}
    (h : ∀ a, (D a).isSome → a ∈ S) : D.size ≤ #S :=
  card_le_card fun a ha ↦ h a (mem_filter.1 ha).2

theorem isSome_or {α : Type} {o o' : Option α} (h : (o.or o').isSome) :
    o.isSome ∨ o'.isSome := by
  cases o <;> simp_all

/-- Databases supported on the hardwired cells add nothing to the view. -/
theorem hwView_eq_self {W D : DbReg X Z} (h1 : ∀ z, (D.1 z).isSome → (W.1 z).isSome)
    (h2 : ∀ x, (D.2.1 x).isSome → (W.2.1 x).isSome)
    (h3 : ∀ x, (D.2.2 x).isSome → (W.2.2 x).isSome) : hwView W D = W := by
  have key {α β : Type} (w d : α → Option β) (h : ∀ a, (d a).isSome → (w a).isSome) :
      (fun a ↦ (w a).or (d a)) = w := by
    funext a
    cases hw : w a with
    | some _ => rfl
    | none =>
      cases hd : d a with
      | none => rfl
      | some _ => have := h a (by rw [hd]; rfl); rw [hw] at this; cases this
  exact Prod.ext (key _ _ h1) (Prod.ext (key _ _ h2) (key _ _ h3))

section scheme

variable [Params] (M : Mat) (y : Round → X)

/-! ## The static trial rows -/

/-- The trial rates: the `k` cells of the trials. -/
noncomputable def trialRates : Finset X :=
  trials.image fun q ↦ trialRate M.P (GraphView.publicData (lab M y)) q.1 q.2

/-- The trial middle rates: the `k'` cells of the trials. -/
noncomputable def trialXis (π : Equiv.Perm (X × Z)) (T : X → Z) : Finset X :=
  trials.image fun q ↦ trialXi M.P (GraphView.publicData (lab M y)) π T q.1 q.2

/-- The trial caps: the `h` cells of the trials. -/
noncomputable def trialCaps (π : Equiv.Perm (X × Z)) (T T' : X → Z) : Finset Z :=
  trials.image fun q ↦ trialCap M.P (GraphView.publicData (lab M y)) π T T' q.1 q.2

/-- **The static rows**: `T, T', H` restricted to the trial registry. -/
noncomputable def static (π : Equiv.Perm (X × Z)) (T T' : X → Z) (H : Z → X) : Hw X Z :=
  (fun z ↦ if z ∈ trialCaps M y π T T' then some (H z) else none,
    fun x ↦ if x ∈ trialRates M y then some (T x) else none,
    fun x ↦ if x ∈ trialXis M y π T then some (T' x) else none)

/-- **The initial hardwire**: the frozen structural rows over the static trial rows. -/
noncomputable def startHw (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z) (H : Z → X) :
    Hw X Z :=
  hwView (frozen M π y f) (static M y π T T' H)

/-! ## Canonical paths -/

/-- The canonical path of a row: the honest prefix of a round, the singleton of a trial. -/
def pathIn : Option Idx → List X
  | none => []
  | some (.inl r) => (List.range (r.1.2.val + 1)).map (xpAt M y r.1.1)
  | some (.inr q) => [xIn M y (.inr q)]

theorem prevIn_zero {r : Round} (h : r.1.2.val = 0) : prevIn (.inl r) = none := by
  simp [prevIn, h]

theorem prevIn_succ {r : Round} (h : r.1.2.val ≠ 0) :
    prevIn (.inl r) = some (.inl (prevR r h)) := by
  simp [prevIn, h]

theorem pathIn_eq_take (r : Round) :
    pathIn M y (some (.inl r)) = (honTail M y r.1.1).take (r.1.2.val + 1) := by
  have h : r.1.2.val + 1 ≤ nBlk r.1.1 := r.2
  simp only [pathIn, honTail, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem pathIn_snoc (i : Idx) : pathIn M y (some i) = pathIn M y (prevIn i) ++ [xIn M y i] := by
  rcases i with r | q
  · by_cases h : r.1.2.val = 0
    · rw [prevIn_zero h]
      simp only [pathIn, h, xIn, Sum.elim_inl, xp]
      rfl
    · rw [prevIn_succ h]
      have e : r.1.2.val - 1 + 1 = r.1.2.val := by omega
      simp only [pathIn, prevR, e, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        xIn, Sum.elim_inl, xp]
  · rfl

/-! ## The rows -/

variable (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z) (H : Z → X)

theorem midAt_eq (r : Round) :
    midAt M π y f r = π (xp M y r, (ktable M π (keys f).2 y).tab (keys f).1 r) :=
  Load.mid_entr M π _ _ y r

theorem sub_prev (r : Round) :
    aIn M y π f T (.inl r) - Skeleton.capOf (capIn M y π f T T') (prevIn (.inl r)) =
      f (.inl (xp M y r)) := by
  simp only [aIn, Sum.elim_inl]
  rw [MaskTable.tab_eq]
  have ho : (ktable M π (keys f).2 y).off r ((ktable M π (keys f).2 y).tab (keys f).1) =
      Skeleton.capOf (capIn M y π f T T') (prevIn (.inl r)) := by
    change zpOf M π (keys f).2 y r _ = _
    by_cases h : r.1.2.val = 0
    · rw [prevIn_zero h]
      simp only [zpOf, h, dite_true, Skeleton.capOf]
    · rw [prevIn_succ h]
      simp only [zpOf, h, dite_false, Skeleton.capOf, capIn, Sum.elim_inl, capAt, midAt_eq]
      rfl
  rw [ho, add_sub_cancel_left]
  rfl

/-- **The rows of the initial hardwire are skeleton rows.** -/
theorem rows_start : Skeleton.Rows (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')
    (startHw M y π f T T' H).toDbs where
  k u v h := by
    change ((frozen M π y f).2.1 u).or ((static M y π T T' H).2.1 u) = some v at h
    cases hf : (frozen M π y f).2.1 u with
    | some w =>
      rw [hf, Option.some_or] at h
      cases h
      obtain ⟨r, rfl, rfl⟩ := frozen_k_witness M π y f hf
      exact ⟨.inl r, rfl, (sub_prev M y π f T T' r).symm⟩
    | none =>
      rw [hf, Option.none_or] at h
      simp only [static] at h
      split_ifs at h with hm
      cases h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
      refine ⟨.inr ⟨q, hq⟩, rfl, ?_⟩
      simp only [aIn, prevIn, Skeleton.capOf, Sum.elim_inr, sub_zero, xIn]
  k' u v h := by
    change ((frozen M π y f).2.2 u).or ((static M y π T T' H).2.2 u) = some v at h
    cases hf : (frozen M π y f).2.2 u with
    | some w =>
      rw [hf, Option.some_or] at h
      cases h
      obtain ⟨r, rfl, rfl⟩ := frozen_k'_witness M π y f hf
      refine ⟨.inl r, ?_, ?_⟩
      · simp only [xIn, aIn, Sum.elim_inl, ← midAt_eq]
      · simp only [xIn, aIn, capIn, Sum.elim_inl, ← midAt_eq, capAt, add_sub_cancel_left]
    | none =>
      rw [hf, Option.none_or] at h
      simp only [static] at h
      split_ifs at h with hm
      cases h
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hm
      refine ⟨.inr ⟨q, hq⟩, ?_, ?_⟩
      · simp only [xIn, aIn, Sum.elim_inr, trialXi_eq]
      · simp only [xIn, aIn, capIn, Sum.elim_inr, trialCap_eq, add_sub_cancel_left]

/-! ## The size -/

/-- **At most `R + #trials` cells per function.** -/
theorem dbGrade_start_le :
    dbGrade (startHw M y π f T T' H) ≤ Fintype.card Round + #(trials : Finset (OtsKey × ℕ)) := by
  have hR {α : Type} [DecidableEq α] (g : Round → α) : #(univ.image g) ≤ Fintype.card Round :=
    card_image_le.trans card_univ.le
  have hs {α α' : Type} [DecidableEq α] {S : Finset α} {v : α → α'} {a : α}
      (h : (if a ∈ S then some (v a) else none : Option α').isSome) : a ∈ S := by
    split_ifs at h with hm
    · exact hm
    · cases h
  refine max_le ?_ (max_le ?_ ?_)
  · refine (size_le_of (S := univ.image (capAt M π y f) ∪ trialCaps M y π T T')
      fun z hz ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or (o := (frozen M π y f).1 z) (o' := (static M y π T T' H).1 z) hz with h | h
    · obtain ⟨r, hr⟩ := (frozen_h_isSome M π y f z).1 h
      exact mem_union_left _ (mem_image.2 ⟨r, mem_univ _, hr⟩)
    · exact mem_union_right _ (hs h)
  · refine (size_le_of (S := univ.image (xp M y) ∪ trialRates M y)
      fun x hx ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or (o := (frozen M π y f).2.1 x) (o' := (static M y π T T' H).2.1 x) hx
      with h | h
    · obtain ⟨r, hr⟩ := (GraphRuntime.Staged.Joint.frozen_k_isSome M π y f x).1 h
      exact mem_union_left _ (mem_image.2 ⟨r, mem_univ _, hr⟩)
    · exact mem_union_right _ (hs h)
  · refine (size_le_of (S := univ.image (fun r ↦ (midAt M π y f r).1) ∪ trialXis M y π T)
      fun x hx ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or (o := (frozen M π y f).2.2 x) (o' := (static M y π T T' H).2.2 x) hx
      with h | h
    · obtain ⟨r, hr⟩ := (GraphRuntime.Staged.Joint.frozen_k'_isSome M π y f x).1 h
      exact mem_union_left _ (mem_image.2 ⟨r, mem_univ _, hr⟩)
    · exact mem_union_right _ (hs h)

/-! ## Goodness and canonical reach -/

variable {M y π f T T'}

theorem good_start
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')) :
    _root_.Quantum.Sponge.Good π (startHw M y π f T T' H).toDbs :=
  Skeleton.good (path := pathIn M y) rfl (pathIn_snoc M y) hg (rows_start M y π f T T' H)

theorem reaches_start
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))
    {Y : Type} {out : X → Y} {t : List X} {v : Y}
    (h : Reaches π (startHw M y π f T T' H).toDbs out t v) : ∃ i, t = pathIn M y (some i) :=
  Skeleton.reaches rfl (pathIn_snoc M y) hg (rows_start M y π f T T' H) h

theorem not_bad_start
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))
    {Y : Type} (out : X → Y) (tgt : List X → Option Y)
    (ht : ∀ i, tgt (pathIn M y (some i)) = none) :
    (startHw M y π f T T' H).toDbs ∉ TargetBad π out tgt :=
  Skeleton.not_bad rfl (pathIn_snoc M y) hg (rows_start M y π f T T' H) tgt ht

/-- **The frozen rows are off the trial registry**: for `¬KHit` and a separated skeleton, no
trial cell is a frozen cell (the shape of `DeployTrial.OffW (trialCaps, trialRates, trialXis)`). -/
theorem frozen_off_static (hK : ¬KHit M y M.P (GraphView.publicData (lab M y)))
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')) :
    (∀ z ∈ trialCaps M y π T T', (frozen M π y f).1 z = none) ∧
      (∀ x ∈ trialRates M y, (frozen M π y f).2.1 x = none) ∧
      ∀ x ∈ trialXis M y π T, (frozen M π y f).2.2 x = none := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases h : (frozen M π y f).1 z with
    | none => rfl
    | some _ =>
      obtain ⟨r, rfl⟩ := (frozen_h_isSome M π y f _).1 (by rw [h]; rfl)
      obtain ⟨q, hq, e⟩ := mem_image.1 hz
      have := hg.capacity (a₁ := some (.inl r)) (a₂ := some (.inr ⟨q, hq⟩)) e.symm
      cases this
  · cases h : (frozen M π y f).2.1 x with
    | none => rfl
    | some _ =>
      obtain ⟨r, hr⟩ := (GraphRuntime.Staged.Joint.frozen_k_isSome M π y f x).1 (by rw [h]; rfl)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      exact (hK ⟨q, hq, r, hr⟩).elim
  · cases h : (frozen M π y f).2.2 x with
    | none => rfl
    | some _ =>
      obtain ⟨r, hr⟩ := (GraphRuntime.Staged.Joint.frozen_k'_isSome M π y f x).1 (by rw [h]; rfl)
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
      have e : (Skeleton.cross (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')
          (.inl r, prevIn (.inl r))).1 =
          (Skeleton.cross (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')
          (.inr ⟨q, hq⟩, prevIn (.inr ⟨q, hq⟩))).1 := by
        rw [Skeleton.cross_edge, Skeleton.cross_edge]
        change (π (xp M y r, (ktable M π (keys f).2 y).tab (keys f).1 r)).1 =
          (π (trialRate M.P (GraphView.publicData (lab M y)) q.1 q.2,
            T (trialRate M.P (GraphView.publicData (lab M y)) q.1 q.2))).1
        rw [← midAt_eq, hr, trialXi_eq]
      have := congrArg Prod.fst (hg.middle e)
      cases this

/-- **Initially not bad**, below databases adding nothing to the view (`hwView_eq_self`). -/
theorem union_not_bad_start
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T'))
    {D : DbReg X Z} (hD : hwView (startHw M y π f T T' H) D = startHw M y π f T T' H)
    {Y : Type} (out : X → Y) (tgt : List X → Option Y)
    (ht : ∀ i, tgt (pathIn M y (some i)) = none) :
    union (startHw M y π f T T' H) D ∉ TargetBad π out tgt := by
  rw [union, hD]
  exact not_bad_start H hg out tgt ht

/-- **Frozen and static cells never overlap** (for `hwView` compatibility). -/
theorem frozen_static_compat (hK : ¬KHit M y M.P (GraphView.publicData (lab M y)))
    (hg : Skeleton.Separated (xIn M y) prevIn π (aIn M y π f T) (capIn M y π f T T')) :
    (∀ z, (frozen M π y f).1 z = none ∨ (static M y π T T' H).1 z = none) ∧
      (∀ x, (frozen M π y f).2.1 x = none ∨ (static M y π T T' H).2.1 x = none) ∧
      ∀ x, (frozen M π y f).2.2 x = none ∨ (static M y π T T' H).2.2 x = none := by
  obtain ⟨h1, h2, h3⟩ := frozen_off_static hK hg
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp only [static] <;> split_ifs with hm
  · exact .inl (h1 z hm)
  · exact .inr rfl
  · exact .inl (h2 x hm)
  · exact .inr rfl
  · exact .inl (h3 x hm)
  · exact .inr rfl

end scheme

/-- **Per profile**: at most `2^80` cells per function. -/
theorem dbGrade_start_profile (p : Spec.Profile) :
    letI := p.params
    ∀ (M : Mat) (y : Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z)
      (H : Z → X), dbGrade (startHw M y π f T T' H) ≤ 2 ^ 80 :=
  letI := p.params
  fun M y π f T T' H ↦ by
    have h1 := dbGrade_start_le M y π f T T' H
    have h2 := card_trials_le (keyBound_profile_le p)
    have h3 := Load.round_count p
    omega

/-- **Per profile**: at most `2^79` cells per function. -/
theorem dbGrade_start_profile79 (p : Spec.Profile) :
    letI := p.params
    ∀ (M : Mat) (y : Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z)
      (H : Z → X), dbGrade (startHw M y π f T T' H) ≤ 2 ^ 79 :=
  letI := p.params
  fun M y π f T T' H ↦ by
    have h1 := dbGrade_start_le M y π f T T' H
    have h2 := card_trials_le (keyBound_profile_le p)
    have h3 := Load.round_count p
    omega

end leanSphincs.QuantumGame.Qrpm.SkeletonMixed

end
