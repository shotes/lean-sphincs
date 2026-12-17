module

public import Proof.Qrpm.Multi.SkeletonHits
public import Proof.Qrpm.Multi.Registry
public import Proof.Quantum.Stopped.CoupleFresh

@[expose] public section

/-!
# The initial hardwire of the joint static skeleton (multi-user QRPM)

The initial hardwire `startHwJ` is the frozen structural rows of **all** users (`frozenJ`) over
the static rows of the **global** trial registry (`gStatic`): the shared background `T` at the
trial rates of every user, `T'` at their middle rates and `H` at their caps. One triple, one
registry. Its `k, k'` cells are rows of the joint skeleton (`rows_startJ`), whose canonical paths
are `pathF`: honest structural prefixes of one user and trial singletons. Hence on `Separated`
it is good (`good_startJ`), reaches only canonical paths (`reaches_startJ`) and is not target-bad
for a target vanishing on them (`not_bad_startJ`), also below databases adding nothing to its
view (`union_not_bad_startJ`). On `¬KHitJ` and `Separated` its frozen and static cells never
overlap (`frozen_off_staticJ`, `frozen_static_compatJ`). It has at most `R + N` cells per
function (`dbGrade_startJ_le`), `≤ 2^105` for `n ≤ 2^40` (`dbGrade_startJ_profile`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security
  leanSphincs.Security.GraphView leanSphincs.Quantum.Selection Paths FixedTrial SkeletonMixed Finset
  Stopped
open _root_.Quantum _root_.Quantum.Sponge
open leanSphincs.Concrete (OtsKey)

/-! ## The present cells of the joint frozen hardware -/

section frozen

variable [Params] {n : ℕ} (M : Fin n → Mat) (π : Equiv.Perm (X × Z)) (y : Fin n → Round → X)
  (f : JointKey)

theorem stored_rowsJ_isSome (t : X ⊕ X) :
    (stored (rowsJ M π y f) t).isSome ↔ t ∈ portsJ M π y f := by
  rw [stored, Couple.lookup_isSome_iff, Couple.mem_scanCells]
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact hqt ▸ hu
  · exact fun ht ↦ ⟨(t, f t), List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩

theorem stored_rowsJ_of_mem {t : X ⊕ X} (ht : t ∈ portsJ M π y f) :
    stored (rowsJ M π y f) t = some (f t) :=
  Couple.lookup_of_fits (expose_graph _ f) (Couple.mem_scanCells.mpr ⟨(t, f t),
    List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩)

theorem inl_mem_portsJ (x : X) : Sum.inl x ∈ portsJ M π y f ↔ ∃ u, xpJ M y u = x := by
  simp [portsJ]

theorem inr_mem_portsJ (x : X) :
    Sum.inr x ∈ portsJ M π y f ↔ ∃ u, (midJ M π y f u).1 = x := by
  simp [portsJ]

/-- A present `H` cell of `frozenJ` is the capacity of a round of some user. -/
theorem frozenJ_h_isSome (z : Z) :
    ((frozenJ M π y f).1 z).isSome ↔ ∃ u, capJ M π y f u = z := by
  unfold frozenJ installed
  dsimp only
  split <;> rename_i h <;> simp [h]

theorem frozenJ_k_isSome (x : X) :
    ((frozenJ M π y f).2.1 x).isSome ↔ ∃ u, xpJ M y u = x :=
  (stored_rowsJ_isSome M π y f _).trans (inl_mem_portsJ M π y f x)

theorem frozenJ_k'_isSome (x : X) :
    ((frozenJ M π y f).2.2 x).isSome ↔ ∃ u, (midJ M π y f u).1 = x :=
  (stored_rowsJ_isSome M π y f _).trans (inr_mem_portsJ M π y f x)

theorem frozenJ_k_witness {x : X} {v : Z} (h : (frozenJ M π y f).2.1 x = some v) :
    ∃ u, xpJ M y u = x ∧ v = f (.inl x) := by
  obtain ⟨u, hu⟩ := (frozenJ_k_isSome M π y f x).mp (by rw [h]; rfl)
  refine ⟨u, hu, Option.some.inj (h.symm.trans ?_)⟩
  exact stored_rowsJ_of_mem M π y f ((inl_mem_portsJ M π y f x).mpr ⟨u, hu⟩)

theorem frozenJ_k'_witness {x : X} {v : Z} (h : (frozenJ M π y f).2.2 x = some v) :
    ∃ u, (midJ M π y f u).1 = x ∧ v = f (.inr x) := by
  obtain ⟨u, hu⟩ := (frozenJ_k'_isSome M π y f x).mp (by rw [h]; rfl)
  refine ⟨u, hu, Option.some.inj (h.symm.trans ?_)⟩
  exact stored_rowsJ_of_mem M π y f ((inr_mem_portsJ M π y f x).mpr ⟨u, hu⟩)

end frozen

/-! ## The global trial registry -/

section scheme

variable [Params] {n : ℕ} (M : Fin n → Mat) (y : Fin n → Round → X)

/-- **The initial hardwire of the whole forest**: the frozen structural rows of all users over the
static rows of the global registry. -/
noncomputable def startHwJ (π : Equiv.Perm (X × Z)) (f : JointKey) (t : SpongeKeys X Z) : Hw X Z :=
  hwView (frozenJ M π y f) (gStatic M y π t)

/-! ## The rows -/

variable (π : Equiv.Perm (X × Z)) (f : JointKey) (T T' : X → Z) (H : Z → X)

theorem capOf_prevF (u : Fin n × Idx) :
    Skeleton.capOf (capF M y π f T T') (prevF u) =
      Skeleton.capOf (capIn (M u.1) (y u.1) π f T T') (prevIn u.2) := by
  unfold prevF
  cases prevIn u.2 <;> rfl

theorem sub_prevJ (j : Fin n) (r : Round) :
    aF M y π f T (j, .inl r) - Skeleton.capOf (capF M y π f T T') (prevF (j, .inl r)) =
      f (.inl (xpJ M y (j, r))) := by
  rw [capOf_prevF]
  simp only [aF, aIn, Sum.elim_inl]
  rw [MaskTable.tab_eq]
  have ho : (ktable (M j) π (keys f).2 (y j)).off r ((ktable (M j) π (keys f).2 (y j)).tab (keys f).1) =
      Skeleton.capOf (capIn (M j) (y j) π f T T') (prevIn (.inl r)) := by
    change zpOf (M j) π (keys f).2 (y j) r _ = _
    by_cases h : r.1.2.val = 0
    · simp only [zpOf, h, dite_true, prevIn, Skeleton.capOf]
    · simp only [zpOf, h, dite_false, prevIn, Skeleton.capOf, capIn, Sum.elim_inl, capAt,
        midAt_eq π f (M j) (y j)]
      rfl
  rw [ho, add_sub_cancel_left]
  rfl

theorem mid_struct (j : Fin n) (r : Round) :
    π (xF M y (j, .inl r), aF M y π f T (j, .inl r)) = midJ M π y f (j, r) := by
  rw [midJ, midAt_eq]
  rfl

/-- **The rows of the joint initial hardwire are rows of the joint skeleton.** -/
theorem rows_startJ : Skeleton.Rows (xF M y) prevF π (aF M y π f T) (capF M y π f T T')
    (startHwJ M y π f (H, T, T')).toDbs where
  k u v h := by
    change ((frozenJ M π y f).2.1 u).or ((gStatic M y π (H, T, T')).2.1 u) = some v at h
    cases hf : (frozenJ M π y f).2.1 u with
    | some w =>
      rw [hf, Option.some_or] at h
      cases h
      obtain ⟨⟨j, r⟩, rfl, rfl⟩ := frozenJ_k_witness M π y f hf
      exact ⟨(j, .inl r), rfl, (sub_prevJ M y π f T T' j r).symm⟩
    | none =>
      rw [hf, Option.none_or] at h
      simp only [gStatic] at h
      split_ifs at h with hm
      cases h
      obtain ⟨⟨i, q⟩, hq, rfl⟩ := mem_image.1 hm
      refine ⟨(i, .inr ⟨q, mem_gTrials.1 hq⟩), rfl, ?_⟩
      simp only [aF, aIn, prevF, prevIn, Option.map_none, Skeleton.capOf, Sum.elim_inr, sub_zero,
        xIn]
      rfl
  k' u v h := by
    change ((frozenJ M π y f).2.2 u).or ((gStatic M y π (H, T, T')).2.2 u) = some v at h
    cases hf : (frozenJ M π y f).2.2 u with
    | some w =>
      rw [hf, Option.some_or] at h
      cases h
      obtain ⟨⟨j, r⟩, rfl, rfl⟩ := frozenJ_k'_witness M π y f hf
      refine ⟨(j, .inl r), by rw [mid_struct], ?_⟩
      rw [mid_struct]
      change _ = (midJ M π y f (j, r)).2 + f (.inr (midJ M π y f (j, r)).1) - _
      rw [add_sub_cancel_left]
    | none =>
      rw [hf, Option.none_or] at h
      simp only [gStatic] at h
      split_ifs at h with hm
      cases h
      obtain ⟨⟨i, q⟩, hq, rfl⟩ := mem_image.1 hm
      refine ⟨(i, .inr ⟨q, mem_gTrials.1 hq⟩), ?_, ?_⟩
      · simp only [gXi]
        rw [trialXi_eq]
        rfl
      · change _ = trialCap (M i).P (dataJ M y i) π T T' q.1 q.2 - _
        simp only [gXi]
        rw [trialCap_eq, trialXi_eq]
        exact (add_sub_cancel_left _ _).symm

/-! ## The size -/

theorem size_le_of' {A Y : Type} [Fintype A] {D : Database A Y} {S : Finset A}
    (h : ∀ a, (D a).isSome → a ∈ S) : D.size ≤ #S :=
  card_le_card fun a ha ↦ h a (mem_filter.1 ha).2

theorem isSome_or' {α : Type} {o o' : Option α} (h : (o.or o').isSome) :
    o.isSome ∨ o'.isSome := by
  cases o <;> simp_all

/-- **At most `R + N` cells per function.** -/
theorem dbGrade_startJ_le :
    dbGrade (startHwJ M y π f (H, T, T')) ≤ Fintype.card (Fin n × Round) + n * #trials := by
  rw [← card_gTrials]
  have hR {α : Type} [DecidableEq α] (g : Fin n × Round → α) :
      #(univ.image g) ≤ Fintype.card (Fin n × Round) :=
    card_image_le.trans card_univ.le
  have hs {α α' : Type} [DecidableEq α] {S : Finset α} {v : α → α'} {a : α}
      (h : (if a ∈ S then some (v a) else none : Option α').isSome) : a ∈ S := by
    split_ifs at h with hm
    · exact hm
    · cases h
  refine max_le ?_ (max_le ?_ ?_)
  · refine (size_le_of' (S := univ.image (capJ M π y f) ∪ gCaps M y π T T')
      fun z hz ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or' (o := (frozenJ M π y f).1 z) (o' := (gStatic M y π (H, T, T')).1 z) hz with h | h
    · obtain ⟨u, hu⟩ := (frozenJ_h_isSome M π y f z).1 h
      exact mem_union_left _ (mem_image.2 ⟨u, mem_univ _, hu⟩)
    · exact mem_union_right _ (hs h)
  · refine (size_le_of' (S := univ.image (xpJ M y) ∪ gRates M y)
      fun x hx ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or' (o := (frozenJ M π y f).2.1 x) (o' := (gStatic M y π (H, T, T')).2.1 x) hx
      with h | h
    · obtain ⟨u, hu⟩ := (frozenJ_k_isSome M π y f x).1 h
      exact mem_union_left _ (mem_image.2 ⟨u, mem_univ _, hu⟩)
    · exact mem_union_right _ (hs h)
  · refine (size_le_of' (S := univ.image (fun u ↦ (midJ M π y f u).1) ∪ gXis M y π T)
      fun x hx ↦ ?_).trans ((card_union_le _ _).trans (add_le_add (hR _) card_image_le))
    rcases isSome_or' (o := (frozenJ M π y f).2.2 x) (o' := (gStatic M y π (H, T, T')).2.2 x) hx
      with h | h
    · obtain ⟨u, hu⟩ := (frozenJ_k'_isSome M π y f x).1 h
      exact mem_union_left _ (mem_image.2 ⟨u, mem_univ _, hu⟩)
    · exact mem_union_right _ (hs h)

/-! ## Goodness and canonical reach -/

variable {M y π f T T'}

theorem good_startJ
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T')) :
    _root_.Quantum.Sponge.Good π (startHwJ M y π f (H, T, T')).toDbs :=
  goodF hg (rows_startJ M y π f T T' H)

theorem reaches_startJ
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T'))
    {Y : Type} {out : X → Y} {t : List X} {v : Y}
    (h : Reaches π (startHwJ M y π f (H, T, T')).toDbs out t v) : ∃ u, t = pathF M y (some u) :=
  Skeleton.reaches rfl (pathF_some M y) hg (rows_startJ M y π f T T' H) h

theorem not_bad_startJ
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T'))
    {Y : Type} (out : X → Y) (tgt : List X → Option Y)
    (ht : ∀ u, tgt (pathF M y (some u)) = none) :
    (startHwJ M y π f (H, T, T')).toDbs ∉ TargetBad π out tgt :=
  Skeleton.not_bad rfl (pathF_some M y) hg (rows_startJ M y π f T T' H) tgt ht

/-- Databases supported on the registry cells add nothing to the view of the initial hardwire. -/
theorem hwView_startJ_of_sub {D : DbReg X Z}
    (h1 : ∀ z, (D.1 z).isSome → z ∈ gCaps M y π T T')
    (h2 : ∀ x, (D.2.1 x).isSome → x ∈ gRates M y)
    (h3 : ∀ x, (D.2.2 x).isSome → x ∈ gXis M y π T) :
    hwView (startHwJ M y π f (H, T, T')) D = startHwJ M y π f (H, T, T') := by
  have key {α β : Type} (w d : α → Option β) (h : ∀ a, (d a).isSome → (w a).isSome) :
      (fun a ↦ (w a).or (d a)) = w := by
    funext a
    cases hw : w a with
    | some _ => rfl
    | none =>
      cases hd : d a with
      | none => rfl
      | some _ => have := h a (by rw [hd]; rfl); rw [hw] at this; cases this
  have orr {α : Type} {o o' : Option α} (h : o'.isSome) : (o.or o').isSome := by
    cases o <;> simp_all
  refine Prod.ext (key _ _ fun z hz ↦ orr ?_) (Prod.ext (key _ _ fun x hx ↦ orr ?_)
    (key _ _ fun x hx ↦ orr ?_))
  · simp [gStatic, h1 z hz]
  · simp [gStatic, h2 x hx]
  · simp [gStatic, h3 x hx]

/-- **Initially not bad**, below databases adding nothing to the view. -/
theorem union_not_bad_startJ
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T'))
    {D : DbReg X Z} (hD : hwView (startHwJ M y π f (H, T, T')) D = startHwJ M y π f (H, T, T'))
    {Y : Type} (out : X → Y) (tgt : List X → Option Y)
    (ht : ∀ u, tgt (pathF M y (some u)) = none) :
    union (startHwJ M y π f (H, T, T')) D ∉ TargetBad π out tgt := by
  rw [union, hD]
  exact not_bad_startJ H hg out tgt ht

/-- **The frozen rows of all users are off the global trial registry.** -/
theorem frozen_off_staticJ (hK : ¬KHitJ M y)
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T')) :
    (∀ z ∈ gCaps M y π T T', (frozenJ M π y f).1 z = none) ∧
      (∀ x ∈ gRates M y, (frozenJ M π y f).2.1 x = none) ∧
      ∀ x ∈ gXis M y π T, (frozenJ M π y f).2.2 x = none := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · cases h : (frozenJ M π y f).1 z with
    | none => rfl
    | some _ =>
      obtain ⟨⟨j, r⟩, rfl⟩ := (frozenJ_h_isSome M π y f _).1 (by rw [h]; rfl)
      obtain ⟨⟨i, q⟩, hq, e⟩ := mem_image.1 hz
      have := hg.capacity (a₁ := some (j, .inl r))
        (a₂ := some (i, .inr ⟨q, mem_gTrials.1 hq⟩)) e.symm
      simp at this
  · cases h : (frozenJ M π y f).2.1 x with
    | none => rfl
    | some _ =>
      obtain ⟨u, hu⟩ := (frozenJ_k_isSome M π y f x).1 (by rw [h]; rfl)
      obtain ⟨iq, hq, rfl⟩ := mem_image.1 hx
      exact (hK ⟨iq, hq, u, hu⟩).elim
  · cases h : (frozenJ M π y f).2.2 x with
    | none => rfl
    | some _ =>
      obtain ⟨⟨j, r⟩, hr⟩ := (frozenJ_k'_isSome M π y f x).1 (by rw [h]; rfl)
      obtain ⟨⟨i, q⟩, hq, rfl⟩ := mem_image.1 hx
      have e := hg.middle ((congrArg Prod.fst (cross_struct M y π f T T' j r)).trans
        (hr.trans (cross_trial M y π f T T' i ⟨q, mem_gTrials.1 hq⟩).symm))
      simp at e

/-- **Frozen and static cells never overlap** (for `hwView` compatibility). -/
theorem frozen_static_compatJ (hK : ¬KHitJ M y)
    (hg : Skeleton.Separated (xF M y) prevF π (aF M y π f T) (capF M y π f T T')) :
    (∀ z, (frozenJ M π y f).1 z = none ∨ (gStatic M y π (H, T, T')).1 z = none) ∧
      (∀ x, (frozenJ M π y f).2.1 x = none ∨ (gStatic M y π (H, T, T')).2.1 x = none) ∧
      ∀ x, (frozenJ M π y f).2.2 x = none ∨ (gStatic M y π (H, T, T')).2.2 x = none := by
  obtain ⟨h1, h2, h3⟩ := frozen_off_staticJ hK hg
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp only [gStatic] <;> split_ifs with hm
  · exact .inl (h1 z hm)
  · exact .inr rfl
  · exact .inl (h2 x hm)
  · exact .inr rfl
  · exact .inl (h3 x hm)
  · exact .inr rfl

end scheme

/-- **Per profile**: at most `2^105` cells per function for `n ≤ 2^40` users
(`R ≤ 2^104`, `N ≤ 2^90`). -/
theorem dbGrade_startJ_profile (p : Spec.Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    letI := p.params
    ∀ (M : Fin n → Mat) (y : Fin n → Round → X) (π : Equiv.Perm (X × Z)) (f : JointKey)
      (T T' : X → Z) (H : Z → X), dbGrade (startHwJ M y π f (H, T, T')) ≤ 2 ^ 105 :=
  letI := p.params
  fun M y π f T T' H ↦ by
    have h1 := dbGrade_startJ_le M y π f T T' H
    have h2 := card_rows_le_pow p hn
    have h3 : n * #(trials : Finset (OtsKey × ℕ)) ≤ 2 ^ 90 :=
      (Nat.mul_le_mul hn (card_trials_le p)).trans_eq (by norm_num)
    omega

end leanSphincs.QuantumGame.Multi.Qrpm
