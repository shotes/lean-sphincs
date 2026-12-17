module

public import Proof.Qrpm.Assembly.GraphTarget

@[expose] public section

/-!
# The surrogate coordinate loss of runtime 1

`GraphTarget.frozenHit_cases` splits a hit at the address of `s` into the QRPM event and the case
where the hit is the honest canonical input and the coordinate of `s`'s last round meets the 160 bits
of `s`'s label. At an internal position that case is the honest computation. At a **boundary
address** of the top tree (`PrunedGraph.boundary`, the surrogate targets) the label is the announced
surrogate, fixed by the private material and independent of the coordinates `y`
(`boundary_inactive`, `GraphLabels.material_inactive`), so the case is the coordinate event
`SurrogateHit`. Inactive positions off the boundary carry label `0` and are no target of the
verifier; they are not counted.

* `avg_coord_hit`: for a fixed external label, one coordinate meets its 160 bits with probability
  exactly `2^-160` over uniform `y`.
* `card_boundary_le`: the boundary addresses inject into the levels
  `keptHeight topLayer ≤ ℓ < maxLayerHeight` (a leaf at level `0`, a node at level `level + 1`).
* `avg_surrogateHit_le`: for the actual material `material p P T` and the key's surrogates
  `Qrom.Graph.surT`, the loss is at most `(maxLayerHeight - keptHeight topLayer) · 2^-160`:
  `10 / 2^160` for the standard profile (`avg_surrogateHit_standard`, levels `10 .. 19`) and `0`
  for the automated profile (`avg_surrogateHit_automated`, no boundary).
* `frozenHit_boundary`: in runtime 1, a hit at a boundary address is in `qrpmBad` or is
  `SurrogateHit`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.GraphSurrogate

open Paths Core Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Event GraphTarget _root_.Quantum _root_.Quantum.Sponge

/-! ## One coordinate -/

/-- The average of a function of one coordinate is its average. -/
theorem avg_comp_eval {J W : Type} [Fintype J] [DecidableEq J] [Fintype W] [Nonempty W] (a : J)
    (F : W → ℝ≥0∞) : avg (fun y : J → W ↦ F (y a)) = avg F := by
  let e : (J → W) × W ≃ (J → W) × W :=
    { toFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      invFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have h1 : avg (fun p : (J → W) × W ↦ F (p.1 a)) = avg (fun y : J → W ↦ F (y a)) := by
    rw [avg_prod]
    exact avg_congr fun y ↦ avg_const (T := W) (F (y a))
  rw [← h1, ← avg_equiv e, avg_prod]
  refine (avg_congr fun y ↦ ?_).trans (avg_const _)
  change avg (fun x ↦ F ((Function.update y a x) a)) = _
  simp only [Function.update_self]

theorem inv_card_mul_fiber :
    ((2 ^ 1088 : ℕ) : ℝ≥0∞)⁻¹ * ((2 ^ 928 : ℕ) : ℝ≥0∞) = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 160 * 2 ^ 928 by rw [← pow_add],
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

variable [Params]

/-- **A fixed label is met by one coordinate with probability `2^-160`.** -/
theorem avg_coord_hit (M : Mat) {s : Position} {v : HashOutput} (hv : M.ovr s = some v) :
    avg (fun y : Round → X ↦ flag (truncate160 (y (lastR s)) = tgt160 (lab M y s))) =
      (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have hl : ∀ y, lab M y s = v := fun y ↦ by rw [lab, hv]; rfl
  simp only [hl]
  open scoped Classical in
  rw [avg_comp_eval (lastR s) (fun x ↦ flag (truncate160 x = tgt160 v)), avg_flag_eq_card,
    card_truncate160_fiber, card_keccakRate]
  exact inv_card_mul_fiber

/-! ## The boundary addresses -/

/-- The level of a boundary address: `0` for the leaf, `level + 1` for a node. -/
def bLevel : Position → ℕ
  | .node _ _ level _ => level.val + 1
  | _ => 0

theorem boundary_ne_none {sur : Fin maxLayerHeight → Digest} {s : Position}
    (h : boundary sur s ≠ none) :
    (∃ leaf : LeafIndex, s = .leaf topLayer rootTree leaf ∧ keptHeight topLayer = 0 ∧
        leaf.val = boundaryIndex 0) ∨
      ∃ (level : Fin maxLayerHeight) (index : LeafIndex), s = .node topLayer rootTree level index ∧
        level.val + 1 < maxLayerHeight ∧ keptHeight topLayer ≤ level.val + 1 ∧
          index.val = boundaryIndex (level.val + 1) := by
  cases s with
  | leaf lay tree leaf =>
    simp only [boundary] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl, h0, hl⟩ := hc
      exact .inl ⟨leaf, rfl, h0, hl⟩
    · exact absurd rfl h
  | node lay tree level index =>
    simp only [boundary] at h
    split_ifs at h with h1 hc
    · obtain ⟨rfl, rfl, hk, hi⟩ := hc
      exact .inr ⟨level, index, rfl, h1, hk, hi⟩
    all_goals exact absurd rfl h
  | _ => simp [boundary] at h

/-- **At most `maxLayerHeight - keptHeight topLayer` boundary addresses**, one per level. -/
theorem card_boundary_le (sur : Fin maxLayerHeight → Digest) :
    (Finset.univ.filter fun s : Position ↦ boundary sur s ≠ none).card ≤
      maxLayerHeight - keptHeight topLayer := by
  have h := Finset.card_le_card_of_injOn bLevel
    (s := Finset.univ.filter fun s : Position ↦ boundary sur s ≠ none)
    (t := Finset.Ico (keptHeight topLayer) maxLayerHeight)
    (fun s hs ↦ by
      have hs' := (Finset.mem_filter.1 hs).2
      rw [Finset.mem_coe, Finset.mem_Ico]
      rcases boundary_ne_none hs' with ⟨leaf, rfl, h0, -⟩ | ⟨level, index, rfl, h1, hk, -⟩
      · simp only [bLevel, h0]
        exact ⟨le_rfl, maxLayerHeight_pos⟩
      · exact ⟨hk, h1⟩)
    (fun s hs s' hs' he ↦ by
      have hb := (Finset.mem_filter.1 hs).2
      have hb' := (Finset.mem_filter.1 hs').2
      rcases boundary_ne_none hb with ⟨leaf, rfl, -, hl⟩ | ⟨level, index, rfl, -, -, hi⟩ <;>
        rcases boundary_ne_none hb' with ⟨leaf', rfl, -, hl'⟩ | ⟨level', index', rfl, -, -, hi'⟩
      · rw [Fin.ext (hl.trans hl'.symm)]
      · simp [bLevel] at he
      · simp [bLevel] at he
      · simp only [bLevel, Nat.add_right_cancel_iff] at he
        have e : level = level' := Fin.ext he
        subst e
        rw [Fin.ext (hi.trans hi'.symm)])
  rwa [Nat.card_Ico] at h

/-! ## The loss -/

/-- **The surrogate coordinate event**: at some boundary address, the coordinate of the last round
meets the 160 bits of the label. -/
def SurrogateHit (M : Mat) (sur : Fin maxLayerHeight → Digest) (y : Round → X) : Prop :=
  ∃ s, boundary sur s ≠ none ∧ truncate160 (y (lastR s)) = tgt160 (lab M y s)

/-- **The loss is one `2^-160` per boundary level** when the boundary labels are external. -/
theorem avg_surrogateHit_le_of (M : Mat) (sur : Fin maxLayerHeight → Digest)
    (hM : ∀ s, boundary sur s ≠ none → ∃ v, M.ovr s = some v) :
    avg (fun y : Round → X ↦ flag (SurrogateHit M sur y)) ≤
      ((maxLayerHeight - keptHeight topLayer : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have h := avg_flag_list (Finset.univ.filter fun s : Position ↦ boundary sur s ≠ none).toList
    (fun s y ↦ boundary sur s ≠ none ∧ truncate160 (y (lastR s)) = tgt160 (lab M y s))
    (δ := (2 ^ 160 : ℝ≥0∞)⁻¹) fun s ↦ by
      by_cases hs : boundary sur s ≠ none
      · obtain ⟨v, hv⟩ := hM s hs
        exact (avg_mono fun y ↦ flag_mono fun h ↦ h.2).trans (avg_coord_hit M hv).le
      · exact (avg_le fun y ↦ by rw [flag_false fun h ↦ hs h.1]).trans zero_le
  rw [Finset.length_toList] at h
  refine (avg_mono fun y ↦ flag_mono fun ⟨s, hs, hy⟩ ↦
    ⟨s, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩), hs, hy⟩).trans
    (h.trans ?_)
  gcongr
  exact_mod_cast card_boundary_le sur

/-- The boundary labels of the actual material are its external surrogate labels. -/
theorem material_boundary (p : Profile) (P : Word) (T : Table) :
    letI := p.params
    ∀ s, boundary (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) s ≠ none →
      ∃ v, (material p P T).ovr s = some v := by
  let _ : Params := p.params
  intro s hs
  obtain ⟨val, hval⟩ := Option.ne_none_iff_exists'.1 hs
  exact ⟨_, GraphLabels.material_inactive p P T s (boundary_inactive _ s val hval)⟩

/-- **The surrogate loss of the actual material**, both profiles. -/
theorem avg_surrogateHit_le (p : Profile) (P : Word) (T : Table) :
    letI := p.params
    avg (fun y : Round → X ↦ flag (SurrogateHit (material p P T)
        (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)) ≤
      ((maxLayerHeight - keptHeight topLayer : ℕ) : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  let _ : Params := p.params
  exact avg_surrogateHit_le_of _ _ (material_boundary p P T)

theorem boundaryLevels_standard :
    @maxLayerHeight Profile.standard.params -
      @keptHeight Profile.standard.params (@topLayer Profile.standard.params) = 10 := by
  decide

theorem boundaryLevels_automated :
    @maxLayerHeight Profile.automated.params -
      @keptHeight Profile.automated.params (@topLayer Profile.automated.params) = 0 := by
  decide

/-- **The standard profile loses at most `10 / 2^160`**: its ten surrogates. -/
theorem avg_surrogateHit_standard (P : Word) (T : Table) :
    letI := Profile.standard.params
    avg (fun y : Round → X ↦ flag (SurrogateHit (material .standard P T)
        (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)) ≤ 10 / 2 ^ 160 := by
  have h := avg_surrogateHit_le .standard P T
  rw [boundaryLevels_standard] at h
  rwa [div_eq_mul_inv]

/-- **The automated profile loses nothing**: it has no boundary address. -/
theorem avg_surrogateHit_automated (P : Word) (T : Table) :
    letI := Profile.automated.params
    avg (fun y : Round → X ↦ flag (SurrogateHit (material .automated P T)
        (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) y)) = 0 := by
  have h := avg_surrogateHit_le .automated P T
  rw [boundaryLevels_automated, Nat.cast_zero, zero_mul] at h
  exact le_antisymm h zero_le

/-! ## Runtime 1 -/

variable {Mem : Type} {N : ℕ}
  {covTail : Hw KeccakRate KeccakCapacity → Mem → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View} {M : Mat} {π : Equiv.Perm (X × Z)} {y : Round → X}

/-- **A hit at a boundary address in runtime 1** is in the QRPM event or is the surrogate
coordinate event. -/
theorem frozenHit_boundary {sur : Fin maxLayerHeight → Digest} {f : JointKey}
    (hf : Function.Injective (capAt M π y f)) (t : SpongeKeys X Z) {D : DbReg X Z} {m : Mem}
    (hN : dbGrade (frozen M π y f) ≤ N) {P : PublicParameter} {s : Position}
    (hs : boundary sur s ≠ none) {pl : HashInput} (hpl : pl.length = 20 * slotCount s)
    (hread : ∀ e ∈ spongeReads π (overwrite (frozen M π y f) t).1
        (overwrite (frozen M π y f) t).2.1 (overwrite (frozen M π y f) t).2.2
        (blocks (tweakableHashInput P s.domain pl)), e.HeldBy (union (frozen M π y f) D))
    (hhit : truncateHash (Spec.keccakOf (Core.toKeccak (spongePerm (overwrite (frozen M π y f) t) π))
      (tweakableHashInput P s.domain pl)) = truncateHash (lab M y s)) :
    (D, frozen M π y f, m) ∈ qrpmBad π N (fun _ _ ↦ graphTgt M y) covTail d ∨
      SurrogateHit M sur y :=
  (frozenHit_cases hf t hN hpl hread hhit).imp_right fun h ↦ ⟨s, hs, h.2⟩

end leanSphincs.QuantumGame.Qrpm.GraphSurrogate

end
