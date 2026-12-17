module

public import Proof.Qrom.Assembly.EventEnc
public import Proof.Quantum.Read.Refined

@[expose] public section

/-! # Reads with growing memory updates on cell-target events

A read of the cell `z` of `h` whose memory update `upd` only *adds* targets (`ReadGrowth`): the
targets of every cell grow (`mono`), and a target added by reading the value `v` sits on a cell
`x ≠ z` satisfying `R m` and holds the values `y` with `g y = g v`, only when `v` qualifies
(`Q m v`, `ext`). On the cell-target event `CellTargetBad tgt`:

* **The flip values of an empty cell** (`hFlip_imp`): recording `v` flips the event only if `v` is
  in the own target of `z`, and the memory move with `v` changes it (for any content of `z`) only
  if `v` qualifies and some other recorded or hardwired `R`-cell has the fingerprint `g v`
  (`CoHit`). Hence at most `Tn + cellCount (x ≠ z ∧ R m x) · F` flip values (`card_hFlip_le`),
  `Tn` a bound on the own target and `F` on the fibers of `g`.
* **The recorded and hardwired cells** (`recFlip_imp`, `hCls_imp`): the recorded flip states are
  the recorded values in their own target or qualifying co-hits (`RecHit`); the classical moves of
  a hardwired value are qualifying co-hits (`HwHit`).
* **The refined read cost** (`readCost_readH_growth_le`, `potential_readH_growth_le`): for every
  `s > 0`, at most `(1 + s) ∑ growA σ + (1 + 1/s) ∑ growP σ`, with the per-state weights
  `growA = (2 (Tn + cellCount · F) + 2) / |Y|` on an empty cell, `2 / |Y|` on a recorded one, the
  hardwired co-hit on a hardwired one, and `growP` the indicator of `RecHit`.

The costs are paid only on the qualifying reads: with no qualifying cell (`R m` empty) the empty
cells pay their own target only.
-/

open scoped ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge

section growth

variable {D Y M O : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]

/-- **A co-hit**: another cell `x ≠ z` satisfying `R`, recorded or hardwired, whose value has the
fingerprint `d`. -/
def CoHit (g : Y → O) (R : D → Prop) (z : D) (s : RomReg D Y M) (d : O) : Prop :=
  ∃ x, x ≠ z ∧ R x ∧ ∃ y, unionH s x = some y ∧ g y = d

/-- **A growing read update** of the cell `z`: the targets grow, and a target added by reading
`v` is on a cell `x ≠ z` with `R m x`, at the values of fingerprint `g v`, for a qualifying `v`. -/
structure ReadGrowth (tgt : Hw Y D → M → D → Set Y) (upd : M → Option Y → M) (z : D)
    (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O) : Prop where
  mono : ∀ W m o x, tgt W m x ⊆ tgt W (upd m o) x
  ext : ∀ W m v x y, y ∈ tgt W (upd m (some v)) x →
    y ∈ tgt W m x ∨ (x ≠ z ∧ Q m v ∧ R m x ∧ g y = g v)

variable {tgt : Hw Y D → M → D → Set Y} {upd : M → Option Y → M} {z : D} {Q : M → Y → Prop}
  {R : M → D → Prop} {g : Y → O}

/-- A memory move keeps the event. -/
theorem mem_upd_of_mem (hG : ReadGrowth tgt upd z Q R g) {s : RomReg D Y M}
    (hs : s ∈ CellTargetBad tgt) (o : Option Y) :
    ((s.1, s.2.1, upd s.2.2 o) : RomReg D Y M) ∈ CellTargetBad tgt := by
  obtain ⟨x, y, hxy, hy⟩ := hs
  exact ⟨x, y, hxy, hG.mono s.2.1 s.2.2 o x hy⟩

/-- **A memory move across the event is a qualifying co-hit**, whatever the content `u` of `z`. -/
theorem coHit_of_move (hG : ReadGrowth tgt upd z Q R g) {s : RomReg D Y M} {u : Option Y}
    {v : Y}
    (h : ¬ ((((Function.update s.1.1 z u, s.1.2), s.2.1, upd s.2.2 (some v)) : RomReg D Y M) ∈
      CellTargetBad tgt ↔
        (((Function.update s.1.1 z u, s.1.2), s.2) : RomReg D Y M) ∈ CellTargetBad tgt)) :
    Q s.2.2 v ∧ CoHit g (R s.2.2) z s (g v) := by
  have hB : (((Function.update s.1.1 z u, s.1.2), s.2) : RomReg D Y M) ∉ CellTargetBad tgt :=
    fun hB ↦ h (iff_of_true (mem_upd_of_mem hG hB (some v)) hB)
  have hA : (((Function.update s.1.1 z u, s.1.2), s.2.1, upd s.2.2 (some v)) : RomReg D Y M) ∈
      CellTargetBad tgt := by
    by_contra hA
    exact h (iff_of_false hA hB)
  obtain ⟨x, y, hxy, hy⟩ := hA
  rcases hG.ext s.2.1 s.2.2 v x y hy with hy' | ⟨hx, hQ, hR, hg⟩
  · exact absurd ⟨x, y, hxy, hy'⟩ hB
  · refine ⟨hQ, x, hx, hR, y, ?_, hg⟩
    change (s.2.1.1 x).or (Function.update s.1.1 z u x) = some y at hxy
    rw [Function.update_of_ne hx] at hxy
    exact hxy

/-- **The flip values of an empty, unhardwired cell**: the own target of `z`, or a qualifying
co-hit. -/
theorem hFlip_imp [Fintype M] [DecidableEq M] (hG : ReadGrowth tgt upd z Q R g)
    {q : Unit × RomReg D Y M} (hW : q.2.2.1.1 z = none) (hD : q.2.1.1 z = none) {v : Y}
    (h : hFlip (CellTargetBad tgt) z upd q v) :
    v ∈ tgt q.2.2.1 q.2.2.2 z ∨ (Q q.2.2.2 v ∧ CoHit g (R q.2.2.2) z q.2 (g v)) := by
  rcases h with h | ⟨u, hu⟩
  · left
    have hq : q.2 ∉ CellTargetBad tgt := fun hq ↦
      h (iff_of_true (mem_cellTargetBad_fill hq hD (some v) q.2.2.2 fun _ _ hy ↦ hy) hq)
    have hA : (((Function.update q.2.1.1 z (some v), q.2.1.2), q.2.2.1, q.2.2.2) :
        RomReg D Y M) ∈ CellTargetBad tgt := by
      by_contra hA
      exact h (iff_of_false hA hq)
    obtain ⟨y, hy, hyt⟩ := exists_of_mem_cellTargetBad_updateH hq (fun _ _ _ h ↦ h) hA
    rw [hW] at hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    exact hyt
  · exact .inr (coHit_of_move hG hu)

open scoped Classical in
/-- **Counting the flip values**: a set of values each in a target of at most `Tn` values or of the
fingerprint of an `R`-cell has at most `Tn + cellCount U R · F` elements. -/
theorem card_le_of_cover {A : Finset Y} {T : Set Y} {Tn F : ℕ} (U : D → Option Y) (R' : D → Prop)
    (g : Y → O) (hT : ∀ B : Finset Y, (∀ v ∈ B, v ∈ T) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    (hA : ∀ v ∈ A, v ∈ T ∨ ∃ x, R' x ∧ ∃ y, U x = some y ∧ g y = g v) :
    A.card ≤ Tn + cellCount U R' * F := by
  let C := Finset.univ.filter fun x ↦ R' x ∧ (U x).isSome
  let Sx : D → Finset Y := fun x ↦ A.filter fun v ↦ ∃ y, U x = some y ∧ g y = g v
  have hsub : A ⊆ A.filter (· ∈ T) ∪ C.biUnion Sx := by
    intro v hv
    rcases hA v hv with h | ⟨x, hx, y, hxy, hg⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hx, by rw [hxy]; rfl⟩, Finset.mem_filter.2 ⟨hv, y, hxy, hg⟩⟩)
  have hS : ∀ x ∈ C, (Sx x).card ≤ F := by
    intro x _
    rcases hx : U x with _ | y₀
    · have h0 : Sx x = ∅ := Finset.filter_eq_empty_iff.mpr fun v _ ⟨y, hy, _⟩ ↦ by
        rw [hx] at hy
        cases hy
      rw [h0, Finset.card_empty]
      exact Nat.zero_le F
    · refine hF (g y₀) _ fun v hv ↦ ?_
      obtain ⟨y, hy, hv'⟩ := (Finset.mem_filter.1 hv).2
      rw [hx] at hy
      cases hy
      exact hv'.symm
  calc A.card ≤ (A.filter (· ∈ T) ∪ C.biUnion Sx).card := Finset.card_le_card hsub
    _ ≤ (A.filter (· ∈ T)).card + (C.biUnion Sx).card := Finset.card_union_le _ _
    _ ≤ Tn + C.card * F := Nat.add_le_add (hT _ fun v hv ↦ (Finset.mem_filter.1 hv).2)
        (Finset.card_biUnion_le_card_mul C Sx F hS)

variable [Fintype M] [DecidableEq M]

/-- **The flip count of an empty, unhardwired cell**: at most `Tn + cellCount · F`. -/
theorem card_hFlip_le (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    {q : Unit × RomReg D Y M} (hW : q.2.2.1.1 z = none) (hD : q.2.1.1 z = none) :
    (Finset.univ.filter (hFlip (CellTargetBad tgt) z upd q)).card ≤
      Tn + cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) * F :=
  card_le_of_cover (T := tgt q.2.2.1 q.2.2.2 z) _ _ g (hT _ _) hF fun v hv ↦ by
    rcases hFlip_imp hG hW hD (Finset.mem_filter.1 hv).2 with h | ⟨-, x, hx, hR, y, hxy, hg⟩
    · exact .inl h
    · exact .inr ⟨x, ⟨hx, hR⟩, y, hxy, hg⟩

/-- **A classical move with the value `w` is a qualifying co-hit.** -/
theorem hCls_imp (hG : ReadGrowth tgt upd z Q R g) {q : Unit × RomReg D Y M} {w : Y}
    (h : hCls (CellTargetBad tgt) upd (some w) q) :
    Q q.2.2.2 w ∧ CoHit g (R q.2.2.2) z q.2 (g w) := by
  obtain ⟨hq, x, y, hxy, hy⟩ := h
  rcases hG.ext q.2.2.1 q.2.2.2 w x y hy with hy' | ⟨hx, hQ, hR, hg⟩
  · exact absurd ⟨x, y, hxy, hy'⟩ hq
  · exact ⟨hQ, x, hx, hR, y, hxy, hg⟩

/-- **The recorded flip states** of a growing read: the recorded value of `z` is in its own target,
or is a qualifying co-hit. -/
theorem recFlip_imp (hG : ReadGrowth tgt upd z Q R g) {q : Unit × RomReg D Y M}
    (hW : q.2.2.1.1 z = none) (h : RecFlip (CellTargetBad tgt) z upd q) :
    ∃ y, q.2.1.1 z = some y ∧
      (y ∈ tgt q.2.2.1 q.2.2.2 z ∨ (Q q.2.2.2 y ∧ CoHit g (R q.2.2.2) z q.2 (g y))) := by
  obtain ⟨y, hy, h | ⟨u, hu⟩⟩ := h
  · refine ⟨y, hy, .inl ?_⟩
    have hq : (((Function.update (Function.update q.2.1.1 z none) z (some y), q.2.1.2), q.2.2.1,
        q.2.2.2) : RomReg D Y M) = q.2 := by
      rw [Function.update_idem, ← hy, Function.update_eq_self]
    have he : (((Function.update q.2.1.1 z none, q.2.1.2), q.2.2) : RomReg D Y M) ∉
        CellTargetBad tgt := by
      intro he
      have hf : (((Function.update (Function.update q.2.1.1 z none) z (some y), q.2.1.2),
          q.2.2.1, q.2.2.2) : RomReg D Y M) ∈ CellTargetBad tgt :=
        mem_cellTargetBad_fill he (by simp) (some y) q.2.2.2 fun _ _ hy ↦ hy
      rw [hq] at hf
      exact h (iff_of_true hf he)
    have hmem : q.2 ∈ CellTargetBad tgt := by
      by_contra hn
      exact h (iff_of_false hn he)
    have hA : (((Function.update (Function.update q.2.1.1 z none) z (some y), q.2.1.2), q.2.2.1,
        q.2.2.2) : RomReg D Y M) ∈ CellTargetBad tgt := by
      rw [hq]
      exact hmem
    obtain ⟨y', hy', hyt⟩ := exists_of_mem_cellTargetBad_updateH
      (s := ((Function.update q.2.1.1 z none, q.2.1.2), q.2.2)) he (fun _ _ _ h ↦ h) hA
    change (q.2.2.1.1 z).or (some y) = some y' at hy'
    rw [hW] at hy'
    change some y = some y' at hy'
    obtain rfl := Option.some.inj hy'
    exact hyt
  · exact ⟨y, hy, .inr (coHit_of_move hG hu)⟩

/-- **A recorded hit** at the read cell: unhardwired and recorded with a value in its own target
or a qualifying co-hit. -/
def RecHit (tgt : Hw Y D → M → D → Set Y) (z : D) (Q : M → Y → Prop) (R : M → D → Prop)
    (g : Y → O) (q : Unit × RomReg D Y M) : Prop :=
  q.2.2.1.1 z = none ∧ ∃ y, q.2.1.1 z = some y ∧
    (y ∈ tgt q.2.2.1 q.2.2.2 z ∨ (Q q.2.2.2 y ∧ CoHit g (R q.2.2.2) z q.2 (g y)))

/-- **A hardwired hit** at the read cell: its hardwired value is a qualifying co-hit. -/
def HwHit (z : D) (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O)
    (q : Unit × RomReg D Y M) : Prop :=
  ∃ w, q.2.2.1.1 z = some w ∧ Q q.2.2.2 w ∧ CoHit g (R q.2.2.2) z q.2 (g w)

open scoped Classical in
/-- **The linear weight of a growing read** at a state: `(2 (Tn + cellCount · F) + 2) / |Y|` on
an empty cell, `2 / |Y|` on a recorded one, the hardwired hit on a hardwired one. -/
noncomputable def growA (z : D) (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O) (Tn F : ℕ)
    (q : Unit × RomReg D Y M) : ℝ :=
  if q.2.2.1.1 z = none then
    (if q.2.1.1 z = none then
      (2 * ((Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F) + 2) /
        Fintype.card Y else
      2 / Fintype.card Y) else
    if HwHit z Q R g q then 1 else 0

open scoped Classical in
/-- **The recorded weight of a growing read** at a state: the recorded hit. -/
noncomputable def growP (tgt : Hw Y D → M → D → Set Y) (z : D) (Q : M → Y → Prop)
    (R : M → D → Prop) (g : Y → O) (q : Unit × RomReg D Y M) : ℝ :=
  if RecHit tgt z Q R g q then 1 else 0

/-- `readHA` of a growing read is at most the summed `growA`. -/
theorem readHA_le (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) :
    readHA (CellTargetBad tgt) z upd σ ≤ ∑ q, growA z Q R g Tn F q * (σ q q).re := by
  unfold readHA
  refine Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  unfold growA
  by_cases hW : q.2.2.1.1 z = none
  · rw [ite_eq_left hW, ite_eq_left hW]
    by_cases hD : q.2.1.1 z = none
    · rw [ite_eq_left hD, ite_eq_left hD]
      have hc : ((Finset.univ.filter (hFlip (CellTargetBad tgt) z upd q)).card : ℝ) ≤
          (Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F := by
        exact_mod_cast card_hFlip_le hG hT hF hW hD
      gcongr
    · rw [ite_eq_right hD, ite_eq_right hD]
  · rw [ite_eq_right hW, ite_eq_right hW]
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hW
    by_cases hc : hCls (CellTargetBad tgt) upd (q.2.2.1.1 z) q
    · have hc' : hCls (CellTargetBad tgt) upd (some w) q := by rw [← hw]; exact hc
      have hh : HwHit z Q R g q := ⟨w, hw, hCls_imp hG hc'⟩
      rw [ite_eq_left hc, ite_eq_left hh]
    · rw [ite_eq_right hc]
      split_ifs <;> norm_num

/-- `readHP` of a growing read is at most the summed `growP`. -/
theorem readHP_le (hG : ReadGrowth tgt upd z Q R g)
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) :
    readHP (CellTargetBad tgt) z upd σ ≤ ∑ q, growP tgt z Q R g q * (σ q q).re := by
  unfold readHP
  refine Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.1 hσ.diag_nonneg).1
  unfold growP
  by_cases h1 : q.2.2.1.1 z = none ∧ RecFlip (CellTargetBad tgt) z upd q
  · have h2 : RecHit tgt z Q R g q := ⟨h1.1, recFlip_imp hG h1.1 h1.2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-- **The refined cost of a growing read**, linearized: for every `s > 0`, at most
`(1 + s) ∑ growA σ + (1 + 1/s) ∑ growP σ`. -/
theorem readCost_readH_growth_le [Nonempty Y] (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) {s : ℝ}
    (hs : 0 < s) :
    readCost (CellTargetBad tgt) (.readH z upd) σ ≤
      ENNReal.ofReal (1 + s) * ENNReal.ofReal (∑ q, growA z Q R g Tn F q * (σ q q).re) +
        ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal (∑ q, growP tgt z Q R g q * (σ q q).re) :=
  (readCost_readH_le_lin (CellTargetBad tgt) z upd hσ hs).trans
    (add_le_add (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (readHA_le hG hT hF hσ)) zero_le)
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (readHP_le hG hσ)) zero_le))

/-- **The per-call bound of a growing read**: on a state with no decompressed `⊥` at the read
cell, the event weight after the read is at most the weight before plus
`(1 + s) ∑ growA σ + (1 + 1/s) ∑ growP σ`. -/
theorem potential_readH_growth_le [Nonempty Y] [Nonempty D]
    (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef)
    (hnb : ReadNoBot (.readH z upd) σ) {s : ℝ} (hs : 0 < s) :
    ∑' r, QuantumRuntime.potential (hwProjector (CellTargetBad tgt))
        (MatrixMap.conj (hwReadKraus (.readH z upd) r) σ) ≤
      QuantumRuntime.potential (hwProjector (CellTargetBad tgt)) σ +
        (ENNReal.ofReal (1 + s) * ENNReal.ofReal (∑ q, growA z Q R g Tn F q * (σ q q).re) +
          ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal (∑ q, growP tgt z Q R g q * (σ q q).re)) :=
  (potential_hwReadKraus_le_refined (CellTargetBad tgt) (.readH z upd) hσ hnb).trans
    (add_le_add le_rfl (readCost_readH_growth_le hG hT hF hσ hs))

/-! ### The square-root form -/

/-- **A recorded co-hit** at the read cell: its recorded value qualifies and co-hits. -/
def RecCo (z : D) (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O)
    (q : Unit × RomReg D Y M) : Prop :=
  ∃ y, q.2.1.1 z = some y ∧ Q q.2.2.2 y ∧ CoHit g (R q.2.2.2) z q.2 (g y)

open scoped Classical in
/-- **The empty-to-recorded weight of a growing read**: `(Tn + cellCount · F) / |Y|` on an empty,
unhardwired cell. -/
noncomputable def growE (z : D) (R : M → D → Prop) (Tn F : ℕ) (q : Unit × RomReg D Y M) : ℝ :=
  if q.2.2.1.1 z = none ∧ q.2.1.1 z = none then
    ((Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F) /
      Fintype.card Y else 0

open scoped Classical in
/-- **The diagonal weight of a growing read**: `(Tn + cellCount · F + 2) / |Y|` on an empty cell,
`2 / |Y|` plus the recorded co-hit on a recorded one, the hardwired hit on a hardwired one. -/
noncomputable def growD (z : D) (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O) (Tn F : ℕ)
    (q : Unit × RomReg D Y M) : ℝ :=
  if q.2.2.1.1 z = none then
    (if q.2.1.1 z = none then
      ((Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F + 2) /
        Fintype.card Y else
      2 / Fintype.card Y + if RecCo z Q R g q then 1 else 0) else
    if HwHit z Q R g q then 1 else 0

open scoped Classical in
/-- **The moving weight of a growing read**: the unhardwired recorded co-hits. -/
noncomputable def growM (z : D) (Q : M → Y → Prop) (R : M → D → Prop) (g : Y → O)
    (q : Unit × RomReg D Y M) : ℝ :=
  if q.2.2.1.1 z = none ∧ RecCo z Q R g q then 1 else 0

/-- The cell-target event is up-closed in the read cell. -/
theorem upCell_cellTargetBad (upd : M → Option Y → M) :
    UpCell (CellTargetBad tgt) (.readH z upd) :=
  fun s hz hs y ↦ mem_cellTargetBad_fill hs hz (some y) s.2.2 fun _ _ h ↦ h

theorem readE_le (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    [Nonempty Y]
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) :
    readE (CellTargetBad tgt) (.readH z upd) σ ≤ ∑ q, growE z R Tn F q * (σ q q).re := by
  refine (read_readH_le (CellTargetBad tgt) z upd hσ).1.trans (Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.1 hσ.diag_nonneg).1)
  unfold growE
  by_cases h : q.2.2.1.1 z = none ∧ q.2.1.1 z = none
  · rw [ite_eq_left h, ite_eq_left h]
    have hc : ((Finset.univ.filter (hFlip (CellTargetBad tgt) z upd q)).card : ℝ) ≤
        (Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F := by
      exact_mod_cast card_hFlip_le hG hT hF h.1 h.2
    gcongr
  · rw [ite_eq_right h, ite_eq_right h]

theorem readA_le (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F) [Nonempty Y]
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) :
    readA (CellTargetBad tgt) (.readH z upd) σ ≤ ∑ q, growD z Q R g Tn F q * (σ q q).re := by
  refine (readA_readH_le_fine (CellTargetBad tgt) z upd hσ).trans (Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.1 hσ.diag_nonneg).1)
  unfold growD
  by_cases hW : q.2.2.1.1 z = none
  · rw [ite_eq_left hW, ite_eq_left hW]
    by_cases hD : q.2.1.1 z = none
    · rw [ite_eq_left hD, ite_eq_left hD]
      have hc : ((Finset.univ.filter (hFlip (CellTargetBad tgt) z upd q)).card : ℝ) ≤
          (Tn : ℝ) + (cellCount (unionH q.2) (fun x ↦ x ≠ z ∧ R q.2.2.2 x) : ℝ) * F := by
        exact_mod_cast card_hFlip_le hG hT hF hW hD
      gcongr
    · rw [ite_eq_right hD, ite_eq_right hD]
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hD
      by_cases hc : hCls (CellTargetBad tgt) upd (q.2.1.1 z) q
      · have hc' : hCls (CellTargetBad tgt) upd (some y) q := by rw [← hy]; exact hc
        have hr : RecCo z Q R g q := ⟨y, hy, hCls_imp hG hc'⟩
        rw [ite_eq_left hc, ite_eq_left hr]
      · rw [ite_eq_right hc]
        split_ifs <;> norm_num
  · rw [ite_eq_right hW, ite_eq_right hW]
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hW
    by_cases hc : hCls (CellTargetBad tgt) upd (q.2.2.1.1 z) q
    · have hc' : hCls (CellTargetBad tgt) upd (some w) q := by rw [← hw]; exact hc
      have hh : HwHit z Q R g q := ⟨w, hw, hCls_imp hG hc'⟩
      rw [ite_eq_left hc, ite_eq_left hh]
    · rw [ite_eq_right hc]
      split_ifs <;> norm_num

theorem readM_le (hG : ReadGrowth tgt upd z Q R g) [Nonempty Y]
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef) :
    readM (CellTargetBad tgt) (.readH z upd) σ ≤ ∑ q, growM z Q R g q * (σ q q).re := by
  refine (read_readH_le (CellTargetBad tgt) z upd hσ).2.2.trans (Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.nonneg_iff.1 hσ.diag_nonneg).1)
  unfold growM
  by_cases h : q.2.2.1.1 z = none ∧ q.2.1.1 z ≠ none ∧ hMove (CellTargetBad tgt) z upd q
  · obtain ⟨hW, hD, u, hu⟩ := h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hD
    rw [hy] at hu
    have hr : q.2.2.1.1 z = none ∧ RecCo z Q R g q := ⟨hW, y, hy, coHit_of_move hG hu⟩
    rw [ite_eq_left ⟨hW, hD, u, by rw [hy]; exact hu⟩, ite_eq_left hr]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- **The per-call bound of a growing read, square-root form**: on a state with no decompressed
`⊥` at the read cell, the event weight after the read is at most
`(√w + √(∑ growE σ))² + ∑ growD σ + 2 √(∑ growE σ · ∑ growM σ)`. The own-target states of a
recorded read cell cost nothing beyond `2/|Y|`. -/
theorem potential_readH_growth_le_sqrt [Nonempty Y] [Nonempty D]
    (hG : ReadGrowth tgt upd z Q R g) {Tn F : ℕ}
    (hT : ∀ W m, ∀ B : Finset Y, (∀ v ∈ B, v ∈ tgt W m z) → B.card ≤ Tn)
    (hF : ∀ (o : O) (B : Finset Y), (∀ v ∈ B, g v = o) → B.card ≤ F)
    {σ : Matrix (Unit × RomReg D Y M) (Unit × RomReg D Y M) ℂ} (hσ : σ.PosSemidef)
    (hnb : ReadNoBot (.readH z upd) σ) :
    ∑' r, QuantumRuntime.potential (hwProjector (CellTargetBad tgt))
        (MatrixMap.conj (hwReadKraus (.readH z upd) r) σ) ≤
      (QuantumRuntime.potential (hwProjector (CellTargetBad tgt)) σ ^ (2⁻¹ : ℝ) +
        ENNReal.ofReal (∑ q, growE z R Tn F q * (σ q q).re) ^ (2⁻¹ : ℝ)) ^ 2 +
      (ENNReal.ofReal (∑ q, growD z Q R g Tn F q * (σ q q).re) +
        2 * (ENNReal.ofReal (∑ q, growE z R Tn F q * (σ q q).re) *
          ENNReal.ofReal (∑ q, growM z Q R g q * (σ q q).re)) ^ (2⁻¹ : ℝ)) := by
  have hE := readE_le hG hT hF hσ
  have hA := readA_le hG hT hF hσ
  have hM := readM_le hG hσ
  refine (potential_hwReadKraus_le_sqrt (CellTargetBad tgt) (.readH z upd)
    (upCell_cellTargetBad upd) hσ hnb).trans ?_
  gcongr

/-- **Paid only on qualifying cells**: with no qualifying cell at the memory, there is no co-hit. -/
theorem not_coHit_of_forall {R' : D → Prop} (hR : ∀ x, ¬ R' x) (s : RomReg D Y M) (d : O) :
    ¬ CoHit g R' z s d := fun ⟨x, _, hx, _⟩ ↦ hR x hx

open scoped Classical in
/-- With no qualifying cell at the memory the empty cells pay their own target only. -/
theorem cellCount_eq_zero_of_forall {R' : D → Prop} (hR : ∀ x, ¬ R' x) (U : D → Option Y) :
    cellCount U R' = 0 := by
  unfold cellCount
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h ↦ hR x h.1)

end growth

end leanSphincs.QuantumGame.Qrom.Assembly

end
