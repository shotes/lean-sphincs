module

public import Proof.Qrpm.Assembly.ShadowEvent

@[expose] public section

/-!
# Deterministic shadow crossings at the fresh cells of one digest call

The shadow event with constant targets, `shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d`, reads
only the union `union F D` of the full frozen register `F` and the live databases `D`
(`mem_shadowBad_iff_keyBad`, `KeyBad`): neither the actual hardwired cells nor the memory.

**`k` and `k'` cells** (`exclK`, `exclK'`: the values of a fresh `D.k x` / `D.k' x` that put the
updated state in the shadow event). From an off-event state:

* the excluded set is empty when the cell is hardwired in `F` (`exclK_eq_empty_of_hw`);
* otherwise it is counted by the `k` / `k'` parts of the sponge target growth bounds
  (`card_targetBad_updateK_le`, `card_targetBad_updateK'_le`) for the structural and the coverage
  target event separately: `card_exclK_le`, `card_exclK'_le` (no `2^-160` or `price d` term);
* at `dbGrade F ≤ 2^80`, `dbGrade D ≤ 2^72`: the excluded fraction is at most `2^-240`
  (`exclK_frac_le`, `exclK'_frac_le`), uniformly in `str`, `cov`, `N`, `d`;
* pointwise: outside the excluded set the updated state is off the event, at every actual
  register and memory (`not_mem_shadowBad_of_not_mem_exclK`, `…exclK'`).

**`h` cells.** If every tail of `union F D` at capacity `c` is exempt (`str t = none`,
`cov t = false`), changing a free `D.h c` to any value keeps an off-event state off the event
(`not_mem_shadowBad_updateH`); one exempt tail at `c` suffices, by Good unique tails
(`not_mem_shadowBad_updateH_of_tail`). A cell hardwired in `F` is invisible
(`not_mem_shadowBad_updateH_of_hw`). The excluded set `exclH` is empty (`exclH_eq_empty`,
`exclH_eq_empty_of_tail`, `exclH_eq_empty_of_hw`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.ScanTarget

open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Event Shadow

/-! ## Generic: a fresh `h` cell at exempt tails -/

section Generic

variable {X Z Y : Type} [AddCommGroup X] [AddCommGroup Z] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {out : X → Y} {tgt : List X → Option Y}

/-- **A fresh `h` cell whose tails carry no target flips nothing**: from outside `TargetBad`, every
value of the cell stays outside. -/
theorem not_mem_targetBad_updateH_of_exempt {U : Dbs X Z} (hU : U ∉ TargetBad π out tgt) {c : Z}
    (hc : U.h c = none) (hex : ∀ t, IsTail π U t c → tgt t = none) (v : X) :
    { U with h := Function.update U.h c (some v) } ∉ TargetBad π out tgt := by
  obtain ⟨hG, hT⟩ := not_mem_targetBad_iff.1 hU
  refine not_mem_targetBad_iff.2 ⟨(good_update_h_iff _).2 hG, fun t y ht hr ↦ ?_⟩
  rcases (reaches_updateH_iff hc).1 hr with hr | ⟨xi, hi, -⟩
  · exact hT t y ht hr
  · rw [hex t hi.isTail] at ht
    cases ht

/-- The `h` channel of a union has at most the summed grades. -/
theorem size_union_h_le [Fintype X] [DecidableEq X] [Fintype Z] (F D : DbReg X Z) :
    (union F D).h.size ≤ dbGrade F + dbGrade D := by
  show Database.size (fun z ↦ (F.1 z).or (D.1 z)) ≤ max F.1.size (max F.2.1.size F.2.2.size) +
    max D.1.size (max D.2.1.size D.2.2.size)
  exact (size_or_le F.1 D.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))

/-- The `k` channel of a union has at most the summed grades. -/
theorem size_union_k_le [Fintype X] [DecidableEq X] [Fintype Z] (F D : DbReg X Z) :
    (union F D).k.size ≤ dbGrade F + dbGrade D := by
  show Database.size (fun x ↦ (F.2.1 x).or (D.2.1 x)) ≤ max F.1.size (max F.2.1.size F.2.2.size) +
    max D.1.size (max D.2.1.size D.2.2.size)
  exact (size_or_le F.2.1 D.2.1).trans
    (add_le_add (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))

/-- The `k'` channel of a union has at most the summed grades. -/
theorem size_union_k'_le [Fintype X] [DecidableEq X] [Fintype Z] (F D : DbReg X Z) :
    (union F D).k'.size ≤ dbGrade F + dbGrade D := by
  show Database.size (fun x ↦ (F.2.2 x).or (D.2.2 x)) ≤ max F.1.size (max F.2.1.size F.2.2.size) +
    max D.1.size (max D.2.1.size D.2.2.size)
  exact (size_or_le F.2.2 D.2.2).trans
    (add_le_add (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))

/-- Membership in a filter of `univ`, with every instance taken from the filter. -/
theorem mem_filter_univ_iff {γ : Type} {_ : Fintype γ} {P : γ → Prop} {_ : DecidablePred P}
    {a : γ} : a ∈ univ.filter P ↔ P a := by
  simp

/-- A filter for a predicate implying `Q ∨ R`, with every instance taken from the filters. -/
theorem card_filter_le_add_of {γ : Type} {_ : Fintype γ} {P Q R : γ → Prop}
    {_ : DecidablePred P} {_ : DecidablePred Q} {_ : DecidablePred R}
    (h : ∀ a, P a → Q a ∨ R a) : #(univ.filter P) ≤ #(univ.filter Q) + #(univ.filter R) := by
  classical
  exact card_filter_le_add h

end Generic

/-! ## The shadow event with constant targets -/

variable [Params]

/-- The coverage targets of a constant coverage predicate. -/
def covTgtC (cov : List KeccakRate → Bool) (t : List KeccakRate) : Option Bool :=
  if cov t then some true else none

/-- The shadow event with constant targets, read on the union. -/
def KeyBad (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ)
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset Security.ForsPrice.View)
    (U : Dbs KeccakRate KeccakCapacity) : Prop :=
  dbGrade F ≤ N ∧ (U ∈ TargetBad π truncate160 str ∨ U ∈ TargetBad π (covOut d) (covTgtC cov))

open scoped Classical in
/-- The values of a fresh `k` cell `x` putting the state in the shadow event. -/
noncomputable def exclK (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ)
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset Security.ForsPrice.View)
    (D : DbReg KeccakRate KeccakCapacity) (x : KeccakRate) : Finset KeccakCapacity :=
  univ.filter fun y ↦ KeyBad π N F str cov d (union F (D.1, Function.update D.2.1 x (some y), D.2.2))

open scoped Classical in
/-- The values of a fresh `k'` cell `x` putting the state in the shadow event. -/
noncomputable def exclK' (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ)
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset Security.ForsPrice.View)
    (D : DbReg KeccakRate KeccakCapacity) (x : KeccakRate) : Finset KeccakCapacity :=
  univ.filter fun y ↦ KeyBad π N F str cov d (union F (D.1, D.2.1, Function.update D.2.2 x (some y)))

open scoped Classical in
/-- The values of a fresh `h` cell `c` putting the state in the shadow event. -/
noncomputable def exclH (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ)
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset Security.ForsPrice.View)
    (D : DbReg KeccakRate KeccakCapacity) (c : KeccakCapacity) : Finset KeccakRate :=
  univ.filter fun v ↦ KeyBad π N F str cov d (union F (Function.update D.1 c (some v), D.2.1, D.2.2))

open scoped Classical

variable {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {N : ℕ}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset Security.ForsPrice.View}

/-- **The shadow event with constant targets is `KeyBad` of the union.** -/
theorem mem_shadowBad_iff_keyBad {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M} :
    (D, W, m) ∈ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d ↔
      KeyBad π N F str cov d (union F D) :=
  and_or_left.symm

/-- Off-event states stay off at every actual register and memory. -/
theorem not_mem_shadowBad_move {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d)
    (W' : Hw KeccakRate KeccakCapacity) (m' : M) :
    (D, W', m') ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d :=
  fun h ↦ hD (mem_shadowBad_iff_keyBad.2 (mem_shadowBad_iff_keyBad.1 h))

/-! ## `k` and `k'` cells -/

theorem mem_exclK {D : DbReg KeccakRate KeccakCapacity} {x : KeccakRate} {y : KeccakCapacity} :
    y ∈ exclK π N F str cov d D x ↔
      KeyBad π N F str cov d (union F (D.1, Function.update D.2.1 x (some y), D.2.2)) := by
  exact mem_filter_univ_iff

theorem mem_exclK' {D : DbReg KeccakRate KeccakCapacity} {x : KeccakRate} {y : KeccakCapacity} :
    y ∈ exclK' π N F str cov d D x ↔
      KeyBad π N F str cov d (union F (D.1, D.2.1, Function.update D.2.2 x (some y))) := by
  exact mem_filter_univ_iff

/-- **Pointwise, `k`**: outside `exclK` the updated state is off the event. -/
theorem not_mem_shadowBad_of_not_mem_exclK {D : DbReg KeccakRate KeccakCapacity} {x : KeccakRate}
    {y : KeccakCapacity} (hy : y ∉ exclK π N F str cov d D x) (W : Hw KeccakRate KeccakCapacity)
    (m : M) : ((D.1, Function.update D.2.1 x (some y), D.2.2), W, m) ∉
      shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d :=
  by
  intro h
  have h3 := (mem_exclK (D := D) (x := x) (y := y) (π := π) (N := N) (F := F) (str := str)
    (cov := cov) (d := d)).not.1 hy
  exact h3 (mem_shadowBad_iff_keyBad.1 h)

/-- **Pointwise, `k'`**: outside `exclK'` the updated state is off the event. -/
theorem not_mem_shadowBad_of_not_mem_exclK' {D : DbReg KeccakRate KeccakCapacity} {x : KeccakRate}
    {y : KeccakCapacity} (hy : y ∉ exclK' π N F str cov d D x) (W : Hw KeccakRate KeccakCapacity)
    (m : M) : ((D.1, D.2.1, Function.update D.2.2 x (some y)), W, m) ∉
      shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d :=
  by
  intro h
  have h3 := (mem_exclK' (D := D) (x := x) (y := y) (π := π) (N := N) (F := F) (str := str)
    (cov := cov) (d := d)).not.1 hy
  exact h3 (mem_shadowBad_iff_keyBad.1 h)

/-- A `k` cell hardwired in `F` excludes nothing from an off-event state. -/
theorem exclK_eq_empty_of_hw {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    {w : KeccakCapacity} (hF : F.2.1 x = some w) : exclK π N F str cov d D x = ∅ :=
  filter_false_of_mem fun y _ h ↦ by
    rw [union_updateK_of_hw F hF] at h
    exact hD (mem_shadowBad_iff_keyBad.2 h)

/-- A `k'` cell hardwired in `F` excludes nothing from an off-event state. -/
theorem exclK'_eq_empty_of_hw {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    {w : KeccakCapacity} (hF : F.2.2 x = some w) : exclK' π N F str cov d D x = ∅ :=
  filter_false_of_mem fun y _ h ↦ by
    rw [union_updateK'_of_hw F hF] at h
    exact hD (mem_shadowBad_iff_keyBad.2 h)

/-- **The `k` count**: from an off-event state with a free `D.k x` and union sizes at most `t`, at
most twice the `k` count of the sponge target growth bound (structural plus coverage). -/
theorem card_exclK_le (hπ : PermGood π 18) {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : D.2.1 x = none) {t : ℕ} (hk : (union F D).k.size ≤ t) (hk' : (union F D).k'.size ≤ t) :
    #(exclK π N F str cov d D x) ≤ 2 * ((t + 1) * ((t + 1) * t + 2 * t) * 18) := by
  rw [mem_shadowBad_iff_keyBad] at hD
  by_cases hN : dbGrade F ≤ N
  swap
  · rw [show exclK π N F str cov d D x = ∅ from filter_false_of_mem fun y _ h ↦ hN h.1]
    exact Nat.zero_le _
  have h1 : union F D ∉ TargetBad π truncate160 str := fun h ↦ hD ⟨hN, .inl h⟩
  have h2 : union F D ∉ TargetBad π (covOut d) (covTgtC cov) := fun h ↦ hD ⟨hN, .inr h⟩
  cases hF : F.2.1 x with
  | some w =>
    rw [exclK_eq_empty_of_hw (W := W) (m := m) (mem_shadowBad_iff_keyBad.not.2 hD) hF]
    exact Nat.zero_le _
  | none =>
    have hUx : (union F D).k x = none := by
      show (F.2.1 x).or (D.2.1 x) = none
      rw [hF, hx]
      rfl
    have c1 := card_targetBad_updateK_le hπ h1 hk hk' hUx
    have c2 := card_targetBad_updateK_le hπ h2 hk hk' hUx
    refine le_trans ?_ ((add_le_add c1 c2).trans_eq (two_mul _).symm)
    unfold exclK
    refine card_filter_le_add_of fun y hy ↦ ?_
    rw [union_updateK F hF] at hy
    exact hy.2

/-- **The `k'` count**: from an off-event state with a free `D.k' x` and union sizes at most `t`,
at most twice the `k'` count of the sponge target growth bound. -/
theorem card_exclK'_le (hπ : PermGood π 18) {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : D.2.2 x = none) {t : ℕ} (hh : (union F D).h.size ≤ t) (hk : (union F D).k.size ≤ t)
    (hk' : (union F D).k'.size ≤ t) :
    #(exclK' π N F str cov d D x) ≤
      2 * ((t + 1) + t * ((t + 1) * t + t + 1) * 18 + t * t * 18 + t) := by
  rw [mem_shadowBad_iff_keyBad] at hD
  by_cases hN : dbGrade F ≤ N
  swap
  · rw [show exclK' π N F str cov d D x = ∅ from filter_false_of_mem fun y _ h ↦ hN h.1]
    exact Nat.zero_le _
  have h1 : union F D ∉ TargetBad π truncate160 str := fun h ↦ hD ⟨hN, .inl h⟩
  have h2 : union F D ∉ TargetBad π (covOut d) (covTgtC cov) := fun h ↦ hD ⟨hN, .inr h⟩
  cases hF : F.2.2 x with
  | some w =>
    rw [exclK'_eq_empty_of_hw (W := W) (m := m) (mem_shadowBad_iff_keyBad.not.2 hD) hF]
    exact Nat.zero_le _
  | none =>
    have hUx : (union F D).k' x = none := by
      show (F.2.2 x).or (D.2.2 x) = none
      rw [hF, hx]
      rfl
    have c1 := card_targetBad_updateK'_le hπ h1 hh hk hk' hUx
    have c2 := card_targetBad_updateK'_le hπ h2 hh hk hk' hUx
    refine le_trans ?_ ((add_le_add c1 c2).trans_eq (two_mul _).symm)
    unfold exclK'
    refine card_filter_le_add_of fun y hy ↦ ?_
    rw [union_updateK' F hF] at hy
    exact hy.2

/-- A count with `B · 2^240 ≤ 2^512` is a fraction at most `2^-240` of the capacities. -/
theorem frac_le_of_card_le {n B : ℕ} (hn : n ≤ B) (hB : B * 2 ^ 240 ≤ 2 ^ 512) :
    (n : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 240 : ℝ≥0∞)⁻¹ := by
  have h := natCast_div_le_natCast_div (n := n) (m := 2 ^ 512) (p := 1) (q := 2 ^ 240)
    (by positivity) (by rw [mul_one]; exact (Nat.mul_le_mul_right _ hn).trans hB)
  have e : ((2 ^ 240 : ℕ) : ℝ≥0∞) = 2 ^ 240 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e, Nat.cast_one, one_div] at h
  rw [card_keccakCapacity]
  exact h

/-- **The excluded `k` fraction is at most `2^-240`** at `dbGrade F ≤ 2^80`, `dbGrade D ≤ 2^72`,
uniformly in the structural and coverage targets. -/
theorem exclK_frac_le (hπ : PermGood π 18) {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : D.2.1 x = none) (hFg : dbGrade F ≤ 2 ^ 80) (hDg : dbGrade D ≤ 2 ^ 72) :
    (#(exclK π N F str cov d D x) : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 240 : ℝ≥0∞)⁻¹ :=
  frac_le_of_card_le (card_exclK_le hπ hD hx (t := 2 ^ 80 + 2 ^ 72)
    ((size_union_k_le F D).trans (add_le_add hFg hDg))
    ((size_union_k'_le F D).trans (add_le_add hFg hDg))) (by decide +kernel)

/-- **The excluded `k'` fraction is at most `2^-240`** at `dbGrade F ≤ 2^80`, `dbGrade D ≤ 2^72`,
uniformly in the structural and coverage targets. -/
theorem exclK'_frac_le (hπ : PermGood π 18) {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : D.2.2 x = none) (hFg : dbGrade F ≤ 2 ^ 80) (hDg : dbGrade D ≤ 2 ^ 72) :
    (#(exclK' π N F str cov d D x) : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 240 : ℝ≥0∞)⁻¹ :=
  frac_le_of_card_le (card_exclK'_le hπ hD hx (t := 2 ^ 80 + 2 ^ 72)
    ((size_union_h_le F D).trans (add_le_add hFg hDg))
    ((size_union_k_le F D).trans (add_le_add hFg hDg))
    ((size_union_k'_le F D).trans (add_le_add hFg hDg))) (by decide +kernel)

/-! ## `h` cells -/

/-- **Exempt tails at `c`**: if every tail of `union F D` at `c` has no structural target and no
coverage, changing a free `D.h c` to any value keeps an off-event state off the event, at every
actual register and memory. -/
theorem not_mem_shadowBad_updateH {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    (hc : D.1 c = none) (hex : ∀ t, IsTail π (union F D) t c → str t = none ∧ cov t = false)
    (u : Option KeccakRate) (W' : Hw KeccakRate KeccakCapacity) (m' : M) :
    ((Function.update D.1 c u, D.2.1, D.2.2), W', m') ∉
      shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d := by
  rw [mem_shadowBad_iff_keyBad]
  rw [mem_shadowBad_iff_keyBad] at hD
  rintro ⟨hN, hb⟩
  have h1 : union F D ∉ TargetBad π truncate160 str := fun h ↦ hD ⟨hN, .inl h⟩
  have h2 : union F D ∉ TargetBad π (covOut d) (covTgtC cov) := fun h ↦ hD ⟨hN, .inr h⟩
  cases hF : F.1 c with
  | some w =>
    rw [union_updateH_of_hw F hF] at hb
    exact hD ⟨hN, hb⟩
  | none =>
    cases u with
    | none =>
      rw [Function.update_eq_self_iff.2 hc.symm] at hb
      exact hD ⟨hN, hb⟩
    | some v =>
      have hUc : (union F D).h c = none := by
        show (F.1 c).or (D.1 c) = none
        rw [hF, hc]
        rfl
      rw [union_updateH F hF] at hb
      rcases hb with hb | hb
      · exact not_mem_targetBad_updateH_of_exempt h1 hUc (fun t ht ↦ (hex t ht).1) v hb
      · exact not_mem_targetBad_updateH_of_exempt h2 hUc
          (fun t ht ↦ by simp [covTgtC, (hex t ht).2]) v hb

/-- **One exempt tail at `c` suffices** (Good unique tails): if `union F D` has a tail `t0` at `c`
with `str t0 = none` and `cov t0 = false`, changing a free `D.h c` keeps an off-event state off. -/
theorem not_mem_shadowBad_updateH_of_tail {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    (hc : D.1 c = none) {t0 : List KeccakRate} (ht0 : IsTail π (union F D) t0 c)
    (hs : str t0 = none) (hcv : cov t0 = false) (u : Option KeccakRate)
    (W' : Hw KeccakRate KeccakCapacity) (m' : M) :
    ((Function.update D.1 c u, D.2.1, D.2.2), W', m') ∉
      shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d := by
  by_cases hN : dbGrade F ≤ N
  · have hG : Good π (union F D) := by
      by_contra hG
      exact hD (mem_shadowBad_iff_keyBad.2 ⟨hN, .inl (.inl hG)⟩)
    refine not_mem_shadowBad_updateH hD hc (fun t ht ↦ ?_) u W' m'
    obtain rfl := hG.1 c t t0 ht ht0
    exact ⟨hs, hcv⟩
  · exact fun h ↦ hN (mem_shadowBad_iff_keyBad.1 h).1

/-- **A cell hardwired in `F` is invisible**: changing `D.h c` keeps an off-event state off. -/
theorem not_mem_shadowBad_updateH_of_hw {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    {w : KeccakRate} (hF : F.1 c = some w) (u : Option KeccakRate)
    (W' : Hw KeccakRate KeccakCapacity) (m' : M) :
    ((Function.update D.1 c u, D.2.1, D.2.2), W', m') ∉
      shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d := by
  rw [mem_shadowBad_iff_keyBad, union_updateH_of_hw F hF]
  exact fun h ↦ hD (mem_shadowBad_iff_keyBad.2 h)

/-- The excluded `h` set is empty at exempt tails. -/
theorem exclH_eq_empty {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    (hc : D.1 c = none) (hex : ∀ t, IsTail π (union F D) t c → str t = none ∧ cov t = false) :
    exclH π N F str cov d D c = ∅ :=
  filter_false_of_mem fun v _ h ↦
    not_mem_shadowBad_updateH hD hc hex (some v) W m (mem_shadowBad_iff_keyBad.2 h)

/-- The excluded `h` set is empty at one exempt tail. -/
theorem exclH_eq_empty_of_tail {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    (hc : D.1 c = none) {t0 : List KeccakRate} (ht0 : IsTail π (union F D) t0 c)
    (hs : str t0 = none) (hcv : cov t0 = false) : exclH π N F str cov d D c = ∅ :=
  filter_false_of_mem fun v _ h ↦
    not_mem_shadowBad_updateH_of_tail hD hc ht0 hs hcv (some v) W m (mem_shadowBad_iff_keyBad.2 h)

/-- The excluded `h` set is empty at a cell hardwired in `F`. -/
theorem exclH_eq_empty_of_hw {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M}
    (hD : (D, W, m) ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {c : KeccakCapacity}
    {w : KeccakRate} (hF : F.1 c = some w) : exclH π N F str cov d D c = ∅ :=
  filter_false_of_mem fun v _ h ↦
    not_mem_shadowBad_updateH_of_hw hD hF (some v) W m (mem_shadowBad_iff_keyBad.2 h)

end leanSphincs.QuantumGame.Qrpm.ScanTarget

end
