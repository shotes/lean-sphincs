module

public import Proof.Qrpm.Parallel.PortBound
public import Proof.Qrpm.Parallel.ShortRate
public import Proof.Qrpm.Parallel.CrossK
public import Proof.Qrpm.Parallel.CrossKPrime
public import Proof.Qrpm.Parallel.ShortEvent

@[expose] public section

/-!
# Port fractions and fresh bounds of the short shadow event

The short shadow event `shadow7 π F str cov d` reads `KeyBad7` (a structural or a coverage short
target event) on the left-biased union `union F D` of the frozen register `F` and the live
databases. Its fresh rates are port specific (§5.1, §5.4):

* **Port `h`** (`card_targetBad7_updateH_le_of_tgt`): in a short good database the only short tail
  of a capacity is unique, so the flipping answers of a fresh `h` cell lie in one translate of the
  fiber of that tail's target: `2^928` structural answers, `covCount d` covered ones, the fraction
  `shortH d = u + price d`.
* **Ports `k`, `k'`** (Cross's `card_targetBad7_pair_updateK_le`, `…K'_le`): one count
  `2^16 (T + 1)^2` for both target events jointly, the fraction `capFrac T`.

Results, with `T` the bound on each table of the union (frozen rows included):

* `portBound_keyBad7`: the port bound of `KeyBad7` below `t` entries per table;
* `portBound_slice_shadow7`: every slice, at every actual hardwire and memory, below `t` live entries
  and with `dbGrade F ≤ NF`: rates `shortH d`, `capFrac (NF + t)`, `capFrac (NF + t)`; rows masked by
  `F` cost nothing (`PortBound.lift`);
* `freshBound_slice_shadow7`: the common rate `shortRate (NF + t) d`;
  `freshBound_slice_shadow7_ceil`: for `NF + t + 1 ≤ 2^156` the common rate
  `shortCeil d = u + price d + 2^-168`; `freshBound_slice_shadow7_judge`: the terminal keep-reads at
  `NF = 2^79` and `judgeCeil + 1 = 2^155 + 3 · 920 + 1`;
* `card_filter_updK_shadow7_le`, `card_filter_updK'_shadow7_le`: the scan counts of a fresh live
  `k`, `k'` row of a state outside the event, `crossBound (NF + ND)` for `dbGrade F ≤ NF` and live
  grade at most `ND`.
-/

open Finset
open scoped ENNReal

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge
open Quantum.Qrom (Bits)
open leanSphincs.QuantumGame.Qrpm.Event (card_filter_le_add natCast_div_le_add size_or_le)

/-! ## A fresh `h` row of a short target event -/

section Generic

variable {X Z Y : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {π : Equiv.Perm (X × Z)} {out : X → Y}

omit [Fintype Z] [DecidableEq X] in
open scoped Classical in
/-- **A fresh `h` row of a short target event**: outside the event, the flipping answers of an
empty `h` cell lie in one translate of the fiber of the target of the cell's unique short tail. -/
theorem card_targetBad7_updateH_le_of_tgt [DecidableEq Y] {tgt : List X → Option Y} {Fb : ℕ}
    (hF : ∀ t y, tgt t = some y → #(univ.filter fun x ↦ out x = y) ≤ Fb) {D : Dbs X Z}
    (hD : D ∉ TargetBad7 π out tgt) {z : Z} (hz : D.h z = none) :
    #(univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ TargetBad7 π out tgt) ≤ Fb := by
  obtain ⟨hG, hT⟩ := not_mem_targetBad7_iff.1 hD
  have key : ∀ u, ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈
      TargetBad7 π out tgt →
      ∃ s xi y, IsHeadTail π D s z xi ∧ s.length ≤ 7 ∧ tgt s = some y ∧ y = out (xi + u) := by
    rintro u (h | ⟨s, y, hs, hr, hl⟩)
    · exact absurd ((good7_update_h_iff _).2 hG) h
    rcases (reaches_updateH_iff hz).1 hr with hr | ⟨xi, hi, he⟩
    · exact absurd ⟨hr, hl⟩ (hT s y hs)
    · exact ⟨s, xi, y, hi, hl, hs, he⟩
  rcases (univ.filter fun u : X ↦ ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈
      TargetBad7 π out tgt).eq_empty_or_nonempty with he | ⟨u0, hu0⟩
  · simp [he]
  obtain ⟨s0, xi0, y0, hi0, hl0, hs0, -⟩ := key u0 (mem_filter.1 hu0).2
  have hsub : ∀ u ∈ (univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ TargetBad7 π out tgt),
      out (xi0 + u) = y0 := by
    intro u hu
    obtain ⟨s, xi, y, hi, hl, hs, he⟩ := key u (mem_filter.1 hu).2
    obtain rfl := hG.tail7_unique ⟨hi.isTail, hl⟩ ⟨hi0.isTail, hl0⟩
    obtain rfl := (hi.unique hi0).2
    obtain rfl := Option.some_injective _ (hs.symm.trans hs0)
    exact he.symm
  exact (card_le_card_of_injOn (xi0 + ·) (fun u hu ↦ by simp [hsub u hu])
    fun _ _ _ _ he ↦ add_left_cancel he).trans (hF s0 y0 hs0)

variable {Y₁ Y₂ : Type} [DecidableEq Y₁] [DecidableEq Y₂] {out₁ : X → Y₁}
  {tgt₁ : List X → Option Y₁} {out₂ : X → Y₂} {tgt₂ : List X → Option Y₂}

/-- The union of two short target events. -/
def TargetBad7Pair (π : Equiv.Perm (X × Z)) (out₁ : X → Y₁) (tgt₁ : List X → Option Y₁)
    (out₂ : X → Y₂) (tgt₂ : List X → Option Y₂) : Set (Dbs X Z) :=
  {U | U ∈ TargetBad7 π out₁ tgt₁ ∨ U ∈ TargetBad7 π out₂ tgt₂}

open scoped Classical in
/-- **The port bound of two short target events**, below `t` entries per table: the `h` fibers
add, the capacity count is paid once (`2^16 t^2`-type count `crossBound t`). -/
theorem portBound_targetBad7Pair (hπ : PermGood π 18) (hS : SparseLines π) {F₁ F₂ : ℕ}
    (hF₁ : ∀ t y, tgt₁ t = some y → #(univ.filter fun x ↦ out₁ x = y) ≤ F₁)
    (hF₂ : ∀ t y, tgt₂ t = some y → #(univ.filter fun x ↦ out₂ x = y) ≤ F₂) (t : ℕ) :
    PortBound (TargetBad7Pair π out₁ tgt₁ out₂ tgt₂) t
      ((F₁ : ℝ≥0∞) / Fintype.card X + (F₂ : ℝ≥0∞) / Fintype.card X)
      ((crossBound t : ℝ≥0∞) / Fintype.card Z) ((crossBound t : ℝ≥0∞) / Fintype.card Z) where
  h D hD _ _ _ z hz := by
    have h₁ : D ∉ TargetBad7 π out₁ tgt₁ := fun h ↦ hD (.inl h)
    have h₂ : D ∉ TargetBad7 π out₂ tgt₂ := fun h ↦ hD (.inr h)
    refine (natCast_div_le_add _ ((card_filter_le_add fun _ hu ↦ hu).trans
      (Nat.add_le_add (card_targetBad7_updateH_le_of_tgt hF₁ h₁ hz)
        (card_targetBad7_updateH_le_of_tgt hF₂ h₂ hz)))).trans le_rfl
  k D hD _ hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (card_le_card fun y hy ↦ by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_targetBad7_pair_updateK_le hπ hS (fun h ↦ hD (.inl h)) (fun h ↦ hD (.inr h)) hk.le
        hk'.le hx)
  k' D hD hh hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (card_le_card fun y hy ↦ by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_targetBad7_pair_updateK'_le hπ hS (fun h ↦ hD (.inl h)) (fun h ↦ hD (.inr h)) hh.le
        hk.le hk'.le hx)

end Generic

/-! ## The short shadow event at Keccak sizes -/

section Keccak

variable [leanSphincs.Params] {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset leanSphincs.Security.ForsPrice.View}

/-- `KeyBad7` as a set of triples. -/
def keyBad7Set (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 160)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) : Set (Dbs KeccakRate KeccakCapacity) :=
  {U | KeyBad7 π str cov d U}

theorem keyBad7Set_eq : keyBad7Set π str cov d = TargetBad7Pair π truncate160 str
    (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
    (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov) :=
  rfl

/-- The structural answers and the covered answers are the fraction `u + price d`. -/
theorem shortH_eq (d : Multiset leanSphincs.Security.ForsPrice.View) :
    ((2 ^ 928 : ℕ) : ℝ≥0∞) / Fintype.card KeccakRate +
        (leanSphincs.QuantumGame.Qrpm.Event.covCount d : ℝ≥0∞) / Fintype.card KeccakRate =
      shortH d := by
  rw [leanSphincs.QuantumGame.Qrpm.Event.covCount_div_eq_price, shortH, card_keccakRate]
  congr 1
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 1088 = 2 ^ 928 * 2 ^ 160 by
      rw [← pow_add], ← one_div, ← ENNReal.mul_div_mul_left 1 (2 ^ 160 : ℝ≥0∞)
        (c := (2 : ℝ≥0∞) ^ 928) (by positivity) (by simp), mul_one]

open scoped Classical in
/-- **The port bound of `KeyBad7`** below `t` entries per table: `u + price d` for `h`, `c(t)` for
`k` and `k'`. -/
theorem portBound_keyBad7 (hπ : PermGood π 18) (hS : SparseLines π)
    (str : List KeccakRate → Option (Bits 160)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) (t : ℕ) :
    PortBound (keyBad7Set π str cov d) t (shortH d) (capFrac t) (capFrac t) := by
  have h := portBound_targetBad7Pair (π := π) (out₁ := truncate160) (tgt₁ := str)
    (out₂ := leanSphincs.QuantumGame.Qrpm.Event.covOut d)
    (tgt₂ := leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov) hπ hS (F₁ := 2 ^ 928)
    (F₂ := leanSphincs.QuantumGame.Qrpm.Event.covCount d)
    (fun _ y _ ↦ (card_truncate160_fiber y).le) (fun t y hy ↦ by
      obtain ⟨-, rfl⟩ := covTgtC_eq_some_iff.1 hy
      exact le_rfl) t
  rw [shortH_eq, ← capFrac_eq_div_card] at h
  exact h.congr keyBad7Set_eq

variable [DecidablePred (· ∈ shadow7 (M := M) π F str cov d)]

/-- **The port bound of every slice of the short shadow event**, at every actual hardwire `W` and
memory `m`: below `t` live entries per table and with `dbGrade F ≤ NF`, the union has fewer than
`NF + t` entries per table; rates `u + price d` (port `h`) and `c(NF + t)` (ports `k`, `k'`). -/
theorem portBound_slice_shadow7 (hπ : PermGood π 18) (hS : SparseLines π) {NF : ℕ}
    (hF : dbGrade F ≤ NF) (t : ℕ) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    PortBound (slice (shadow7 (M := M) π F str cov d) W m) t (shortH d) (capFrac (NF + t))
      (capFrac (NF + t)) := by
  classical
  have h := PortBound.lift (S := keyBad7Set π str cov d) (F := F) (t := t) hF
    (portBound_keyBad7 hπ hS str cov d (NF + t))
  exact h.congr (Set.ext fun _ ↦ Iff.rfl)

/-- **The fresh bound of every slice**, common rate `u + price d + c(NF + t)`. -/
theorem freshBound_slice_shadow7 (hπ : PermGood π 18) (hS : SparseLines π) {NF : ℕ}
    (hF : dbGrade F ≤ NF) (t : ℕ) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    FreshBound (slice (shadow7 (M := M) π F str cov d) W m) t (shortRate (NF + t) d) :=
  (portBound_slice_shadow7 hπ hS hF t W m).freshBound (shortH_le_shortRate _)
    (capFrac_le_shortRate _) (capFrac_le_shortRate _)

/-- **At certificate grades** `NF + t + 1 ≤ 2^156`: the common rate `u + price d + 2^-168`. -/
theorem freshBound_slice_shadow7_ceil (hπ : PermGood π 18) (hS : SparseLines π) {NF t : ℕ}
    (hF : dbGrade F ≤ NF) (ht : NF + t + 1 ≤ 2 ^ 156) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    FreshBound (slice (shadow7 (M := M) π F str cov d) W m) t (shortCeil d) :=
  (portBound_slice_shadow7 hπ hS hF t W m).freshBound shortH_le_shortCeil
    ((capFrac_le_inv168 ht).trans le_add_self) ((capFrac_le_inv168 ht).trans le_add_self)

/-- **The terminal keep-reads**: frozen rows at most `2^79`, budget grade `2^155` plus `3 · 920`
reads, one fresh cell: the common rate `u + price d + 2^-168` below `judgeCeil + 1` entries. -/
theorem freshBound_slice_shadow7_judge (hπ : PermGood π 18) (hS : SparseLines π)
    (hF : dbGrade F ≤ 2 ^ 79) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    FreshBound (slice (shadow7 (M := M) π F str cov d) W m) (judgeCeil + 1) (shortCeil d) :=
  freshBound_slice_shadow7_ceil hπ hS hF judgeCeil_room W m

/-- The port bound below `judgeCeil + 1` entries, with the capacity rates `2^-184`. -/
theorem portBound_slice_shadow7_judge (hπ : PermGood π 18) (hS : SparseLines π)
    (hF : dbGrade F ≤ 2 ^ 79) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    PortBound (slice (shadow7 (M := M) π F str cov d) W m) (judgeCeil + 1) (shortH d)
      (2 ^ 184 : ℝ≥0∞)⁻¹ (2 ^ 184 : ℝ≥0∞)⁻¹ :=
  (portBound_slice_shadow7 hπ hS hF _ W m).mono le_rfl le_rfl (capFrac_le judgeCeil_room)
    (capFrac_le judgeCeil_room)

end Keccak

/-! ## Scan counts of a fresh live capacity row -/

section ScanGeneric

variable {X Z Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)} {out₁ : X → Y₁}
  {tgt₁ : List X → Option Y₁} {out₂ : X → Y₂} {tgt₂ : List X → Option Y₂} {F : Hw X Z}

private theorem sizes_union_le {D : DbReg X Z} {NF ND : ℕ} (hF : dbGrade F ≤ NF)
    (hD : dbGrade D ≤ ND) :
    (union F D).h.size ≤ NF + ND ∧ (union F D).k.size ≤ NF + ND ∧
      (union F D).k'.size ≤ NF + ND := by
  simp only [dbGrade, max_le_iff] at hF hD
  exact ⟨(size_or_le F.1 D.1).trans (Nat.add_le_add hF.1 hD.1),
    (size_or_le F.2.1 D.2.1).trans (Nat.add_le_add hF.2.1 hD.2.1),
    (size_or_le F.2.2 D.2.2).trans (Nat.add_le_add hF.2.2 hD.2.2)⟩

open scoped Classical in
/-- **A fresh live `k` row read through the union**: outside two short target events, at most
`crossBound (NF + ND)` answers enter either, for `dbGrade F ≤ NF` and live grade at most `ND`; a
row masked by `F` lets none enter. -/
theorem card_filter_union_updateK_pair_le (hπ : PermGood π 18) (hS : SparseLines π)
    {D : DbReg X Z} (hD : union F D ∉ TargetBad7Pair π out₁ tgt₁ out₂ tgt₂) {x : X}
    (hx : D.2.1 x = none) {NF ND : ℕ} (hFg : dbGrade F ≤ NF) (hDg : dbGrade D ≤ ND) :
    #(univ.filter fun b : Z ↦ union F (D.1, Function.update D.2.1 x (some b), D.2.2) ∈
      TargetBad7Pair π out₁ tgt₁ out₂ tgt₂) ≤ crossBound (NF + ND) := by
  refine (card_filter_union_updateK_le (P := (· ∈ TargetBad7Pair π out₁ tgt₁ out₂ tgt₂)) D
    (x := x) hD).trans ?_
  split_ifs with hW
  · obtain ⟨-, hk, hk'⟩ := sizes_union_le (D := D) hFg hDg
    have hUx : (union F D).k x = none := by
      change (F.2.1 x).or (D.2.1 x) = none
      rw [hW, hx]
      rfl
    exact (card_le_card fun b hb ↦ by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb).trans
      (card_targetBad7_pair_updateK_le hπ hS (fun h ↦ hD (.inl h)) (fun h ↦ hD (.inr h)) hk
        hk' hUx)
  · exact Nat.zero_le _

open scoped Classical in
/-- **A fresh live `k'` row read through the union**: at most `crossBound (NF + ND)` answers. -/
theorem card_filter_union_updateK'_pair_le (hπ : PermGood π 18) (hS : SparseLines π)
    {D : DbReg X Z} (hD : union F D ∉ TargetBad7Pair π out₁ tgt₁ out₂ tgt₂) {x : X}
    (hx : D.2.2 x = none) {NF ND : ℕ} (hFg : dbGrade F ≤ NF) (hDg : dbGrade D ≤ ND) :
    #(univ.filter fun b : Z ↦ union F (D.1, D.2.1, Function.update D.2.2 x (some b)) ∈
      TargetBad7Pair π out₁ tgt₁ out₂ tgt₂) ≤ crossBound (NF + ND) := by
  refine (card_filter_union_updateK'_le (P := (· ∈ TargetBad7Pair π out₁ tgt₁ out₂ tgt₂)) D
    (x := x) hD).trans ?_
  split_ifs with hW
  · obtain ⟨hh, hk, hk'⟩ := sizes_union_le (D := D) hFg hDg
    have hUx : (union F D).k' x = none := by
      change (F.2.2 x).or (D.2.2 x) = none
      rw [hW, hx]
      rfl
    exact (card_le_card fun b hb ↦ by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb).trans
      (card_targetBad7_pair_updateK'_le hπ hS (fun h ↦ hD (.inl h)) (fun h ↦ hD (.inr h)) hh
        hk hk' hUx)
  · exact Nat.zero_le _

end ScanGeneric

section Scan

variable [leanSphincs.Params] {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset leanSphincs.Security.ForsPrice.View}

open scoped Classical in
/-- **The scan count of a fresh live `k` row**: from a state outside the short shadow event, at
most `crossBound (NF + ND)` answers enter it, for `dbGrade F ≤ NF` and live grade at most `ND`.
A row masked by `F` lets none enter. -/
theorem card_filter_updK_shadow7_le (hπ : PermGood π 18) (hS : SparseLines π)
    {s : HwReg KeccakRate KeccakCapacity M} (hs : s ∉ shadow7 π F str cov d) {x : KeccakRate}
    (hx : s.1.2.1 x = none) {NF ND : ℕ} (hFg : dbGrade F ≤ NF) (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : KeccakCapacity ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈
        shadow7 π F str cov d) ≤ crossBound (NF + ND) :=
  (card_le_card (monotone_filter_right _ fun _ _ h ↦ h)).trans
    (card_filter_union_updateK_pair_le hπ hS (D := s.1) hs hx hFg hDg)

open scoped Classical in
/-- **The scan count of a fresh live `k'` row**: at most `crossBound (NF + ND)` answers. -/
theorem card_filter_updK'_shadow7_le (hπ : PermGood π 18) (hS : SparseLines π)
    {s : HwReg KeccakRate KeccakCapacity M} (hs : s ∉ shadow7 π F str cov d) {x : KeccakRate}
    (hx : s.1.2.2 x = none) {NF ND : ℕ} (hFg : dbGrade F ≤ NF) (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : KeccakCapacity ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈
        shadow7 π F str cov d) ≤ crossBound (NF + ND) :=
  (card_le_card (monotone_filter_right _ fun _ _ h ↦ h)).trans
    (card_filter_union_updateK'_pair_le hπ hS (D := s.1) hs hx hFg hDg)

end Scan

/-! ## The ledger instance `B7` -/

section Book

open leanSphincs leanSphincs.QuantumGame leanSphincs.QuantumGame.Qrpm
open Spec Private StaticWave Paths Core
open GraphRuntime.Staged.Pruning (Store)

variable {M : Type} {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {P : Word}
  {T : Table} {y : @Round p.params → QuantumBridge.X} {f : JointKey}
  {t : SpongeKeys QuantumBridge.X QuantumBridge.Z} {j : @Journal p.params}
  {d : Multiset (@Security.ForsPrice.View p.params)}

open scoped Classical in
/-- **The scan count of a fresh live `k` row of `B7`**: at most `crossBound (2^79 + ND)` answers
for live grade at most `ND`. -/
theorem card_filter_updK_bad7_le (hπ : PermGood π 18) (hS : SparseLines π) {s : Store p M}
    (hs : s ∉ bad7 (M := M) π p P T y f t j d) {x : QuantumBridge.X} (hx : s.1.2.1 x = none)
    {ND : ℕ} (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : QuantumBridge.Z ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈
        bad7 (M := M) π p P T y f t j d) ≤ crossBound (2 ^ 79 + ND) :=
  letI := p.params
  card_filter_updK_shadow7_le hπ hS hs hx dbGrade_startHw_le hDg

open scoped Classical in
/-- **The scan count of a fresh live `k'` row of `B7`**: at most `crossBound (2^79 + ND)`
answers for live grade at most `ND`. -/
theorem card_filter_updK'_bad7_le (hπ : PermGood π 18) (hS : SparseLines π) {s : Store p M}
    (hs : s ∉ bad7 (M := M) π p P T y f t j d) {x : QuantumBridge.X} (hx : s.1.2.2 x = none)
    {ND : ℕ} (hDg : dbGrade s.1 ≤ ND) :
    #(univ.filter fun b : QuantumBridge.Z ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈
        bad7 (M := M) π p P T y f t j d) ≤ crossBound (2 ^ 79 + ND) :=
  letI := p.params
  card_filter_updK'_shadow7_le hπ hS hs hx dbGrade_startHw_le hDg


variable [DecidablePred (· ∈ bad7 (M := M) π p P T y f t j d)]

/-- **The port bound of every slice of `B7`** below `n` live entries per table: `u + price d` for
`h`, `c(2^79 + n)` for `k` and `k'` (`startHw` has grade at most `2^79`). -/
theorem portBound_slice_bad7 (hπ : PermGood π 18) (hS : SparseLines π) (n : ℕ)
    (W : Hw QuantumBridge.X QuantumBridge.Z) (m : Finset (@Joint.Coord p.params) × M) :
    PortBound (slice (bad7 (M := M) π p P T y f t j d) W m) n (letI := p.params; shortH d)
      (capFrac (2 ^ 79 + n)) (capFrac (2 ^ 79 + n)) :=
  letI := p.params
  portBound_slice_shadow7 hπ hS dbGrade_startHw_le n W m

/-- **The fresh bound of every slice of `B7`** at certificate grades `2^79 + n + 1 ≤ 2^156`: the
common rate `u + price d + 2^-168`. -/
theorem freshBound_slice_bad7_ceil (hπ : PermGood π 18) (hS : SparseLines π) {n : ℕ}
    (hn : 2 ^ 79 + n + 1 ≤ 2 ^ 156) (W : Hw QuantumBridge.X QuantumBridge.Z)
    (m : Finset (@Joint.Coord p.params) × M) :
    FreshBound (slice (bad7 (M := M) π p P T y f t j d) W m) n (letI := p.params; shortCeil d) :=
  letI := p.params
  freshBound_slice_shadow7_ceil hπ hS dbGrade_startHw_le hn W m

/-- **The terminal keep-reads of `B7`**: below `judgeCeil + 1 = 2^155 + 3 · 920 + 1` entries, the
common rate `u + price d + 2^-168`. -/
theorem freshBound_slice_bad7_judge (hπ : PermGood π 18) (hS : SparseLines π)
    (W : Hw QuantumBridge.X QuantumBridge.Z) (m : Finset (@Joint.Coord p.params) × M) :
    FreshBound (slice (bad7 (M := M) π p P T y f t j d) W m) (judgeCeil + 1)
      (letI := p.params; shortCeil d) :=
  freshBound_slice_bad7_ceil hπ hS judgeCeil_room W m

end Book

end Quantum.Sponge.Short

end
