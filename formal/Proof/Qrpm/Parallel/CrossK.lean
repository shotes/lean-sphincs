module

public import Proof.Qrpm.Parallel.Cross

@[expose] public section

/-!
# A fresh `k` row: the sharp short crossing count

§5.4, the `CrossK` count. Start from a short good database `D` (`Good7`), with each table of size
at most `T`, a fresh cell `D.k x = none`, a permutation with `PermGood π 18` and `SparseLines π`.
Setting `D.k x := y` is harmless unless `y` lies in `crossK π D x`: for some short predecessor
capacity `z` the new intermediate pair `π (x, z + y)`

* has its rate in `D.k'` (`18 T` values by `PermGood.rate`),
* has the rate of another point of an occupied line `x'` (at most `8192` per line by
  `SparseLines`, so `8192 T`, grouping the old intermediate pairs by their entering line), or
* shares its rate with `π (x, z' + y)` for another predecessor `z'` (`18 T` by `PermGood.pair`).

With at most `T + 1` short predecessor capacities this is at most `2^16 (T + 1)^2` values
(`card_crossK_le`). Outside `crossK` the short tails are unchanged and `Good7` is kept
(`tail7_update_k_iff`, `good7_update_k`), so the update has no new short reach
(`reach7_update_k`) and stays outside every short target event that `D` avoids, for every output
map and target simultaneously (`not_mem_targetBad7_update_k`).
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge Finset

variable {X Z Y : Type} [AddCommGroup Z] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {D : Dbs X Z} {x : X} {y : Z} {T G : ℕ}

open Classical in
/-- The values `y` of a fresh `k` row at `x` that may create a short tail, a short intermediate
pair of an old rate, or two short intermediate pairs of one rate. -/
noncomputable def crossK (π : Equiv.Perm (X × Z)) (D : Dbs X Z) (x : X) : Finset Z :=
  (tail7Finset π D).biUnion fun z ↦
    ((domK' D).biUnion fun xi ↦ univ.filter fun y ↦ (π (x, z + y)).1 = xi) ∪
      ((domK D).biUnion fun x' ↦ univ.filter fun y ↦
        ∃ b, (x, z + y) ≠ (x', b) ∧ (π (x, z + y)).1 = (π (x', b)).1) ∪
      ((tail7Finset π D).erase z).biUnion fun z' ↦
        univ.filter fun y ↦ (π (x, z + y)).1 = (π (x, z' + y)).1

/-- The `k` crossing count: at most `(T + 1) (G T + 8192 T + G T)` values. -/
theorem card_crossK_le (hD : Good7 π D) (hπ : PermGood π G) (hS : SparseLines π)
    (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) :
    #(crossK π D x) ≤ (T + 1) * (T * G + T * 8192 + T * G) := by
  have hT : #(tail7Finset π D) ≤ T + 1 := (card_tail7Finset_le hD).trans (by omega)
  refine (card_biUnion_le_card_mul _ _ (T * G + T * 8192 + T * G) fun z hz ↦ ?_).trans
    (Nat.mul_le_mul_right _ hT)
  refine (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · exact (card_biUnion_le_card_mul _ _ G fun xi _ ↦
      (card_rate_shift π x xi z).trans_le (hπ.rate x xi)).trans (Nat.mul_le_mul_right _ hk')
  · exact (card_biUnion_le_card_mul _ _ 8192 fun x' _ ↦ card_lineShift_le hS x x' z).trans
      (Nat.mul_le_mul_right _ hk)
  · refine (card_biUnion_le_card_mul _ _ G fun z' hz' ↦ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [card_pair_shift]
      exact hπ.pair _ _ _ fun h ↦ (mem_erase.1 hz').1 (sub_eq_zero.1 (Prod.mk.inj h).2)
    · rw [card_erase_of_mem hz]
      omega

/-- Outside `crossK` every short tail of a fresh `k` row update is an old short tail. -/
theorem tail7_of_update_k (hx : D.k x = none) (hy : y ∉ crossK π D x) {t : List X} {z : Z}
    (h : IsTail π { D with k := Function.update D.k x (some y) } t z) :
    t.length ≤ 7 → Tail7 π D t z := by
  induction h with
  | nil => exact fun _ ↦ ⟨.nil, by simp⟩
  | @snoc t zp xp xi a zi b _ hka hπ' hb ih =>
    intro hl
    simp only [List.length_append, List.length_singleton] at hl
    have ht : Tail7 π D t zp := ih (by omega)
    by_cases hxp : xp = x
    · subst hxp
      obtain rfl : y = a := by simpa using hka
      refine absurd (mem_biUnion.2 ⟨zp, mem_tail7Finset.2 ⟨t, ht⟩, mem_union_left _
        (mem_union_left _ (mem_biUnion.2 ⟨xi, mem_domK'_of_eq hb, mem_filter.2
          ⟨mem_univ y, by rw [hπ']⟩⟩))⟩) hy
    · exact ⟨.snoc ht.1 (by simpa [hxp] using hka) hπ' hb, by simp; omega⟩

/-- Outside `crossK` a fresh `k` row adds no short tail. -/
theorem tail7_update_k_iff (hx : D.k x = none) (hy : y ∉ crossK π D x) (t : List X) (z : Z) :
    Tail7 π { D with k := Function.update D.k x (some y) } t z ↔ Tail7 π D t z :=
  ⟨fun h ↦ tail7_of_update_k hx hy h.1 h.2, fun h ↦ ⟨h.1.mono (extends_update_k hx), h.2⟩⟩

/-- Outside `crossK` the short intermediate pairs of the update are old ones or the new pairs
`π (x, z + y)` of short predecessor capacities `z`. -/
theorem ip7_update_k (hx : D.k x = none) (hy : y ∉ crossK π D x) {s : X × Z}
    (hs : s ∈ IP7 π { D with k := Function.update D.k x (some y) }) :
    s ∈ IP7 π D ∨ ∃ z ∈ tail7Finset π D, π (x, z + y) = s := by
  obtain ⟨t, zp, xp, a, ht, hl, hka, rfl⟩ := hs
  have ht' := ((tail7_update_k_iff hx hy t zp).1 ⟨ht, hl.le⟩).1
  by_cases hxp : xp = x
  · subst hxp
    obtain rfl : y = a := by simpa using hka
    exact .inr ⟨zp, mem_tail7Finset.2 ⟨t, ht', hl.le⟩, rfl⟩
  · exact .inl ⟨t, zp, xp, a, ht', hl, by simpa [hxp] using hka, rfl⟩

/-- Outside `crossK` a fresh `k` row keeps `Good7`. -/
theorem good7_update_k (hD : Good7 π D) (hx : D.k x = none) (hy : y ∉ crossK π D x) :
    Good7 π { D with k := Function.update D.k x (some y) } := by
  have hT := tail7_update_k_iff hx hy
  have cross : ∀ z ∈ tail7Finset π D, ∀ s ∈ IP7 π D, (π (x, z + y)).1 ≠ s.1 := by
    rintro z hz _ ⟨t, zp, xp, a, -, -, hka, rfl⟩ he
    have hne : x ≠ xp := by rintro rfl; simp [hx] at hka
    exact hy (mem_biUnion.2 ⟨z, hz, mem_union_left _ (mem_union_right _ (mem_biUnion.2
      ⟨xp, mem_domK_of_eq hka, mem_filter.2
        ⟨mem_univ _, zp + a, fun h ↦ hne (Prod.mk.inj h).1, he⟩⟩))⟩)
  refine ⟨fun z t t' h h' ↦ hD.1 z t t' ((hT t z).1 h) ((hT t' z).1 h'), fun s hs s' hs' h ↦ ?_⟩
  rcases ip7_update_k hx hy hs with hs | ⟨z, hz, rfl⟩ <;>
    rcases ip7_update_k hx hy hs' with hs' | ⟨z', hz', rfl⟩
  · exact hD.2 s hs s' hs' h
  · exact absurd h.symm (cross z' hz' s hs)
  · exact absurd h (cross z hz s' hs')
  · by_cases hzz : z = z'
    · rw [hzz]
    · exact absurd (mem_biUnion.2 ⟨z, hz, mem_union_right _ (mem_biUnion.2
        ⟨z', mem_erase.2 ⟨Ne.symm hzz, hz'⟩, mem_filter.2 ⟨mem_univ y, h⟩⟩)⟩) hy

/-- Any set of values of a fresh `k` row inside `crossK` has at most `2^16 (T + 1)^2` elements. -/
theorem card_le_crossBound_updateK (hD : Good7 π D) (hπ : PermGood π 18) (hS : SparseLines π)
    (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) {B : Z → Prop} [DecidablePred B]
    (hB : ∀ y, B y → y ∈ crossK π D x) : #(univ.filter B) ≤ crossBound T :=
  ((card_le_card fun y hy ↦ hB y (mem_filter.1 hy).2).trans
    (card_crossK_le hD hπ hS hk hk')).trans (crossK_count_le T)

/-- Outside `crossK` a fresh `k` row is a harmless update. -/
theorem harmless_update_k (hD : Good7 π D) (hx : D.k x = none) (hy : y ∉ crossK π D x) :
    Harmless π D { D with k := Function.update D.k x (some y) } :=
  ⟨extends_update_k hx, rfl, good7_update_k hD hx hy,
    fun t z h ↦ .inl ((tail7_update_k_iff hx hy t z).1 h)⟩

open Classical in
/-- **The `k` port count**: at most `2^16 (T + 1)^2` values of a fresh `k` row give an update that
is not harmless. -/
theorem card_not_harmless_updateK_le (hD : Good7 π D) (hπ : PermGood π 18) (hS : SparseLines π)
    (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) (hx : D.k x = none) :
    #(univ.filter fun y : Z ↦ ¬ Harmless π D { D with k := Function.update D.k x (some y) }) ≤
      crossBound T :=
  card_le_crossBound_updateK hD hπ hS hk hk' fun _ hy ↦
    by_contra fun hy' ↦ hy (harmless_update_k hD hx hy')

section Targets

variable [AddCommGroup X] {out : X → Y}

/-- **No new short output** after a fresh `k` row outside `crossK`. -/
theorem reach7_update_k (hx : D.k x = none) (hy : y ∉ crossK π D x) {t : List X} {w : Y}
    (h : Reach7 π { D with k := Function.update D.k x (some y) } out t w) :
    Reach7 π D out t w :=
  h.of_tails7 (extends_update_k hx) rfl fun t z h ↦ .inl ((tail7_update_k_iff hx hy t z).1 h)

/-- Outside `crossK` a fresh `k` row stays outside every short target event `D` avoids. -/
theorem not_mem_targetBad7_update_k {tgt : List X → Option Y} (hD : D ∉ TargetBad7 π out tgt)
    (hx : D.k x = none) (hy : y ∉ crossK π D x) :
    { D with k := Function.update D.k x (some y) } ∉ TargetBad7 π out tgt := by
  have hD' : ¬ (¬ Good7 π D ∨ _) := hD
  exact (harmless_update_k (not_not.1 (not_or.1 hD').1) hx hy).not_mem_targetBad7 hD

end Targets

section Targets

variable [AddCommGroup X] {Y₁ Y₂ : Type} {out₁ : X → Y₁} {tgt₁ : List X → Option Y₁}
  {out₂ : X → Y₂} {tgt₂ : List X → Option Y₂}

open Classical in
/-- **The `k` port count for both targets jointly**: a fresh `k` row moves a database outside
two short target events into either for at most `2^16 (T + 1)^2` values. -/
theorem card_targetBad7_pair_updateK_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD₁ : D ∉ TargetBad7 π out₁ tgt₁) (hD₂ : D ∉ TargetBad7 π out₂ tgt₂) (hk : D.k.size ≤ T)
    (hk' : D.k'.size ≤ T) (hx : D.k x = none) :
    #(univ.filter fun y : Z ↦ { D with k := Function.update D.k x (some y) } ∈
        TargetBad7 π out₁ tgt₁ ∨
      { D with k := Function.update D.k x (some y) } ∈ TargetBad7 π out₂ tgt₂) ≤
        crossBound T := by
  have hD : ¬ (¬ Good7 π D ∨ _) := hD₁
  refine card_le_crossBound_updateK (x := x) (not_not.1 (not_or.1 hD).1) hπ hS hk hk'
    fun y h ↦ ?_
  by_contra hy
  rcases h with h | h
  · exact not_mem_targetBad7_update_k hD₁ hx hy h
  · exact not_mem_targetBad7_update_k hD₂ hx hy h

open Classical in
/-- The `k` port count for one short target event. -/
theorem card_targetBad7_updateK_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD : D ∉ TargetBad7 π out₁ tgt₁) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T)
    (hx : D.k x = none) :
    #(univ.filter fun y : Z ↦
      { D with k := Function.update D.k x (some y) } ∈ TargetBad7 π out₁ tgt₁) ≤
        crossBound T := by
  have hD' : ¬ (¬ Good7 π D ∨ _) := hD
  refine card_le_crossBound_updateK (x := x) (not_not.1 (not_or.1 hD').1) hπ hS hk hk'
    fun y h ↦ ?_
  by_contra hy
  exact not_mem_targetBad7_update_k hD hx hy h

end Targets

end Quantum.Sponge.Short

end
