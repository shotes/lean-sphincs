module

public import Proof.Qrpm.Parallel.Cross

@[expose] public section

/-!
# A fresh `k'` row: the sharp short crossing count

§5.4, the `CrossKPrime` count. Start from a short good database `D` (`Good7`), with each table
of size at most `T`, a fresh cell `D.k' ξ = none`, a permutation with `PermGood π 18` and
`SparseLines π`. If no short intermediate pair has rate `ξ`, setting `D.k' ξ := y` adds no short
tail at all. Otherwise the short intermediate pair `(ξ, ζ)` is unique, the new capacity is
`c = ζ + y`, and the update is harmless unless `y` lies in `crossAt π D ξ ζ`:

* `c` already has a short tail or an `h` row (`2 T + 1` values);
* for an occupied `xp`, the next intermediate pair `π (xp, c + D.k xp)` has its rate in `D.k'` or
  at `ξ` (`18 (T + 1)` per `xp`, by `PermGood.rate`), or at the rate of another point of an
  occupied line (at most `8192` per line by `SparseLines`; for the same line the input differs as
  `c` is new);
* two of these next pairs, at distinct `xp`, share a rate (`18 T^2` by `PermGood.pair`).

Together at most `2^16 (T + 1)^2` values (`card_crossK'_le`). Outside them the only new short tail
ends at `c`, where `D.h` is empty, and `Good7` is kept (`tail7_update_k'_iff`, `good7_update_k'`),
so no short output is new (`reach7_update_k'`) and the update stays outside every short target
event that `D` avoids (`not_mem_targetBad7_update_k'`).
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge Finset

variable {X Z Y : Type} [AddCommGroup Z] [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  {π : Equiv.Perm (X × Z)} {D : Dbs X Z} {ξ : X} {ζ y : Z} {T G : ℕ}

open Classical in
/-- The values `y` of a fresh `k'` row at `ξ` to avoid, given the short intermediate pair
`(ξ, ζ)`: the new capacity `ζ + y` has a short tail or an `h` row, a next intermediate pair
`π (xp, ζ + D.k xp + y)` has its rate in `D.k'` or at `ξ`, or at the rate of another point of an
occupied line, or two next pairs share a rate. -/
noncomputable def crossAt (π : Equiv.Perm (X × Z)) (D : Dbs X Z) (ξ : X) (ζ : Z) : Finset Z :=
  (univ.filter fun y ↦ ζ + y ∈ tail7Finset π D) ∪
    (univ.filter fun y ↦ (D.h (ζ + y)).isSome) ∪
    ((domK D).biUnion fun xp ↦ (insert ξ (domK' D)).biUnion fun r ↦
      univ.filter fun y ↦ (π (xp, ζ + (D.k xp).getD 0 + y)).1 = r) ∪
    ((domK D).biUnion fun xp ↦ (domK D).biUnion fun x'' ↦ univ.filter fun y ↦
      ∃ b, (xp, ζ + (D.k xp).getD 0 + y) ≠ (x'', b) ∧
        (π (xp, ζ + (D.k xp).getD 0 + y)).1 = (π (x'', b)).1) ∪
    ((domK D).biUnion fun x1 ↦ ((domK D).erase x1).biUnion fun x2 ↦ univ.filter fun y ↦
      (π (x1, ζ + (D.k x1).getD 0 + y)).1 = (π (x2, ζ + (D.k x2).getD 0 + y)).1)

open Classical in
/-- The values `y` of a fresh `k'` row at `ξ` to avoid: empty if no short intermediate pair has
rate `ξ`, else `crossAt` of the (unique) one. -/
noncomputable def crossK' (π : Equiv.Perm (X × Z)) (D : Dbs X Z) (ξ : X) : Finset Z :=
  if h : ∃ ζ, (ξ, ζ) ∈ IP7 π D then crossAt π D ξ h.choose else ∅

/-- What `y ∉ crossAt π D ξ ζ` provides. -/
theorem not_mem_crossAt (hy : y ∉ crossAt π D ξ ζ) :
    ζ + y ∉ tail7Finset π D ∧ D.h (ζ + y) = none ∧
      (∀ xp a, D.k xp = some a → ∀ r ∈ insert ξ (domK' D), (π (xp, ζ + a + y)).1 ≠ r) ∧
      (∀ xp a, D.k xp = some a → ∀ x'' b, x'' ∈ domK D → (xp, ζ + a + y) ≠ (x'', b) →
        (π (xp, ζ + a + y)).1 ≠ (π (x'', b)).1) ∧
      ∀ x1 a1 x2 a2, D.k x1 = some a1 → D.k x2 = some a2 →
        (π (x1, ζ + a1 + y)).1 = (π (x2, ζ + a2 + y)).1 → x1 = x2 := by
  simp only [crossAt, mem_union, not_or] at hy
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hy
  refine ⟨fun h ↦ h1 (mem_filter.2 ⟨mem_univ y, h⟩),
    Option.not_isSome_iff_eq_none.1 fun h ↦ h2 (mem_filter.2 ⟨mem_univ y, h⟩),
    fun xp a hka r hr he ↦ h3 (mem_biUnion.2 ⟨xp, mem_domK_of_eq hka, mem_biUnion.2
      ⟨r, hr, mem_filter.2 ⟨mem_univ y, by rw [hka, Option.getD_some]; exact he⟩⟩⟩),
    fun xp a hka x'' b hx'' hne he ↦ h4 (mem_biUnion.2 ⟨xp, mem_domK_of_eq hka, mem_biUnion.2
      ⟨x'', hx'', mem_filter.2 ⟨mem_univ y, b, by rw [hka, Option.getD_some]; exact ⟨hne, he⟩⟩⟩⟩),
    fun x1 a1 x2 a2 h1' h2' he ↦ by_contra fun hne ↦ h5 (mem_biUnion.2 ⟨x1, mem_domK_of_eq h1',
      mem_biUnion.2 ⟨x2, mem_erase.2 ⟨Ne.symm hne, mem_domK_of_eq h2'⟩, mem_filter.2
        ⟨mem_univ y, by rw [h1', h2', Option.getD_some, Option.getD_some]; exact he⟩⟩⟩)⟩

/-- The count of `crossAt`: `(T + 1) + T + T (T + 1) G + T (8192 T) + T (T G)`. -/
theorem card_crossAt_le (hD : Good7 π D) (hπ : PermGood π G) (hS : SparseLines π)
    (hh : D.h.size ≤ T) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) (ξ : X) (ζ : Z) :
    #(crossAt π D ξ ζ) ≤ (T + 1) + T + T * ((T + 1) * G) + T * (T * 8192) + T * (T * G) := by
  have hK : #(domK D) ≤ T := hk
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)) ?_)) ?_)) ?_)
  · refine (card_filter_add_left ζ (· ∈ tail7Finset π D)).trans_le
      ((card_le_card fun y hy ↦ (mem_filter.1 hy).2).trans ?_)
    exact (card_tail7Finset_le hD).trans (by omega)
  · exact (card_filter_add_left ζ fun z ↦ (D.h z).isSome).trans_le hh
  · refine (card_biUnion_le_card_mul _ _ ((T + 1) * G) fun xp _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ hK)
    refine (card_biUnion_le_card_mul _ _ G fun r _ ↦
      (card_rate_shift π xp r _).trans_le (hπ.rate xp r)).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hk' 1)
  · refine (card_biUnion_le_card_mul _ _ (T * 8192) fun xp _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ hK)
    exact (card_biUnion_le_card_mul _ _ 8192 fun x'' _ ↦ card_lineShift_le hS xp x'' _).trans
      (Nat.mul_le_mul_right _ hK)
  · refine (card_biUnion_le_card_mul _ _ (T * G) fun x1 _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ hK)
    refine (card_biUnion_le_card_mul _ _ G fun x2 hx2 ↦ ?_).trans
      (Nat.mul_le_mul_right _ (card_erase_le.trans hK))
    rw [card_pair_shift]
    exact hπ.pair _ _ _ fun h ↦ (mem_erase.1 hx2).1 (Prod.mk.inj h).1.symm

/-- The `k'` crossing count. -/
theorem card_crossK'_le (hD : Good7 π D) (hπ : PermGood π G) (hS : SparseLines π)
    (hh : D.h.size ≤ T) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) (ξ : X) :
    #(crossK' π D ξ) ≤ (T + 1) + T + T * ((T + 1) * G) + T * (T * 8192) + T * (T * G) := by
  rw [crossK']
  split_ifs
  · exact card_crossAt_le hD hπ hS hh hk hk' ξ _
  · simp

/-! ## Without a short intermediate pair at `ξ` -/

/-- If no short intermediate pair has rate `ξ`, every short tail of the update is old. -/
theorem tail7_of_update_k'_of_forall (hx' : D.k' ξ = none) (h : ∀ ζ, (ξ, ζ) ∉ IP7 π D)
    {t : List X} {z : Z} (ht : IsTail π { D with k' := Function.update D.k' ξ (some y) } t z) :
    t.length ≤ 7 → Tail7 π D t z := by
  induction ht with
  | nil => exact fun _ ↦ ⟨.nil, by simp⟩
  | @snoc t zp xp xi a zi b _ hka hπ' hb ih =>
    intro hl
    simp only [List.length_append, List.length_singleton] at hl
    have ht : Tail7 π D t zp := ih (by omega)
    by_cases hxi : xi = ξ
    · subst hxi
      exact absurd (hπ' ▸ mem_IP7 ht.1 (by omega) hka) (h zi)
    · exact ⟨.snoc ht.1 hka hπ' (by simpa [hxi] using hb), by simp; omega⟩

theorem tail7_update_k'_iff_of_forall (hx' : D.k' ξ = none) (h : ∀ ζ, (ξ, ζ) ∉ IP7 π D)
    (t : List X) (z : Z) :
    Tail7 π { D with k' := Function.update D.k' ξ (some y) } t z ↔ Tail7 π D t z :=
  ⟨fun ht ↦ tail7_of_update_k'_of_forall hx' h ht.1 ht.2,
    fun ht ↦ ⟨ht.1.mono (extends_update_k' hx'), ht.2⟩⟩

theorem good7_update_k'_of_forall (hD : Good7 π D) (hx' : D.k' ξ = none)
    (h : ∀ ζ, (ξ, ζ) ∉ IP7 π D) :
    Good7 π { D with k' := Function.update D.k' ξ (some y) } := by
  have hT := tail7_update_k'_iff_of_forall (y := y) hx' h
  have hip : IP7 π { D with k' := Function.update D.k' ξ (some y) } ⊆ IP7 π D := by
    rintro s ⟨t, zp, xp, a, ht, hl, hka, rfl⟩
    exact mem_IP7 ((hT t zp).1 ⟨ht, hl.le⟩).1 hl hka
  exact ⟨fun z t t' h h' ↦ hD.1 z t t' ((hT t z).1 h) ((hT t' z).1 h'),
    fun s hs s' hs' ↦ hD.2 s (hip hs) s' (hip hs')⟩

/-! ## Through the short intermediate pair `(ξ, ζ)` -/

section Through

variable {t0 : List X} {zp0 : Z} {xp0 : X} {a0 : Z}

/-- Outside `crossAt`, every short tail of the update is old or is `t0 ++ [xp0]` reaching
`ζ + y`: a first use of the new row passes through the unique short pair `(ξ, ζ)`, and no next
round leaves the new capacity, since its next intermediate rates avoid `D.k'` and `ξ`. -/
theorem tail7_of_update_k' (hD : Good7 π D) (ht0 : IsTail π D t0 zp0) (hl0 : t0.length < 7)
    (hk0 : D.k xp0 = some a0) (hπ0 : π (xp0, zp0 + a0) = (ξ, ζ)) (hy : y ∉ crossAt π D ξ ζ)
    {t : List X} {z : Z} (ht : IsTail π { D with k' := Function.update D.k' ξ (some y) } t z) :
    t.length ≤ 7 → Tail7 π D t z ∨ (t = t0 ++ [xp0] ∧ z = ζ + y) := by
  obtain ⟨-, -, hrate, -, -⟩ := not_mem_crossAt hy
  induction ht with
  | nil => exact fun _ ↦ .inl ⟨.nil, by simp⟩
  | @snoc t zp xp xi a zi b _ hka hπ' hb ih =>
    intro hl
    simp only [List.length_append, List.length_singleton] at hl
    rcases ih (by omega) with ht | ⟨rfl, rfl⟩
    · by_cases hxi : xi = ξ
      · subst hxi
        obtain rfl : y = b := by simpa using hb
        have hzz : zi = ζ := congrArg Prod.snd
          (hD.2 (xi, zi) (hπ' ▸ mem_IP7 ht.1 (by omega) hka) (xi, ζ) (hπ0 ▸ mem_IP7 ht0 hl0 hk0)
            rfl)
        subst hzz
        obtain ⟨rfl, he⟩ := Prod.mk.inj (π.injective (hπ'.trans hπ0.symm))
        obtain rfl : a = a0 := Option.some.inj (hka.symm.trans hk0)
        obtain rfl := add_right_cancel he
        exact .inr ⟨by rw [hD.1 _ _ _ ht ⟨ht0, hl0.le⟩], rfl⟩
      · exact .inl ⟨.snoc ht.1 hka hπ' (by simpa [hxi] using hb), by simp; omega⟩
    · exfalso
      have hr : xi ∈ insert ξ (domK' D) := by
        by_cases hxi : xi = ξ
        · exact hxi ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (mem_domK'_of_eq (by simpa [hxi] using hb))
      exact hrate xp a hka xi hr (by rw [add_right_comm, hπ'])

/-- Outside `crossAt` the short tails of the update are the old ones and the one new tail
`t0 ++ [xp0]` of `ζ + y` through `(ξ, ζ) = π (xp0, zp0 + a0)`. -/
theorem tail7_update_k'_iff (hD : Good7 π D) (hx' : D.k' ξ = none) (ht0 : IsTail π D t0 zp0)
    (hl0 : t0.length < 7) (hk0 : D.k xp0 = some a0) (hπ0 : π (xp0, zp0 + a0) = (ξ, ζ))
    (hy : y ∉ crossAt π D ξ ζ) (t : List X) (z : Z) :
    Tail7 π { D with k' := Function.update D.k' ξ (some y) } t z ↔
      Tail7 π D t z ∨ (t = t0 ++ [xp0] ∧ z = ζ + y) := by
  refine ⟨fun ht ↦ tail7_of_update_k' hD ht0 hl0 hk0 hπ0 hy ht.1 ht.2, ?_⟩
  rintro (⟨ht, hl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨ht.mono (extends_update_k' hx'), hl⟩
  · exact ⟨.snoc (ht0.mono (extends_update_k' hx')) hk0 hπ0 (by simp), by simp; omega⟩

/-- Outside `crossAt` the short intermediate pairs of the update are old ones or next pairs
`π (xp, ζ + D.k xp + y)` from the new capacity. -/
theorem ip7_update_k' (hD : Good7 π D) (hx' : D.k' ξ = none) (ht0 : IsTail π D t0 zp0)
    (hl0 : t0.length < 7) (hk0 : D.k xp0 = some a0) (hπ0 : π (xp0, zp0 + a0) = (ξ, ζ))
    (hy : y ∉ crossAt π D ξ ζ) {s : X × Z}
    (hs : s ∈ IP7 π { D with k' := Function.update D.k' ξ (some y) }) :
    s ∈ IP7 π D ∨ ∃ xp a, D.k xp = some a ∧ π (xp, ζ + a + y) = s := by
  obtain ⟨t, zp, xp, a, ht, hl, hka, rfl⟩ := hs
  rcases (tail7_update_k'_iff hD hx' ht0 hl0 hk0 hπ0 hy t zp).1 ⟨ht, hl.le⟩ with
    ⟨ht', -⟩ | ⟨-, rfl⟩
  · exact .inl ⟨t, zp, xp, a, ht', hl, hka, rfl⟩
  · exact .inr ⟨xp, a, hka, by rw [add_right_comm]⟩

/-- Outside `crossAt` a fresh `k'` row keeps `Good7`. -/
theorem good7_update_k' (hD : Good7 π D) (hx' : D.k' ξ = none) (ht0 : IsTail π D t0 zp0)
    (hl0 : t0.length < 7) (hk0 : D.k xp0 = some a0) (hπ0 : π (xp0, zp0 + a0) = (ξ, ζ))
    (hy : y ∉ crossAt π D ξ ζ) :
    Good7 π { D with k' := Function.update D.k' ξ (some y) } := by
  obtain ⟨hc, -, -, hsparse, hpair⟩ := not_mem_crossAt hy
  have hT := tail7_update_k'_iff hD hx' ht0 hl0 hk0 hπ0 hy
  have cross : ∀ xp a, D.k xp = some a → ∀ s ∈ IP7 π D, (π (xp, ζ + a + y)).1 ≠ s.1 := by
    rintro xp a hka _ ⟨t, zp, x'', a'', ht, hl, hka'', rfl⟩ he
    by_cases hp : (xp, ζ + a + y) = (x'', zp + a'')
    · obtain ⟨rfl, he2⟩ := Prod.mk.inj hp
      obtain rfl : a = a'' := Option.some.inj (hka.symm.trans hka'')
      have hz : ζ + y = zp := add_right_cancel (by rw [← he2, add_right_comm])
      exact hc (mem_tail7Finset.2 ⟨t, hz ▸ ⟨ht, hl.le⟩⟩)
    · exact hsparse xp a hka x'' (zp + a'') (mem_domK_of_eq hka'') hp he
  refine ⟨fun z t t' h h' ↦ ?_, fun s hs s' hs' h ↦ ?_⟩
  · rcases (hT t z).1 h with h | ⟨rfl, hz⟩ <;> rcases (hT t' z).1 h' with h' | ⟨rfl, hz'⟩
    · exact hD.1 z t t' h h'
    · exact absurd (mem_tail7Finset.2 ⟨t, hz' ▸ h⟩) hc
    · exact absurd (mem_tail7Finset.2 ⟨t', hz ▸ h'⟩) hc
    · rfl
  · rcases ip7_update_k' hD hx' ht0 hl0 hk0 hπ0 hy hs with hs | ⟨xp, a, hka, rfl⟩ <;>
      rcases ip7_update_k' hD hx' ht0 hl0 hk0 hπ0 hy hs' with hs' | ⟨xp', a', hka', rfl⟩
    · exact hD.2 s hs s' hs' h
    · exact absurd h.symm (cross xp' a' hka' s hs)
    · exact absurd h (cross xp a hka s' hs')
    · obtain rfl := hpair xp a xp' a' hka hka' h
      obtain rfl : a = a' := Option.some.inj (hka.symm.trans hka')
      rfl

end Through

/-! ## Harmless updates and the port count -/

/-- Outside `crossK'` a fresh `k'` row is a harmless update: `Good7` holds, and its only possible
new short tail ends at a capacity outside the domain of `D.h`. -/
theorem harmless_update_k' (hD : Good7 π D) (hx' : D.k' ξ = none) (hy : y ∉ crossK' π D ξ) :
    Harmless π D { D with k' := Function.update D.k' ξ (some y) } := by
  refine ⟨extends_update_k' hx', rfl, ?_⟩
  by_cases h : ∃ ζ, (ξ, ζ) ∈ IP7 π D
  · have hy' : y ∉ crossAt π D ξ h.choose := by
      rw [crossK', dite_eq_left h] at hy
      exact hy
    obtain ⟨t0, zp0, xp0, a0, ht0, hl0, hk0, hπ0⟩ := h.choose_spec
    obtain ⟨-, hh, -⟩ := not_mem_crossAt hy'
    refine ⟨good7_update_k' hD hx' ht0 hl0 hk0 hπ0 hy', fun t z ht ↦ ?_⟩
    rcases (tail7_update_k'_iff hD hx' ht0 hl0 hk0 hπ0 hy' t z).1 ht with ht | ⟨-, rfl⟩
    · exact .inl ht
    · exact .inr hh
  · have h' : ∀ ζ, (ξ, ζ) ∉ IP7 π D := fun ζ hζ ↦ h ⟨ζ, hζ⟩
    exact ⟨good7_update_k'_of_forall hD hx' h',
      fun t z ht ↦ .inl ((tail7_update_k'_iff_of_forall hx' h' t z).1 ht)⟩

/-- Any set of values of a fresh `k'` row inside `crossK'` has at most `2^16 (T + 1)^2`
elements. -/
theorem card_le_crossBound_updateK' (hD : Good7 π D) (hπ : PermGood π 18) (hS : SparseLines π)
    (hh : D.h.size ≤ T) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) {B : Z → Prop}
    [DecidablePred B] (hB : ∀ y, B y → y ∈ crossK' π D ξ) : #(univ.filter B) ≤ crossBound T :=
  ((card_le_card fun y hy ↦ hB y (mem_filter.1 hy).2).trans
    (card_crossK'_le hD hπ hS hh hk hk' ξ)).trans (crossK'_count_le T)

open Classical in
/-- **The `k'` port count**: at most `2^16 (T + 1)^2` values of a fresh `k'` row give an update
that is not harmless. -/
theorem card_not_harmless_updateK'_le (hD : Good7 π D) (hπ : PermGood π 18) (hS : SparseLines π)
    (hh : D.h.size ≤ T) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) (hx' : D.k' ξ = none) :
    #(univ.filter fun y : Z ↦
      ¬ Harmless π D { D with k' := Function.update D.k' ξ (some y) }) ≤ crossBound T :=
  card_le_crossBound_updateK' hD hπ hS hh hk hk' fun _ hy ↦
    by_contra fun hy' ↦ hy (harmless_update_k' hD hx' hy')

section Targets

variable [AddCommGroup X] {out : X → Y}

/-- **No new short output** after a fresh `k'` row outside `crossK'`. -/
theorem reach7_update_k' (hD : Good7 π D) (hx' : D.k' ξ = none) (hy : y ∉ crossK' π D ξ)
    {t : List X} {w : Y}
    (h : Reach7 π { D with k' := Function.update D.k' ξ (some y) } out t w) :
    Reach7 π D out t w :=
  have hH := harmless_update_k' hD hx' hy
  h.of_tails7 hH.1 hH.2.1 hH.2.2.2

/-- Outside `crossK'` a fresh `k'` row stays outside every short target event `D` avoids. -/
theorem not_mem_targetBad7_update_k' {tgt : List X → Option Y} (hD : D ∉ TargetBad7 π out tgt)
    (hx' : D.k' ξ = none) (hy : y ∉ crossK' π D ξ) :
    { D with k' := Function.update D.k' ξ (some y) } ∉ TargetBad7 π out tgt := by
  have hD' : ¬ (¬ Good7 π D ∨ _) := hD
  exact (harmless_update_k' (not_not.1 (not_or.1 hD').1) hx' hy).not_mem_targetBad7 hD

end Targets

section Targets

variable [AddCommGroup X] {Y₁ Y₂ : Type} {out₁ : X → Y₁} {tgt₁ : List X → Option Y₁}
  {out₂ : X → Y₂} {tgt₂ : List X → Option Y₂}

open Classical in
/-- **The `k'` port count for both targets jointly**: a fresh `k'` row moves a database outside
two short target events into either for at most `2^16 (T + 1)^2` values. -/
theorem card_targetBad7_pair_updateK'_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD₁ : D ∉ TargetBad7 π out₁ tgt₁) (hD₂ : D ∉ TargetBad7 π out₂ tgt₂) (hh : D.h.size ≤ T)
    (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) (hx' : D.k' ξ = none) :
    #(univ.filter fun y : Z ↦ { D with k' := Function.update D.k' ξ (some y) } ∈
        TargetBad7 π out₁ tgt₁ ∨
      { D with k' := Function.update D.k' ξ (some y) } ∈ TargetBad7 π out₂ tgt₂) ≤
        crossBound T := by
  have hD : ¬ (¬ Good7 π D ∨ _) := hD₁
  refine card_le_crossBound_updateK' (ξ := ξ) (not_not.1 (not_or.1 hD).1) hπ hS hh hk hk'
    fun y h ↦ ?_
  by_contra hy
  rcases h with h | h
  · exact not_mem_targetBad7_update_k' hD₁ hx' hy h
  · exact not_mem_targetBad7_update_k' hD₂ hx' hy h

open Classical in
/-- The `k'` port count for one short target event. -/
theorem card_targetBad7_updateK'_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD : D ∉ TargetBad7 π out₁ tgt₁) (hh : D.h.size ≤ T) (hk : D.k.size ≤ T)
    (hk' : D.k'.size ≤ T) (hx' : D.k' ξ = none) :
    #(univ.filter fun y : Z ↦
      { D with k' := Function.update D.k' ξ (some y) } ∈ TargetBad7 π out₁ tgt₁) ≤
        crossBound T := by
  have hD' : ¬ (¬ Good7 π D ∨ _) := hD
  refine card_le_crossBound_updateK' (ξ := ξ) (not_not.1 (not_or.1 hD').1) hπ hS hh hk hk'
    fun y h ↦ ?_
  by_contra hy
  exact not_mem_targetBad7_update_k' hD hx' hy h

end Targets

end Quantum.Sponge.Short

end
