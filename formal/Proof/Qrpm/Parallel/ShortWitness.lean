module

public import Proof.Qrpm.Parallel.Short
public import Proof.Quantum.Sponge.Assembly.Prep

@[expose] public section

/-!
# A small positive witness of the short event

Every member of `TargetBad7 π out tgt` holds a list of at most `28` rows (`SpongeRead`s held by
the databases) such that every database holding these rows is again a member: two short tails of
one capacity use at most `2 · 7` rows each, two short intermediate pairs of one rate at most
`2 · 6 + 1` each, and a short reach at most `2 · 7 + 1`. The witness is positive: it lists only
present rows and reads no absent row.

* `isTail_witness`, `mem_IP7_witness`, `Reach7.witness`, `not_good7_witness`: the pieces;
* `targetBad7_witness`: the witness of length at most `28`;
* `wit7`: **one** fixed witness per member (`wit7_length_le`, `held_wit7`, `mem_of_held_wit7`);
* `mem_of_sameAt_wit7`: databases agreeing with a member at the points of its witness are members;
  `mem_of_update_k`, `mem_of_update_k'`, `mem_of_update_h`: a change of one row whose point is not
  among the witness's `k` (`k'`, `h`) keys (`kKeys`, `k'Keys`, `hKeys`, each at most `28`) keeps a
  member in the event.
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge

variable {X Z Y : Type}

/-- Every read of `l` is held by `D`. -/
def Held (D : Dbs X Z) (l : List (SpongeRead X Z)) : Prop :=
  ∀ e ∈ l, e.HeldBy D

theorem held_nil (D : Dbs X Z) : Held D [] := fun _ h ↦ by cases h

theorem Held.append {D : Dbs X Z} {l l' : List (SpongeRead X Z)} (h : Held D l)
    (h' : Held D l') : Held D (l ++ l') :=
  fun e he ↦ (List.mem_append.1 he).elim (h e) (h' e)

theorem Held.left {D : Dbs X Z} {l l' : List (SpongeRead X Z)} (h : Held D (l ++ l')) :
    Held D l :=
  fun e he ↦ h e (List.mem_append_left _ he)

theorem Held.right {D : Dbs X Z} {l l' : List (SpongeRead X Z)} (h : Held D (l ++ l')) :
    Held D l' :=
  fun e he ↦ h e (List.mem_append_right _ he)

/-- `D'` has the row of `D` at the point of `e`. -/
def _root_.Quantum.Sponge.SpongeRead.SameAt (D D' : Dbs X Z) : SpongeRead X Z → Prop
  | .h z _ => D'.h z = D.h z
  | .k x _ => D'.k x = D.k x
  | .k' x _ => D'.k' x = D.k' x

theorem _root_.Quantum.Sponge.SpongeRead.HeldBy.of_sameAt {D D' : Dbs X Z} {e : SpongeRead X Z} (h : e.HeldBy D)
    (hs : e.SameAt D D') : e.HeldBy D' := by
  cases e with
  | h z a => exact hs.trans h
  | k x a => exact hs.trans h
  | k' x a => exact hs.trans h

theorem Held.of_sameAt {D D' : Dbs X Z} {l : List (SpongeRead X Z)} (h : Held D l)
    (hs : ∀ e ∈ l, e.SameAt D D') : Held D' l :=
  fun e he ↦ SpongeRead.HeldBy.of_sameAt (h e he) (hs e he)

/-- The `h` keys read by `l`. -/
def hKeys (l : List (SpongeRead X Z)) : List Z :=
  l.filterMap fun | .h z _ => some z | _ => none

/-- The `k` keys read by `l`. -/
def kKeys (l : List (SpongeRead X Z)) : List X :=
  l.filterMap fun | .k x _ => some x | _ => none

/-- The `k'` keys read by `l`. -/
def k'Keys (l : List (SpongeRead X Z)) : List X :=
  l.filterMap fun | .k' x _ => some x | _ => none

theorem hKeys_length_le (l : List (SpongeRead X Z)) : (hKeys l).length ≤ l.length :=
  List.length_filterMap_le _ _

theorem kKeys_length_le (l : List (SpongeRead X Z)) : (kKeys l).length ≤ l.length :=
  List.length_filterMap_le _ _

theorem k'Keys_length_le (l : List (SpongeRead X Z)) : (k'Keys l).length ≤ l.length :=
  List.length_filterMap_le _ _

theorem mem_hKeys {l : List (SpongeRead X Z)} {z : Z} {a : X} (h : SpongeRead.h z a ∈ l) :
    z ∈ hKeys l :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_kKeys {l : List (SpongeRead X Z)} {x : X} {a : Z} (h : SpongeRead.k x a ∈ l) :
    x ∈ kKeys l :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem mem_k'Keys {l : List (SpongeRead X Z)} {x : X} {a : Z} (h : SpongeRead.k' x a ∈ l) :
    x ∈ k'Keys l :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

/-- Agreement at all keys of the witness gives agreement at its points. -/
theorem sameAt_of_keys {D D' : Dbs X Z} {l : List (SpongeRead X Z)}
    (hh : ∀ z ∈ hKeys l, D'.h z = D.h z) (hk : ∀ x ∈ kKeys l, D'.k x = D.k x)
    (hk' : ∀ x ∈ k'Keys l, D'.k' x = D.k' x) : ∀ e ∈ l, e.SameAt D D' := by
  intro e he
  cases e with
  | h z a => exact hh z (mem_hKeys he)
  | k x a => exact hk x (mem_kKeys he)
  | k' x a => exact hk' x (mem_k'Keys he)

/-! ## The pieces -/

variable [AddCommGroup Z]

section Pieces

variable {π : Equiv.Perm (X × Z)} {D : Dbs X Z}

/-- **A tail is witnessed by its `2 · length` rows.** -/
theorem isTail_witness {t : List X} {z : Z} (h : IsTail π D t z) :
    ∃ l : List (SpongeRead X Z), l.length = 2 * t.length ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → IsTail π D' t z := by
  induction h with
  | nil => exact ⟨[], rfl, held_nil D, fun _ _ ↦ .nil⟩
  | @snoc t zp xp xi a zi b _ hk hπ hk' ih =>
    obtain ⟨l, hl, hD, hw⟩ := ih
    refine ⟨l ++ [.k xp a, .k' xi b], by simp [hl]; ring, hD.append ?_, fun D' h ↦ ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hk
      · exact hk'
    · exact .snoc (hw D' h.left) (h.right (.k xp a) (by simp)) hπ (h.right (.k' xi b) (by simp))

/-- **A short tail is witnessed by at most `14` rows.** -/
theorem Tail7.witness {t : List X} {z : Z} (h : Tail7 π D t z) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 14 ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → Tail7 π D' t z := by
  obtain ⟨l, hl, hD, hw⟩ := isTail_witness h.1
  exact ⟨l, by rw [hl]; have := h.2; omega, hD, fun D' h' ↦ ⟨hw D' h', h.2⟩⟩

/-- **A short intermediate pair is witnessed by at most `2 · 6 + 1` rows.** -/
theorem mem_IP7_witness {s : X × Z} (h : s ∈ IP7 π D) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 13 ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → s ∈ IP7 π D' := by
  obtain ⟨t, zp, xp, a, ht, hlt, hk, rfl⟩ := h
  obtain ⟨l, hl, hD, hw⟩ := isTail_witness ht
  refine ⟨l ++ [.k xp a], by simp [hl]; omega, hD.append ?_, fun D' h' ↦
    ⟨t, zp, xp, a, hw D' h'.left, hlt, h'.right (.k xp a) (by simp), rfl⟩⟩
  intro e he
  rw [List.mem_singleton.1 he]
  exact hk

/-- **Failure of short goodness is witnessed by at most `28` rows.** -/
theorem not_good7_witness (h : ¬Good7 π D) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 28 ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → ¬Good7 π D' := by
  have h' : (∃ z t t', Tail7 π D t z ∧ Tail7 π D t' z ∧ t ≠ t') ∨
      ∃ s ∈ IP7 π D, ∃ s' ∈ IP7 π D, s.1 = s'.1 ∧ s ≠ s' := by
    by_contra hc
    refine h ⟨fun z t t' ht ht' ↦ ?_, fun s hs s' hs' e ↦ ?_⟩
    · by_contra hne
      exact hc (.inl ⟨z, t, t', ht, ht', hne⟩)
    · by_contra hne
      exact hc (.inr ⟨s, hs, s', hs', e, hne⟩)
  rcases h' with ⟨z, t, t', ht, ht', hne⟩ | ⟨s, hs, s', hs', he, hne⟩
  · obtain ⟨l, hl, hD, hw⟩ := ht.witness
    obtain ⟨l', hl', hD', hw'⟩ := ht'.witness
    exact ⟨l ++ l', by simp; omega, hD.append hD', fun D' h ↦
      not_good7_of_tails (hw D' h.left) (hw' D' h.right) hne⟩
  · obtain ⟨l, hl, hD, hw⟩ := mem_IP7_witness hs
    obtain ⟨l', hl', hD', hw'⟩ := mem_IP7_witness hs'
    exact ⟨l ++ l', by simp; omega, hD.append hD', fun D' h ↦
      not_good7_of_ip7 (hw D' h.left) (hw' D' h.right) he hne⟩

variable [AddCommGroup X] {out : X → Y}

/-- **A short reach is witnessed by at most `2 · 7 + 1` rows**: its tail and the final `h` row. -/
theorem Reach7.witness {t : List X} {y : Y} (h : Reach7 π D out t y) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 15 ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → Reach7 π D' out t y := by
  obtain ⟨⟨z, xi, w, ⟨t0, zp, xp, a, zi, b, rfl, ht, hk, hπ, hk', rfl⟩, hw, rfl⟩, hlen⟩ := h
  obtain ⟨l, hl, hD, hW⟩ := isTail_witness ht
  refine ⟨l ++ [.k xp a, .k' xi b, .h (zi + b) w], ?_, hD.append ?_, fun D' h' ↦ ⟨⟨zi + b, xi, w,
    ⟨t0, zp, xp, a, zi, b, rfl, hW D' h'.left, h'.right (.k xp a) (by simp), hπ,
      h'.right (.k' xi b) (by simp), rfl⟩, h'.right (.h (zi + b) w) (by simp), rfl⟩, hlen⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
    omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hk
    · exact hk'
    · exact hw

end Pieces

/-! ## One witness per member -/

section Witness

variable [AddCommGroup X] {π : Equiv.Perm (X × Z)} {out : X → Y} {tgt : List X → Option Y}
  {D : Dbs X Z}

/-- **Every member of the short event has a positive witness of at most `28` rows.** -/
theorem targetBad7_witness (h : D ∈ TargetBad7 π out tgt) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 28 ∧ Held D l ∧
      ∀ D' : Dbs X Z, Held D' l → D' ∈ TargetBad7 π out tgt := by
  rcases h with h | ⟨t, y, ht, hr⟩
  · obtain ⟨l, hl, hD, hw⟩ := not_good7_witness h
    exact ⟨l, hl, hD, fun D' h' ↦ .inl (hw D' h')⟩
  · obtain ⟨l, hl, hD, hw⟩ := hr.witness
    exact ⟨l, by omega, hD, fun D' h' ↦ .inr ⟨t, y, ht, hw D' h'⟩⟩

open Classical in
/-- **The fixed witness** of a member of the short event (empty off the event). -/
noncomputable def wit7 (π : Equiv.Perm (X × Z)) (out : X → Y) (tgt : List X → Option Y)
    (D : Dbs X Z) : List (SpongeRead X Z) :=
  if h : D ∈ TargetBad7 π out tgt then (targetBad7_witness h).choose else []

theorem wit7_spec (h : D ∈ TargetBad7 π out tgt) :
    (wit7 π out tgt D).length ≤ 28 ∧ Held D (wit7 π out tgt D) ∧
      ∀ D' : Dbs X Z, Held D' (wit7 π out tgt D) → D' ∈ TargetBad7 π out tgt := by
  unfold wit7
  simp only [h, ↓reduceDIte]
  exact (targetBad7_witness h).choose_spec

theorem wit7_length_le : (wit7 π out tgt D).length ≤ 28 := by
  by_cases h : D ∈ TargetBad7 π out tgt
  · exact (wit7_spec h).1
  · unfold wit7
    simp only [h, ↓reduceDIte]
    exact Nat.zero_le _

theorem held_wit7 : Held D (wit7 π out tgt D) := by
  by_cases h : D ∈ TargetBad7 π out tgt
  · exact (wit7_spec h).2.1
  · unfold wit7
    simp only [h, ↓reduceDIte]
    exact held_nil D

theorem mem_of_held_wit7 (h : D ∈ TargetBad7 π out tgt) {D' : Dbs X Z}
    (h' : Held D' (wit7 π out tgt D)) : D' ∈ TargetBad7 π out tgt :=
  (wit7_spec h).2.2 D' h'

/-- **Rows off the witness do not matter**: a database with the rows of a member at the points of
its witness is a member. -/
theorem mem_of_sameAt_wit7 (h : D ∈ TargetBad7 π out tgt) {D' : Dbs X Z}
    (hs : ∀ e ∈ wit7 π out tgt D, e.SameAt D D') : D' ∈ TargetBad7 π out tgt :=
  mem_of_held_wit7 h (held_wit7.of_sameAt hs)

/-- The same at the keys of the witness. -/
theorem mem_of_keys_wit7 (h : D ∈ TargetBad7 π out tgt) {D' : Dbs X Z}
    (hh : ∀ z ∈ hKeys (wit7 π out tgt D), D'.h z = D.h z)
    (hk : ∀ x ∈ kKeys (wit7 π out tgt D), D'.k x = D.k x)
    (hk' : ∀ x ∈ k'Keys (wit7 π out tgt D), D'.k' x = D.k' x) : D' ∈ TargetBad7 π out tgt :=
  mem_of_sameAt_wit7 h (sameAt_of_keys hh hk hk')

theorem kKeys_wit7_length_le : (kKeys (wit7 π out tgt D)).length ≤ 28 :=
  (kKeys_length_le _).trans wit7_length_le

theorem k'Keys_wit7_length_le : (k'Keys (wit7 π out tgt D)).length ≤ 28 :=
  (k'Keys_length_le _).trans wit7_length_le

theorem hKeys_wit7_length_le : (hKeys (wit7 π out tgt D)).length ≤ 28 :=
  (hKeys_length_le _).trans wit7_length_le

/-- **A `k` row off the witness**: changing `D.k` at a key `x` not among the witness's `k` keys
keeps a member in the event. -/
theorem mem_of_update_k [DecidableEq X] (h : D ∈ TargetBad7 π out tgt) {x : X}
    (hx : x ∉ kKeys (wit7 π out tgt D)) (v : Option Z) :
    ({ D with k := Function.update D.k x v } : Dbs X Z) ∈ TargetBad7 π out tgt :=
  mem_of_keys_wit7 h (fun _ _ ↦ rfl)
    (fun x' hx' ↦ Function.update_of_ne (by rintro rfl; exact hx hx') _ _) fun _ _ ↦ rfl

/-- **A `k'` row off the witness.** -/
theorem mem_of_update_k' [DecidableEq X] (h : D ∈ TargetBad7 π out tgt) {x : X}
    (hx : x ∉ k'Keys (wit7 π out tgt D)) (v : Option Z) :
    ({ D with k' := Function.update D.k' x v } : Dbs X Z) ∈ TargetBad7 π out tgt :=
  mem_of_keys_wit7 h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun x' hx' ↦ Function.update_of_ne (by rintro rfl; exact hx hx') _ _

/-- **An `h` row off the witness.** -/
theorem mem_of_update_h [DecidableEq Z] (h : D ∈ TargetBad7 π out tgt) {z : Z}
    (hz : z ∉ hKeys (wit7 π out tgt D)) (v : Option X) :
    ({ D with h := Function.update D.h z v } : Dbs X Z) ∈ TargetBad7 π out tgt :=
  mem_of_keys_wit7 h (fun z' hz' ↦ Function.update_of_ne (by rintro rfl; exact hz hz') _ _)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Witness

end Quantum.Sponge.Short

end
