module

public import Proof.Qrpm.Parallel.ShortLocal
public import Proof.Qrpm.Parallel.CrossK
public import Proof.Qrpm.Parallel.CrossKPrime
public import Proof.Qrpm.Parallel.PortBound

@[expose] public section

/-!
# Short hit events: one event, any tail-dependent target test

`Short.TargetBad7 π out tgt` fixes one output map `out : X → Y` for every tail. The joint short
event of `n` users tests the final rate of a tail against the target of the tail's **owner**, so the
test depends on the tail. Here the target test is an arbitrary relation `hit : List X → X → Prop`
between a tail and its full final rate:

* `HitBad7 π hit`: failure of `Good7`, or a short tail `t` reaching a full rate `x` with `hit t x`
  (`Reach7 … id`). `targetBad7_eq_hitBad7`: every `TargetBad7` is such an event;
* `HitBad7.mono`, `hitBad7_mono`, `upClosed_hitBad7`: upward closure in the databases, monotone in
  `hit`;
* `hitBad7_witness`, `witHit7`, `mem_of_keys_witHit7`, `kWit_hitBad7`, `k'Wit_hitBad7`: one positive
  witness of at most `28` rows per member (two short tails `≤ 2 · 14`, two short intermediate pairs
  `≤ 2 · 13`, one reach `≤ 15`), whatever `hit` is;
* `hCells_hitBad7`: `h` locality (cell `z` reads only `k`, `k'` and the `h` row at `z`);
* `Harmless.not_mem_hitBad7`, `card_hitBad7_updateK_le`, `card_hitBad7_updateK'_le`: the capacity
  crossing counts `crossBound T` hold for every `hit` at once, the count of the whole database;
* `card_hitBad7_updateH_le`: a fresh `h` cell of a member-free database lets at most the fiber
  `{x | hit s x}` of **one** short tail `s` in (the unique short tail of the cell);
* `portBound_hitBad7`: the port bound with any `h` fraction bounding the fibers of short tails;
* `liveHit7`: the event read on the union `union F D` of a frozen register and the live databases
  (`upClosed_slice_liveHit7`, `mem_liveHit7_update_k`, `…_k'`, `…_h`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short Finset
open leanSphincs.QuantumGame.Parallel.Qrpm (HCells KWit K'Wit extends_of_eq)
open scoped ENNReal

/-! ## The event -/

section Event

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z]

/-- **The short hit event**: not short good, or a short tail reaching a full rate it hits. -/
def HitBad7 (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop) : Set (Dbs X Z) :=
  {U | ¬Good7 π U ∨ ∃ t x, hit t x ∧ Reach7 π U id t x}

variable {π : Equiv.Perm (X × Z)} {hit hit' : List X → X → Prop} {U U' : Dbs X Z}

theorem mem_hitBad7_of_not_good7 (h : ¬Good7 π U) : U ∈ HitBad7 π hit := .inl h

theorem mem_hitBad7_of_reach7 {t : List X} {x : X} (hh : hit t x) (hr : Reach7 π U id t x) :
    U ∈ HitBad7 π hit :=
  .inr ⟨t, x, hh, hr⟩

theorem not_mem_hitBad7_iff :
    U ∉ HitBad7 π hit ↔ Good7 π U ∧ ∀ t x, hit t x → ¬Reach7 π U id t x := by
  show ¬(¬Good7 π U ∨ ∃ t x, hit t x ∧ Reach7 π U id t x) ↔ _
  simp only [not_or, not_not, not_exists, not_and]

/-- A short reach through `out` is a short reach of the full rate. -/
theorem reach7_iff_id {Y : Type} {out : X → Y} {t : List X} {y : Y} :
    Reach7 π U out t y ↔ ∃ x, Reach7 π U id t x ∧ y = out x := by
  constructor
  · rintro ⟨⟨z, xi, w, hht, hw, rfl⟩, hl⟩
    exact ⟨xi + w, ⟨⟨z, xi, w, hht, hw, rfl⟩, hl⟩, rfl⟩
  · rintro ⟨x, ⟨⟨z, xi, w, hht, hw, hx⟩, hl⟩, rfl⟩
    exact ⟨⟨z, xi, w, hht, hw, by rw [hx]; rfl⟩, hl⟩

/-- **Every short target event is a short hit event.** -/
theorem targetBad7_eq_hitBad7 {Y : Type} (out : X → Y) (tgt : List X → Option Y) :
    TargetBad7 π out tgt = HitBad7 π fun t x ↦ tgt t = some (out x) := by
  ext U
  refine or_congr Iff.rfl ⟨fun ⟨t, y, ht, hr⟩ ↦ ?_, fun ⟨t, x, ht, hr⟩ ↦ ?_⟩
  · obtain ⟨x, hr', rfl⟩ := reach7_iff_id.1 hr
    exact ⟨t, x, ht, hr'⟩
  · exact ⟨t, out x, ht, reach7_iff_id.2 ⟨x, hr, rfl⟩⟩

/-- More hits, a larger event. -/
theorem hitBad7_mono (h : ∀ t x, hit t x → hit' t x) : HitBad7 π hit ⊆ HitBad7 π hit' :=
  fun _ hU ↦ hU.imp id fun ⟨t, x, ht, hr⟩ ↦ ⟨t, x, h t x ht, hr⟩

/-- **Upward closure** under extension of all three databases. -/
theorem HitBad7.mono (hE : ExtendsAll U U') (h : U' ∈ HitBad7 π hit) : U ∈ HitBad7 π hit :=
  h.imp (fun hb hg ↦ hb (hg.mono hE.1)) fun ⟨t, x, ht, hr⟩ ↦ ⟨t, x, ht, hr.mono hE⟩

theorem upClosed_hitBad7 [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :
    UpClosed (HitBad7 π hit) where
  h D hD _ u hz := HitBad7.mono (extendsAll_update_h D hz u) hD
  k D hD _ u hx := HitBad7.mono (extendsAll_update_k D hx u) hD
  k' D hD _ u hx := HitBad7.mono (extendsAll_update_k' D hx u) hD

/-- The empty triple is in no short hit event. -/
theorem not_mem_hitBad7_emptyDbs : (emptyDbs : Dbs X Z) ∉ HitBad7 π hit := by
  rintro (hb | ⟨t, x, -, hr⟩)
  · exact not_mem_targetBad7_emptyDbs (π := π) (out := (id : X → X))
      (tgt := fun _ ↦ (none : Option X)) (.inl hb)
  · exact not_mem_targetBad7_emptyDbs (π := π) (out := (id : X → X))
      (tgt := fun _ ↦ some x) (.inr ⟨t, x, rfl, hr⟩)

end Event

/-! ## One positive witness of at most `28` rows -/

section Witness

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)}
  {hit : List X → X → Prop} {U : Dbs X Z}

/-- **Every member of a short hit event has a positive witness of at most `28` rows.** -/
theorem hitBad7_witness (h : U ∈ HitBad7 π hit) :
    ∃ l : List (SpongeRead X Z), l.length ≤ 28 ∧ Held U l ∧
      ∀ U' : Dbs X Z, Held U' l → U' ∈ HitBad7 π hit := by
  rcases h with h | ⟨t, x, ht, hr⟩
  · obtain ⟨l, hl, hU, hw⟩ := not_good7_witness h
    exact ⟨l, hl, hU, fun U' h' ↦ .inl (hw U' h')⟩
  · obtain ⟨l, hl, hU, hw⟩ := hr.witness
    exact ⟨l, by omega, hU, fun U' h' ↦ .inr ⟨t, x, ht, hw U' h'⟩⟩

open Classical in
/-- **The fixed witness** of a member of a short hit event (empty off the event). -/
noncomputable def witHit7 (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop) (U : Dbs X Z) :
    List (SpongeRead X Z) :=
  if h : U ∈ HitBad7 π hit then (hitBad7_witness h).choose else []

theorem witHit7_spec (h : U ∈ HitBad7 π hit) :
    (witHit7 π hit U).length ≤ 28 ∧ Held U (witHit7 π hit U) ∧
      ∀ U' : Dbs X Z, Held U' (witHit7 π hit U) → U' ∈ HitBad7 π hit := by
  unfold witHit7
  simp only [h, ↓reduceDIte]
  exact (hitBad7_witness h).choose_spec

theorem witHit7_length_le : (witHit7 π hit U).length ≤ 28 := by
  by_cases h : U ∈ HitBad7 π hit
  · exact (witHit7_spec h).1
  · unfold witHit7
    simp only [h, ↓reduceDIte, List.length_nil]
    omega

theorem held_witHit7 : Held U (witHit7 π hit U) := by
  by_cases h : U ∈ HitBad7 π hit
  · exact (witHit7_spec h).2.1
  · unfold witHit7
    simp only [h, ↓reduceDIte]
    exact held_nil U

/-- **Rows off the witness do not matter**: a triple agreeing with a member at the keys of its
witness is a member. -/
theorem mem_of_keys_witHit7 (h : U ∈ HitBad7 π hit) {U' : Dbs X Z}
    (hh : ∀ z ∈ hKeys (witHit7 π hit U), U'.h z = U.h z)
    (hk : ∀ x ∈ kKeys (witHit7 π hit U), U'.k x = U.k x)
    (hk' : ∀ x ∈ k'Keys (witHit7 π hit U), U'.k' x = U.k' x) : U' ∈ HitBad7 π hit :=
  (witHit7_spec h).2.2 U' (held_witHit7.of_sameAt (sameAt_of_keys hh hk hk'))

/-- The `k` keys of the fixed witness, at most `28`. -/
noncomputable def kWitHit7 [DecidableEq X] (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop)
    (U : Dbs X Z) : Finset X :=
  (kKeys (witHit7 π hit U)).toFinset

/-- The `k'` keys of the fixed witness, at most `28`. -/
noncomputable def k'WitHit7 [DecidableEq X] (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop)
    (U : Dbs X Z) : Finset X :=
  (k'Keys (witHit7 π hit U)).toFinset

/-- The `h` keys of the fixed witness, at most `28`. -/
noncomputable def hWitHit7 [DecidableEq Z] (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop)
    (U : Dbs X Z) : Finset Z :=
  (hKeys (witHit7 π hit U)).toFinset

theorem card_kWitHit7_le [DecidableEq X] (U : Dbs X Z) : (kWitHit7 π hit U).card ≤ 28 :=
  (List.toFinset_card_le _).trans ((kKeys_length_le _).trans witHit7_length_le)

theorem card_k'WitHit7_le [DecidableEq X] (U : Dbs X Z) : (k'WitHit7 π hit U).card ≤ 28 :=
  (List.toFinset_card_le _).trans ((k'Keys_length_le _).trans witHit7_length_le)

theorem card_hWitHit7_le [DecidableEq Z] (U : Dbs X Z) : (hWitHit7 π hit U).card ≤ 28 :=
  (List.toFinset_card_le _).trans ((hKeys_length_le _).trans witHit7_length_le)

/-- **The `k` rows of a short hit event are witnessed by at most 28 keys.** -/
theorem kWit_hitBad7 [DecidableEq X] : KWit (HitBad7 π hit) (kWitHit7 π hit) where
  upd U hU x hx v := mem_of_keys_witHit7 hU (fun _ _ ↦ rfl)
    (fun x' hx' ↦ Function.update_of_ne
      (by rintro rfl; exact hx (List.mem_toFinset.2 hx')) _ _) fun _ _ ↦ rfl

/-- **The `k'` rows of a short hit event are witnessed by at most 28 keys.** -/
theorem k'Wit_hitBad7 [DecidableEq X] : K'Wit (HitBad7 π hit) (k'WitHit7 π hit) where
  upd U hU x hx v := mem_of_keys_witHit7 hU (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun x' hx' ↦ Function.update_of_ne (by rintro rfl; exact hx (List.mem_toFinset.2 hx')) _ _

/-- **An `h` row off the witness** keeps a member in the event. -/
theorem mem_hitBad7_update_h [DecidableEq Z] (h : U ∈ HitBad7 π hit) {z : Z}
    (hz : z ∉ hWitHit7 π hit U) (v : Option X) :
    ({ U with h := Function.update U.h z v } : Dbs X Z) ∈ HitBad7 π hit :=
  mem_of_keys_witHit7 h
    (fun z' hz' ↦ Function.update_of_ne (by rintro rfl; exact hz (List.mem_toFinset.2 hz')) _ _)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Witness

/-! ## `h` locality -/

section Cells

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)}
  {hit : List X → X → Prop}

/-- **Cell `z` of a short hit event**: not short good, or a short tail with final capacity `z`
hitting through the `h` row at `z`. -/
def cellHit7 (π : Equiv.Perm (X × Z)) (hit : List X → X → Prop) (z : Z) (U : Dbs X Z) : Prop :=
  ¬Good7 π U ∨ ∃ t xi w, t.length ≤ 7 ∧ IsHeadTail π U t z xi ∧ U.h z = some w ∧ hit t (xi + w)

/-- **`h` locality of a short hit event.** -/
theorem hCells_hitBad7 : HCells (HitBad7 π hit) (cellHit7 π hit) where
  mem_iff U := by
    constructor
    · rintro (h | ⟨t, x, ht, ⟨z, xi, w, hh, hw, hx⟩, hl⟩)
      · exact ⟨0, .inl h⟩
      · exact ⟨z, .inr ⟨t, xi, w, hl, hh, hw, by rw [← show x = xi + w from hx]; exact ht⟩⟩
    · rintro ⟨z, h | ⟨t, xi, w, hl, hh, hw, ht⟩⟩
      · exact .inl h
      · exact .inr ⟨t, xi + w, ht, ⟨z, xi, w, hh, hw, rfl⟩, hl⟩
  congr z U U' hk hk' hh := by
    have hE : Extends U' U := extends_of_eq hk.symm hk'.symm
    rintro (h | ⟨t, xi, w, hl, hht, hw, ht⟩)
    · exact .inl fun h' ↦ h (h'.mono hE)
    · exact .inr ⟨t, xi, w, hl, hht.mono hE, hh ▸ hw, ht⟩

end Cells

/-! ## Crossing counts and the fresh `h` fiber -/

section Counts

variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)}
  {hit : List X → X → Prop} {D D' : Dbs X Z}

/-- **A harmless update stays outside every short hit event `D` avoids.** -/
theorem Harmless.not_mem_hitBad7 (h : Harmless π D D') (hD : D ∉ HitBad7 π hit) :
    D' ∉ HitBad7 π hit := by
  rintro (hb | ⟨t, x, ht, hr⟩)
  · exact hb h.2.2.1
  · exact hD (.inr ⟨t, x, ht, hr.of_tails7 h.1 h.2.1 h.2.2.2⟩)

variable [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] {T : ℕ}

open Classical in
/-- **The `k` port count of a short hit event**: at most `2^16 (T + 1)^2` values of a fresh `k`
row, for every target test at once. -/
theorem card_hitBad7_updateK_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD : D ∉ HitBad7 π hit) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T) {x : X}
    (hx : D.k x = none) :
    #(univ.filter fun y : Z ↦
      ({ D with k := Function.update D.k x (some y) } : Dbs X Z) ∈ HitBad7 π hit) ≤
        crossBound T := by
  have hG := (not_mem_hitBad7_iff.1 hD).1
  refine card_le_crossBound_updateK (x := x) hG hπ hS hk hk' fun y h ↦ ?_
  by_contra hy
  exact Harmless.not_mem_hitBad7 (harmless_update_k hG hx hy) hD h

open Classical in
/-- **The `k'` port count of a short hit event.** -/
theorem card_hitBad7_updateK'_le (hπ : PermGood π 18) (hS : SparseLines π)
    (hD : D ∉ HitBad7 π hit) (hh : D.h.size ≤ T) (hk : D.k.size ≤ T) (hk' : D.k'.size ≤ T)
    {ξ : X} (hx' : D.k' ξ = none) :
    #(univ.filter fun y : Z ↦
      ({ D with k' := Function.update D.k' ξ (some y) } : Dbs X Z) ∈ HitBad7 π hit) ≤
        crossBound T := by
  have hG := (not_mem_hitBad7_iff.1 hD).1
  refine card_le_crossBound_updateK' (ξ := ξ) hG hπ hS hh hk hk' fun y h ↦ ?_
  by_contra hy
  exact Harmless.not_mem_hitBad7 (harmless_update_k' hG hx' hy) hD h

open Classical in
/-- **A fresh `h` row of a short hit event**: outside the event, the flipping answers of an empty
`h` cell are a translate of a subset of the fiber of **one** short tail `s` (the unique short tail
of the cell). -/
theorem card_hitBad7_updateH_le (hD : D ∉ HitBad7 π hit) {z : Z} (hz : D.h z = none) :
    ∃ s : List X, s.length ≤ 7 ∧
      #(univ.filter fun u : X ↦
        ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ HitBad7 π hit) ≤
        #(univ.filter fun x ↦ hit s x) := by
  obtain ⟨hG, hT⟩ := not_mem_hitBad7_iff.1 hD
  have key : ∀ u, ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ HitBad7 π hit →
      ∃ s xi, IsHeadTail π D s z xi ∧ s.length ≤ 7 ∧ hit s (xi + u) := by
    rintro u (h | ⟨s, x, hs, hr, hl⟩)
    · exact absurd ((good7_update_h_iff _).2 hG) h
    rcases (reaches_updateH_iff hz).1 hr with hr | ⟨xi, hi, he⟩
    · exact absurd ⟨hr, hl⟩ (hT s x hs)
    · exact ⟨s, xi, hi, hl, by rw [← show x = xi + u from he]; exact hs⟩
  rcases (univ.filter fun u : X ↦ ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈
      HitBad7 π hit).eq_empty_or_nonempty with he | ⟨u0, hu0⟩
  · exact ⟨[], by simp, by simp [he]⟩
  obtain ⟨s0, xi0, hi0, hl0, -⟩ := key u0 (mem_filter.1 hu0).2
  refine ⟨s0, hl0, card_le_card_of_injOn (xi0 + ·) (fun u hu ↦ ?_)
    fun _ _ _ _ he ↦ add_left_cancel he⟩
  obtain ⟨s, xi, hi, hl, hs⟩ := key u (mem_filter.1 hu).2
  obtain rfl := hG.tail7_unique ⟨hi.isTail, hl⟩ ⟨hi0.isTail, hl0⟩
  obtain rfl := (hi.unique hi0).2
  simpa using hs

open Classical in
/-- **The fresh `h` fraction** of a short hit event is at most any bound `ε` on the fibers of the
short tails. -/
theorem hitBad7_updateH_div_le {ε : ℝ≥0∞}
    (hF : ∀ s : List X, s.length ≤ 7 →
      (#(univ.filter fun x ↦ hit s x) : ℝ≥0∞) / Fintype.card X ≤ ε)
    (hD : D ∉ HitBad7 π hit) {z : Z} (hz : D.h z = none) :
    (#(univ.filter fun u : X ↦
      ({ D with h := Function.update D.h z (some u) } : Dbs X Z) ∈ HitBad7 π hit) : ℝ≥0∞) /
        Fintype.card X ≤ ε := by
  obtain ⟨s, hl, hc⟩ := card_hitBad7_updateH_le hD hz
  exact (ENNReal.div_le_div_right (Nat.cast_le.2 hc) _).trans (hF s hl)

open Classical in
/-- **The port bound of a short hit event** below `t` entries per table: the `h` fraction `ε`
bounding the fibers of the short tails, the capacity fraction `2^16 t^2 / |Z|`-type count
`crossBound t / |Z|` for `k` and `k'`. -/
theorem portBound_hitBad7 (hπ : PermGood π 18) (hS : SparseLines π) {ε : ℝ≥0∞}
    (hF : ∀ s : List X, s.length ≤ 7 →
      (#(univ.filter fun x ↦ hit s x) : ℝ≥0∞) / Fintype.card X ≤ ε) (t : ℕ) :
    PortBound (HitBad7 π hit) t ε ((crossBound t : ℝ≥0∞) / Fintype.card Z)
      ((crossBound t : ℝ≥0∞) / Fintype.card Z) where
  h D hD _ _ _ z hz :=
    (ENNReal.div_le_div_right (Nat.cast_le.2 (card_le_card fun u hu ↦ by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu)) _).trans
      (hitBad7_updateH_div_le hF hD hz)
  k D hD _ hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (card_le_card fun y hy ↦ by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_hitBad7_updateK_le hπ hS hD hk.le hk'.le hx)
  k' D hD hh hk hk' x hx := by
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    exact (card_le_card fun y hy ↦ by
        simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy).trans
      (card_hitBad7_updateK'_le hπ hS hD hh.le hk.le hk'.le hx)

end Counts

/-! ## On the union of a frozen register and the live databases -/

section Live

variable {X Z M : Type} [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)}
  {hit : List X → X → Prop} {F : Hw X Z}

/-- **The short hit event of the hardwired register**, read on the union of the frozen register
`F` and the live databases; the actual hardwired cells and the memory are not read. -/
def liveHit7 (π : Equiv.Perm (X × Z)) (F : Hw X Z) (hit : List X → X → Prop) :
    Set (HwReg X Z M) :=
  {s | union F s.1 ∈ HitBad7 π hit}

theorem mem_liveHit7_iff {D : DbReg X Z} {W : Hw X Z} {m : M} :
    (D, W, m) ∈ liveHit7 (M := M) π F hit ↔ union F D ∈ HitBad7 π hit :=
  Iff.rfl

/-- **Blind to the actual hardwired cells and the memory.** -/
theorem mem_liveHit7_blind {D : DbReg X Z} {W W' : Hw X Z} {m m' : M} :
    (D, W, m) ∈ liveHit7 (M := M) π F hit ↔ (D, W', m') ∈ liveHit7 (M := M) π F hit :=
  Iff.rfl

theorem liveHit7_mono {hit' : List X → X → Prop} (h : ∀ t x, hit t x → hit' t x) :
    liveHit7 (M := M) π F hit ⊆ liveHit7 π F hit' :=
  fun _ hs ↦ hitBad7_mono h hs

/-- **Every slice is upward closed**: a filled live row is masked by `F` or fills the union. -/
theorem upClosed_slice_liveHit7 [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (W : Hw X Z) (m : M) : UpClosed (slice (liveHit7 (M := M) π F hit) W m) where
  h D hD z u hz := HitBad7.mono (leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F
    (D := (D.h, D.k, D.k')) (D' := (Function.update D.h z (some u), D.k, D.k'))
    (fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hz h) (fun _ _ h ↦ h)
    fun _ _ h ↦ h) hD
  k D hD x u hx := HitBad7.mono (leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F
    (D := (D.h, D.k, D.k')) (D' := (D.h, Function.update D.k x (some u), D.k')) (fun _ _ h ↦ h)
    (fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hx h) fun _ _ h ↦ h) hD
  k' D hD x u hx := HitBad7.mono (leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F
    (D := (D.h, D.k, D.k')) (D' := (D.h, D.k, Function.update D.k' x (some u))) (fun _ _ h ↦ h)
    (fun _ _ h ↦ h) fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hx h) hD

/-- The witness of a state of the hardwired register: that of its union. -/
noncomputable def witLive7 (π : Equiv.Perm (X × Z)) (F : Hw X Z) (hit : List X → X → Prop)
    (D : DbReg X Z) : List (SpongeRead X Z) :=
  witHit7 π hit (union F D)

theorem witLive7_length_le (D : DbReg X Z) : (witLive7 π F hit D).length ≤ 28 :=
  witHit7_length_le

private theorem or_update_eq {α β : Type} [DecidableEq α] {f : Option β} {r : α → Option β}
    {a a' : α} {v : Option β} (h : a' = a → f.isSome) :
    f.or (Function.update r a v a') = f.or (r a') := by
  by_cases e : a' = a
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h e)
    rw [hb, Option.some_or, Option.some_or]
  · rw [Function.update_of_ne e]

/-- **Live rows off the witness do not matter**, at every actual register and memory. -/
theorem mem_liveHit7_of_keys {D D' : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ liveHit7 (M := M) π F hit)
    (hh : ∀ z ∈ hKeys (witLive7 π F hit D), D'.1 z = D.1 z)
    (hk : ∀ x ∈ kKeys (witLive7 π F hit D), D'.2.1 x = D.2.1 x)
    (hk' : ∀ x ∈ k'Keys (witLive7 π F hit D), D'.2.2 x = D.2.2 x) :
    (D', W', m') ∈ liveHit7 (M := M) π F hit :=
  mem_of_keys_witHit7 h
    (fun z hz ↦ show (F.1 z).or (D'.1 z) = (F.1 z).or (D.1 z) by rw [hh z hz])
    (fun x hx ↦ show (F.2.1 x).or (D'.2.1 x) = (F.2.1 x).or (D.2.1 x) by rw [hk x hx])
    fun x hx ↦ show (F.2.2 x).or (D'.2.2 x) = (F.2.2 x).or (D.2.2 x) by rw [hk' x hx]

private theorem or_congr_masked {α β : Type} (f g g' : α → Option β)
    (h : ∀ a, f a = none → g a = g' a) : (fun a ↦ (f a).or (g a)) = fun a ↦ (f a).or (g' a) := by
  funext a
  cases hf : f a with
  | none => rw [Option.none_or, Option.none_or, h a hf]
  | some b => rfl

/-- **Rows masked by `F` are invisible**: live databases agreeing at every cell `F` does not
hardwire have the same union. -/
theorem union_congr_masked {D D' : DbReg X Z} (h1 : ∀ z, F.1 z = none → D.1 z = D'.1 z)
    (h2 : ∀ x, F.2.1 x = none → D.2.1 x = D'.2.1 x)
    (h3 : ∀ x, F.2.2 x = none → D.2.2 x = D'.2.2 x) : union F D = union F D' := by
  have e : hwView F D = hwView F D' := by
    unfold hwView
    rw [or_congr_masked F.1 D.1 D'.1 h1, or_congr_masked F.2.1 D.2.1 D'.2.1 h2,
      or_congr_masked F.2.2 D.2.2 D'.2.2 h3]
  rw [union, union, e]

/-- **Unchanged by updates masked by `F`**, at every actual register and memory. -/
theorem mem_liveHit7_congr_masked {D D' : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h1 : ∀ z, F.1 z = none → D.1 z = D'.1 z) (h2 : ∀ x, F.2.1 x = none → D.2.1 x = D'.2.1 x)
    (h3 : ∀ x, F.2.2 x = none → D.2.2 x = D'.2.2 x) :
    (D, W, m) ∈ liveHit7 (M := M) π F hit ↔ (D', W', m') ∈ liveHit7 (M := M) π F hit := by
  rw [mem_liveHit7_iff, mem_liveHit7_iff, union_congr_masked h1 h2 h3]

/-- **One live `k` row** off the witness (or masked by `F`) keeps a bad state bad. -/
theorem mem_liveHit7_update_k [DecidableEq X] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ liveHit7 (M := M) π F hit) {x : X}
    (hx : x ∉ kKeys (witLive7 π F hit D) ∨ (F.2.1 x).isSome) (v : Option Z) :
    ((D.1, Function.update D.2.1 x v, D.2.2), W', m') ∈ liveHit7 (M := M) π F hit :=
  mem_of_keys_witHit7 h (fun _ _ ↦ rfl)
    (fun x' hx' ↦ show (F.2.1 x').or (Function.update D.2.1 x v x') = (F.2.1 x').or (D.2.1 x')
      from or_update_eq fun e ↦ by subst e; exact hx.resolve_left (not_not_intro hx'))
    fun _ _ ↦ rfl

/-- **One live `k'` row.** -/
theorem mem_liveHit7_update_k' [DecidableEq X] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ liveHit7 (M := M) π F hit) {x : X}
    (hx : x ∉ k'Keys (witLive7 π F hit D) ∨ (F.2.2 x).isSome) (v : Option Z) :
    ((D.1, D.2.1, Function.update D.2.2 x v), W', m') ∈ liveHit7 (M := M) π F hit :=
  mem_of_keys_witHit7 h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun x' hx' ↦ show (F.2.2 x').or (Function.update D.2.2 x v x') = (F.2.2 x').or (D.2.2 x')
      from or_update_eq fun e ↦ by subst e; exact hx.resolve_left (not_not_intro hx')

/-- **One live `h` row.** -/
theorem mem_liveHit7_update_h [DecidableEq Z] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ liveHit7 (M := M) π F hit) {z : Z}
    (hz : z ∉ hKeys (witLive7 π F hit D) ∨ (F.1 z).isSome) (v : Option X) :
    ((Function.update D.1 z v, D.2.1, D.2.2), W', m') ∈ liveHit7 (M := M) π F hit :=
  mem_of_keys_witHit7 h
    (fun z' hz' ↦ show (F.1 z').or (Function.update D.1 z v z') = (F.1 z').or (D.1 z')
      from or_update_eq fun e ↦ by subst e; exact hz.resolve_left (not_not_intro hz'))
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Live

end leanSphincs.QuantumGame.Multi.Qrpm

end
