module

public import Proof.Qrpm.Assembly.EventFresh

@[expose] public section

/-!
# The shadow QRPM event: the virtual full frozen register beside the live databases

The QRPM event `Event.qrpmBad π N structTgt covTail d` of a state `(D, W, m)` reads the union of
the **actual** hardwired cells `W` and the live databases `D`. While rows are still being installed
(`W` grows inside the full frozen register `F`), that union changes with `W`. The shadow event
`shadowBad π N F structTgt covTail d` reads the union `union F D` of the **virtual full** frozen
register `F` and the live databases instead, and ignores the actual `W` altogether:
`(D, W, m) ∈ shadowBad … ↔ (D, F, m) ∈ qrpmBad …` (`mem_shadowBad_iff`).

Uniform conclusions, for **every** actual `W` (no relation between `W` and `F` needed):

* `slice_shadowBad`: the slice at `(W, m)` is the slice of `qrpmBad` at `(F, m)`;
* `upClosed_slice_shadowBad`, `freshBound_slice_shadowBad`: exact upward closure and the fresh rate
  `qrpmRate (N + T) d` below `T` database entries (the cap `dbGrade F ≤ N` is part of the event, the
  rate holds for every `F`);
* `mem_shadowBad_indep`: membership does not depend on `W`.

Transfer from the physical register (`W` a submap of `F`, `Sub W F`; the live databases free on the
hidden keys `F \ W`, `NoContact F W D`; all three channels `h`, `k`, `k'`):

* `extendsAll_union_of_sub`: `union F D` extends `union W D` cell by cell, with no injectivity
  hypothesis on the hidden rows;
* `heldBy_union_of_sub`, `reaches_union_of_sub`: every held read and every reaching tail against
  `union W D` is held / reaches against `union F D`;
* `mem_shadowBad_of_struct`, `mem_shadowBad_of_cov`, `mem_shadowBad_of_mem_qrpmBad`: a structural or
  coverage hit against `union W D` is a shadow hit, given `dbGrade F ≤ N` and the targets of `W`
  among those of `F`; `mem_shadowBad_of_mem_qrpmBad_uniform`, `qrpmBad_subset_shadowBad`: for
  targets that do not read the hardwired register, with no further hypothesis.

Installation (`W ⊆ W' ⊆ F`, `D` unchanged): `noContact_install` (no contact persists),
`noContact_restrict`, `extendsAll_union_install`, `mem_qrpmBad_install` (the physical event only
grows as rows are installed), while the shadow event stays the same set (`mem_shadowBad_indep`).

No phantom rows (`Hidden`): a hidden row is absent from the physical union
(`union_h_eq_none_of_hidden`, …), the physical union is the shadow union off the hidden rows
(`union_h_eq_of_not_hidden`, …), held physical reads avoid hidden rows
(`not_hidden_of_heldBy`), every block of a physical tail has a present `k` row
(`IsTail.k_ne_none`, `not_reaches_of_k_none`), and a physical tail runs through every row of the
shadow path of its prefixes (`IsTail.forced_rows`) and its final `h` row (`Reaches.forced_h`,
`Reaches.eq_of_reaches`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Shadow

open _root_.Quantum _root_.Quantum.Sponge
open _root_.Quantum.Qrom (Bits)
open Event

/-! ## Submaps, hidden rows and no contact -/

section Generic

variable {X Z : Type}

/-- `W` is a submap of `F` in all three channels. -/
def Sub (W F : DbReg X Z) : Prop :=
  (∀ z w, W.1 z = some w → F.1 z = some w) ∧ (∀ x a, W.2.1 x = some a → F.2.1 x = some a) ∧
    ∀ x a, W.2.2 x = some a → F.2.2 x = some a

theorem Sub.refl (W : DbReg X Z) : Sub W W :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

theorem Sub.trans {W W' F : DbReg X Z} (h1 : Sub W W') (h2 : Sub W' F) : Sub W F :=
  ⟨fun z w h ↦ h2.1 z w (h1.1 z w h), fun x a h ↦ h2.2.1 x a (h1.2.1 x a h),
    fun x a h ↦ h2.2.2 x a (h1.2.2 x a h)⟩

/-- **No contact**: the live databases `D` hold no cell at a hidden key, a key `F` holds and `W`
does not. -/
def NoContact (F W D : DbReg X Z) : Prop :=
  (∀ z, W.1 z = none → F.1 z ≠ none → D.1 z = none) ∧
    (∀ x, W.2.1 x = none → F.2.1 x ≠ none → D.2.1 x = none) ∧
    ∀ x, W.2.2 x = none → F.2.2 x ≠ none → D.2.2 x = none

/-- Nothing is hidden when the actual register is the full one. -/
theorem noContact_self (W D : DbReg X Z) : NoContact W W D :=
  ⟨fun _ h h' ↦ absurd h h', fun _ h h' ↦ absurd h h', fun _ h h' ↦ absurd h h'⟩

private theorem none_of_sub {Y : Type} {w w' : Option Y} (hs : ∀ v, w = some v → w' = some v)
    (h : w' = none) : w = none := by
  cases hw : w with
  | none => rfl
  | some v =>
    have e := hs v hw
    rw [h] at e
    cases e

private theorem ne_none_of_sub {Y : Type} {w w' : Option Y} (hs : ∀ v, w = some v → w' = some v)
    (h : w ≠ none) : w' ≠ none := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
  rw [hs v hv]
  exact Option.some_ne_none v

/-- **No contact persists** when rows are installed: `F \ W'` is inside `F \ W`. -/
theorem noContact_install {F W W' D : DbReg X Z} (hWW' : Sub W W') (hc : NoContact F W D) :
    NoContact F W' D :=
  ⟨fun z h hF ↦ hc.1 z (none_of_sub (hWW'.1 z) h) hF,
    fun x h hF ↦ hc.2.1 x (none_of_sub (hWW'.2.1 x) h) hF,
    fun x h hF ↦ hc.2.2 x (none_of_sub (hWW'.2.2 x) h) hF⟩

/-- No contact with `F \ W` is no contact with `W' \ W` for `W' ⊆ F`. -/
theorem noContact_restrict {F W W' D : DbReg X Z} (hW'F : Sub W' F) (hc : NoContact F W D) :
    NoContact W' W D :=
  ⟨fun z h hW' ↦ hc.1 z h (ne_none_of_sub (hW'F.1 z) hW'),
    fun x h hW' ↦ hc.2.1 x h (ne_none_of_sub (hW'F.2.1 x) hW'),
    fun x h hW' ↦ hc.2.2 x h (ne_none_of_sub (hW'F.2.2 x) hW')⟩

/-- The `or` of a submap cell over a cell that is free whenever the submap is hidden. -/
theorem or_of_sub {Y : Type} {w f d : Option Y} (hs : ∀ v, w = some v → f = some v)
    (hc : w = none → f ≠ none → d = none) {v : Y} (h : w.or d = some v) : f.or d = some v := by
  cases w with
  | some a => rw [hs a rfl]; exact h
  | none =>
    cases f with
    | none => exact h
    | some b =>
      rw [hc rfl (Option.some_ne_none b)] at h
      simp at h

/-- The size of a submap's database is at most the size of the larger database. -/
theorem size_le_of_sub {A Y : Type} [Fintype A] {w f : Database A Y}
    (hs : ∀ a v, w a = some v → f a = some v) : w.size ≤ f.size := by
  unfold Database.size
  refine Finset.card_le_card fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at ha ⊢
  obtain ⟨v, hv⟩ := ha
  exact ⟨v, hs a v hv⟩

/-- A submap has at most the grade of the larger register. -/
theorem Sub.dbGrade_le [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {W F : DbReg X Z}
    (h : Sub W F) :
    dbGrade W ≤ dbGrade F := by
  unfold dbGrade
  exact max_le_max (size_le_of_sub h.1) (max_le_max (size_le_of_sub h.2.1) (size_le_of_sub h.2.2))

/-- A hidden `h` row is absent from the physical union. -/
theorem union_h_eq_none_of_hidden {F W D : DbReg X Z} (hc : NoContact F W D) {z : Z}
    (hW : W.1 z = none) (hF : F.1 z ≠ none) : (hwView W D).1 z = none := by
  show (W.1 z).or (D.1 z) = none
  simp [hW, hc.1 z hW hF]

theorem union_k_eq_none_of_hidden {F W D : DbReg X Z} (hc : NoContact F W D) {x : X}
    (hW : W.2.1 x = none) (hF : F.2.1 x ≠ none) : (hwView W D).2.1 x = none := by
  show (W.2.1 x).or (D.2.1 x) = none
  simp [hW, hc.2.1 x hW hF]

theorem union_k'_eq_none_of_hidden {F W D : DbReg X Z} (hc : NoContact F W D) {x : X}
    (hW : W.2.2 x = none) (hF : F.2.2 x ≠ none) : (hwView W D).2.2 x = none := by
  show (W.2.2 x).or (D.2.2 x) = none
  simp [hW, hc.2.2 x hW hF]

private theorem or_eq_of_not_hidden {Y : Type} {w f d : Option Y}
    (hs : ∀ v, w = some v → f = some v) (hn : ¬(w = none ∧ f ≠ none)) : w.or d = f.or d := by
  cases w with
  | some a => rw [hs a rfl]
  | none =>
    cases f with
    | none => rfl
    | some b => exact absurd ⟨rfl, Option.some_ne_none b⟩ hn

/-- **Off the hidden rows the physical union is the shadow union**, channel `h`. -/
theorem union_h_eq_of_not_hidden {F W D : DbReg X Z} (hs : Sub W F) {z : Z}
    (hn : ¬(W.1 z = none ∧ F.1 z ≠ none)) : (hwView W D).1 z = (hwView F D).1 z :=
  or_eq_of_not_hidden (hs.1 z) hn

theorem union_k_eq_of_not_hidden {F W D : DbReg X Z} (hs : Sub W F) {x : X}
    (hn : ¬(W.2.1 x = none ∧ F.2.1 x ≠ none)) : (hwView W D).2.1 x = (hwView F D).2.1 x :=
  or_eq_of_not_hidden (hs.2.1 x) hn

theorem union_k'_eq_of_not_hidden {F W D : DbReg X Z} (hs : Sub W F) {x : X}
    (hn : ¬(W.2.2 x = none ∧ F.2.2 x ≠ none)) : (hwView W D).2.2 x = (hwView F D).2.2 x :=
  or_eq_of_not_hidden (hs.2.2 x) hn

/-- A read whose point is a hidden row of its channel. -/
def Hidden (F W : DbReg X Z) : SpongeRead X Z → Prop
  | .h z _ => W.1 z = none ∧ F.1 z ≠ none
  | .k x _ => W.2.1 x = none ∧ F.2.1 x ≠ none
  | .k' x _ => W.2.2 x = none ∧ F.2.2 x ≠ none

variable [AddCommGroup Z]

/-- **No phantom hidden row is read**: a read held by the physical union is not at a hidden row. -/
theorem not_hidden_of_heldBy {F W D : DbReg X Z} (hc : NoContact F W D) {e : SpongeRead X Z}
    (h : e.HeldBy (union W D)) : ¬Hidden F W e := by
  cases e with
  | h z a =>
    rintro ⟨hW, hF⟩
    have e := union_h_eq_none_of_hidden hc hW hF
    change (hwView W D).1 z = some a at h
    rw [e] at h
    cases h
  | k x a =>
    rintro ⟨hW, hF⟩
    have e := union_k_eq_none_of_hidden hc hW hF
    change (hwView W D).2.1 x = some a at h
    rw [e] at h
    cases h
  | k' x a =>
    rintro ⟨hW, hF⟩
    have e := union_k'_eq_none_of_hidden hc hW hF
    change (hwView W D).2.2 x = some a at h
    rw [e] at h
    cases h

/-- **The shadow union extends the physical union**, in all three channels, for `W ⊆ F` and live
databases free on the hidden keys. -/
theorem extendsAll_union_of_sub {F W D : DbReg X Z} (hs : Sub W F) (hc : NoContact F W D) :
    ExtendsAll (union F D) (union W D) :=
  ⟨⟨fun x _ h ↦ or_of_sub (hs.2.1 x) (hc.2.1 x) h, fun x _ h ↦ or_of_sub (hs.2.2 x) (hc.2.2 x) h⟩,
    fun z _ h ↦ or_of_sub (hs.1 z) (hc.1 z) h⟩

/-- A read held by a database is held by every extension. -/
theorem heldBy_of_extendsAll {U V : Dbs X Z} (hE : ExtendsAll V U) {e : SpongeRead X Z}
    (h : e.HeldBy U) : e.HeldBy V := by
  cases e with
  | h z a => exact hE.2 z a h
  | k x a => exact hE.1.1 x a h
  | k' x a => exact hE.1.2 x a h

/-- **Every held physical read is held by the shadow union.** -/
theorem heldBy_union_of_sub {F W D : DbReg X Z} (hs : Sub W F) (hc : NoContact F W D)
    {l : List (SpongeRead X Z)} (h : ∀ e ∈ l, e.HeldBy (union W D)) :
    ∀ e ∈ l, e.HeldBy (union F D) :=
  fun e he ↦ heldBy_of_extendsAll (extendsAll_union_of_sub hs hc) (h e he)

/-- **Every physical reaching tail reaches the same output against the shadow union.** -/
theorem reaches_union_of_sub [AddCommGroup X] {Y : Type} {π : Equiv.Perm (X × Z)} {out : X → Y}
    {F W D : DbReg X Z} (hs : Sub W F) (hc : NoContact F W D) {t : List X} {v : Y}
    (h : Reaches π (union W D) out t v) : Reaches π (union F D) out t v :=
  h.mono (extendsAll_union_of_sub hs hc)

/-- **Installation**: for `W ⊆ W' ⊆ F` and no contact with `F \ W`, the union grows through
`union W' D` to `union F D`, and no contact with `F \ W'` persists. -/
theorem extendsAll_union_install {F W W' D : DbReg X Z} (hWW' : Sub W W') (hW'F : Sub W' F)
    (hc : NoContact F W D) :
    ExtendsAll (union W' D) (union W D) ∧ ExtendsAll (union F D) (union W' D) ∧
      NoContact F W' D :=
  ⟨extendsAll_union_of_sub hWW' (noContact_restrict hW'F hc),
    extendsAll_union_of_sub hW'F (noContact_install hWW' hc), noContact_install hWW' hc⟩

/-- A target event, enlarged database and targets: membership persists. -/
theorem targetBad_transfer [AddCommGroup X] {Y : Type} {π : Equiv.Perm (X × Z)} {out : X → Y}
    {tgt tgt' : List X → Option Y} {U V : Dbs X Z} (hE : ExtendsAll V U)
    (ht : ∀ t y, tgt t = some y → tgt' t = some y) (h : U ∈ TargetBad π out tgt) :
    V ∈ TargetBad π out tgt' :=
  TargetBad.mono hE (targetBad_mono ht h)

/-! ### Physical tails need their rows -/

section Tails

variable [AddCommGroup X] {π : Equiv.Perm (X × Z)}

/-- Every block of a tail has a present `k` row. -/
theorem IsTail.k_ne_none {U : Dbs X Z} {t : List X} {z : Z} (h : IsTail π U t z) :
    ∀ b ∈ t, U.k b ≠ none := by
  induction h with
  | nil => intro b hb; cases hb
  | snoc _ hk _ _ ih =>
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ih b hb
    · rw [List.mem_singleton.1 hb, hk]
      exact Option.some_ne_none _

/-- **A tail with a block of absent `k` row reaches nothing.** -/
theorem not_reaches_of_k_none {Y : Type} {out : X → Y} {U : Dbs X Z} {t : List X} {b : X}
    (hb : b ∈ t) (hk : U.k b = none) (v : Y) : ¬Reaches π U out t v := by
  rintro ⟨z, xi, w, hht, -, -⟩
  exact IsTail.k_ne_none hht.isTail b hb hk

/-- A prefix of a tail is a tail. -/
theorem IsTail.of_append {U : Dbs X Z} {t : List X} (s : List X) {z : Z}
    (h : IsTail π U (t ++ s) z) : ∃ z', IsTail π U t z' := by
  induction s using List.reverseRecOn generalizing z with
  | nil => exact ⟨z, by simpa using h⟩
  | append_singleton s b ih =>
    rw [← List.append_assoc] at h
    obtain ⟨zp, -, -, -, -, ht, -⟩ := isTail_snoc_iff.1 h
    exact ih ht

/-- **A physical tail runs through every row of the shadow path of its prefixes**: if `V` extends
`U`, the round on block `xp` from the `V`-tail `t0` enters `π` at `(xp, zp + a)` and leaves at
`(xi, zi)`, and `t0 ++ [xp] ++ s` is a `U`-tail, then `U` holds the `k` row `(xp, a)` and some
`k'` row at `xi`. -/
theorem IsTail.forced_rows {U V : Dbs X Z} (hE : Extends V U) {t0 s : List X} {xp xi : X}
    {zp a zi z : Z} (hU : IsTail π U (t0 ++ [xp] ++ s) z) (hV : IsTail π V t0 zp)
    (ha : V.k xp = some a) (hπ : π (xp, zp + a) = (xi, zi)) :
    U.k xp = some a ∧ ∃ b, U.k' xi = some b := by
  obtain ⟨z1, h1⟩ := IsTail.of_append s hU
  obtain ⟨zp', a', xi', zi', b', ht', hk', hπ', hk'', -⟩ := isTail_snoc_iff.1 h1
  obtain rfl := (ht'.mono hE).unique hV
  obtain rfl := Option.some_injective _ ((hE.1 _ _ hk').symm.trans ha)
  rw [hπ, Prod.mk.injEq] at hπ'
  obtain ⟨rfl, rfl⟩ := hπ'
  exact ⟨hk', b', hk''⟩

/-- **A physical reach runs through the final `h` row of the shadow head-tail.** -/
theorem Reaches.forced_h {Y : Type} {out : X → Y} {U V : Dbs X Z} (hE : ExtendsAll V U)
    {t : List X} {v : Y} (hU : Reaches π U out t v) {z0 : Z} {xi0 : X}
    (hV : IsHeadTail π V t z0 xi0) : ∃ w, U.h z0 = some w ∧ v = out (xi0 + w) := by
  obtain ⟨z, xi, w, hht, hw, rfl⟩ := hU
  obtain ⟨rfl, rfl⟩ := (hht.mono hE.1).unique hV
  exact ⟨w, hw, rfl⟩

/-- **A physical reach gives the shadow output**: if `V` extends `U`, a tail reaching `v` in `U`
(through `out`) and the full rate `x` in `V` has `v = out x`. -/
theorem Reaches.eq_of_reaches {Y : Type} {out : X → Y} {U V : Dbs X Z} (hE : ExtendsAll V U)
    {t : List X} {v : Y} {x : X} (hU : Reaches π U out t v) (hV : Reaches π V id t x) :
    v = out x := by
  obtain ⟨z, xi, w, hht, hw, rfl⟩ := hU
  obtain ⟨z', xi', w', hht', hw', rfl⟩ := hV
  obtain ⟨rfl, rfl⟩ := (hht.mono hE.1).unique hht'
  obtain rfl := Option.some_injective _ ((hE.2 _ _ hw).symm.trans hw')
  rfl

end Tails

end Generic

/-! ## The shadow event at Keccak sizes -/

section Keccak

variable [Params] {M : Type}

variable (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (N : ℕ) (F : Hw KeccakRate KeccakCapacity)
  (structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160))
  (covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool)
  (d : Multiset Security.ForsPrice.View) in
/-- **The shadow QRPM event**: the QRPM event of the virtual full frozen register `F` beside the
live databases, ignoring the actual hardwired cells. -/
noncomputable def shadowBad : Set (HwReg KeccakRate KeccakCapacity M) :=
  {x | (x.1, F, x.2.2) ∈ qrpmBad π N structTgt covTail d}

variable {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {N : ℕ} {F : Hw KeccakRate KeccakCapacity}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Option (Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

theorem mem_shadowBad_iff {D : DbReg KeccakRate KeccakCapacity} {W : Hw KeccakRate KeccakCapacity}
    {m : M} : (D, W, m) ∈ shadowBad π N F structTgt covTail d ↔
      (D, F, m) ∈ qrpmBad π N structTgt covTail d :=
  Iff.rfl

/-- **The shadow event does not read the actual hardwired cells.** -/
theorem mem_shadowBad_indep {D : DbReg KeccakRate KeccakCapacity}
    (W W' : Hw KeccakRate KeccakCapacity) (m : M) :
    (D, W, m) ∈ shadowBad π N F structTgt covTail d ↔
      (D, W', m) ∈ shadowBad π N F structTgt covTail d :=
  Iff.rfl

/-- The slice of the shadow event at any actual `W` is the slice of the QRPM event at `F`. -/
theorem slice_shadowBad (W : Hw KeccakRate KeccakCapacity) (m : M) :
    slice (shadowBad π N F structTgt covTail d) W m = slice (qrpmBad π N structTgt covTail d) F m :=
  Set.ext fun _ ↦ Iff.rfl

/-- **Every slice of the shadow event is upward closed**, at every actual `W`. -/
theorem upClosed_slice_shadowBad (W : Hw KeccakRate KeccakCapacity) (m : M) :
    UpClosed (slice (shadowBad π N F structTgt covTail d) W m) := by
  rw [slice_shadowBad]
  exact upClosed_slice_qrpmBad F m

/-- The shadow start, at any actual `W`, is outside exactly when the frozen register alone is. -/
theorem start_not_mem_shadowBad_iff (W : Hw KeccakRate KeccakCapacity) (m : M) :
    ((Database.empty, Database.empty, Database.empty), W, m) ∉ shadowBad π N F structTgt covTail d ↔
      ((Database.empty, Database.empty, Database.empty), F, m) ∉ qrpmBad π N structTgt covTail d :=
  Iff.rfl

/-- A fresh bound transfers along an equality of sets, whatever the decision instances. -/
theorem freshBound_congr {S S' : Set (Dbs KeccakRate KeccakCapacity)} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S')] {t : ℕ} {ε : ENNReal} (e : S' = S) (h : FreshBound S t ε) :
    FreshBound S' t ε := by
  subst e
  convert h

open scoped Classical in
/-- **The fresh bound of every shadow slice** below `T` database entries, at every actual `W`:
`qrpmRate (N + T) d`. -/
theorem freshBound_slice_shadowBad (hπ : PermGood π 18) (T : ℕ) (W : Hw KeccakRate KeccakCapacity)
    (m : M) : FreshBound (slice (shadowBad π N F structTgt covTail d) W m) T (qrpmRate (N + T) d) := by
  exact freshBound_congr (slice_shadowBad W m) (freshBound_slice_qrpmBad hπ T F m)

/-- Coverage targets of `W` among those of `F`. -/
theorem covTgt_mono {W W' : Hw KeccakRate KeccakCapacity} {m : M}
    (hcov : ∀ t, covTail W m t = true → covTail W' m t = true) :
    ∀ t v, covTgt covTail W m t = some v → covTgt covTail W' m t = some v := by
  intro t v h
  unfold covTgt at h ⊢
  split_ifs at h with hw
  simpa [hcov t hw] using h

/-- **The physical event grows as rows are installed**: for `W ⊆ W'` with the live databases free on
`W' \ W`, `dbGrade W' ≤ N` and the targets of `W` among those of `W'`. -/
theorem mem_qrpmBad_install {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m : M} (hs : Sub W W') (hc : NoContact W' W D)
    (hN : dbGrade W' ≤ N) (hst : ∀ t v, structTgt W m t = some v → structTgt W' m t = some v)
    (hcov : ∀ t, covTail W m t = true → covTail W' m t = true)
    (h : (D, W, m) ∈ qrpmBad π N structTgt covTail d) :
    (D, W', m) ∈ qrpmBad π N structTgt covTail d := by
  have hE := extendsAll_union_of_sub hs hc
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨hN, targetBad_transfer hE hst h⟩
  · exact .inr ⟨hN, targetBad_transfer hE (covTgt_mono hcov) h⟩

/-- **A physical hit is a shadow hit**: for `W ⊆ F` with the live databases free on `F \ W`,
`dbGrade F ≤ N` and the targets of `W` among those of `F`, at every actual `W'`. -/
theorem mem_shadowBad_of_mem_qrpmBad {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M} (hs : Sub W F) (hc : NoContact F W D)
    (hF : dbGrade F ≤ N) (hst : ∀ t v, structTgt W m t = some v → structTgt F m t = some v)
    (hcov : ∀ t, covTail W m t = true → covTail F m t = true)
    (h : (D, W, m) ∈ qrpmBad π N structTgt covTail d) (W' : Hw KeccakRate KeccakCapacity) :
    (D, W', m) ∈ shadowBad π N F structTgt covTail d :=
  mem_shadowBad_iff.2 (mem_qrpmBad_install hs hc hF hst hcov h)

/-- **Uniform transfer** for targets that do not read the hardwired register. -/
theorem mem_shadowBad_of_mem_qrpmBad_uniform {sT : M → List KeccakRate → Option (Bits 160)}
    {cT : M → List KeccakRate → Bool} {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} {m : M} (hs : Sub W F) (hc : NoContact F W D)
    (hF : dbGrade F ≤ N) (h : (D, W, m) ∈ qrpmBad π N (fun _ ↦ sT) (fun _ ↦ cT) d)
    (W' : Hw KeccakRate KeccakCapacity) :
    (D, W', m) ∈ shadowBad π N F (fun _ ↦ sT) (fun _ ↦ cT) d :=
  mem_shadowBad_of_mem_qrpmBad (structTgt := fun _ ↦ sT) (covTail := fun _ ↦ cT) hs hc hF
    (fun _ _ h ↦ h) (fun _ h ↦ h) h W'

/-- **The physical event on no-contact states lies inside the shadow event**, for targets that do
not read the hardwired register. -/
theorem qrpmBad_subset_shadowBad {sT : M → List KeccakRate → Option (Bits 160)}
    {cT : M → List KeccakRate → Bool} (hF : dbGrade F ≤ N) :
    {x : HwReg KeccakRate KeccakCapacity M | Sub x.2.1 F ∧ NoContact F x.2.1 x.1} ∩
        qrpmBad π N (fun _ ↦ sT) (fun _ ↦ cT) d ⊆
      shadowBad π N F (fun _ ↦ sT) (fun _ ↦ cT) d := by
  rintro ⟨D, W, m⟩ ⟨⟨hs, hc⟩, h⟩
  exact mem_shadowBad_of_mem_qrpmBad_uniform hs hc hF h W

/-- **A physical structural hit is a shadow hit**: a tail of `union W D` reaching its target at
`F`. -/
theorem mem_shadowBad_of_struct {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m : M} (hs : Sub W F) (hc : NoContact F W D)
    (hF : dbGrade F ≤ N) {t : List KeccakRate} {y : Bits 160} (ht : structTgt F m t = some y)
    (hr : Reaches π (union W D) truncate160 t y) :
    (D, W', m) ∈ shadowBad π N F structTgt covTail d :=
  mem_shadowBad_iff.2 (mem_qrpmBad_of_struct hF ht (reaches_union_of_sub hs hc hr))

/-- **A physical coverage hit is a shadow hit.** -/
theorem mem_shadowBad_of_cov {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m : M} (hs : Sub W F) (hc : NoContact F W D)
    (hF : dbGrade F ≤ N) {t : List KeccakRate} (ht : covTail F m t = true) {x : KeccakRate}
    (hr : Reaches π (union W D) id t x)
    (hx : Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d) :
    (D, W', m) ∈ shadowBad π N F structTgt covTail d :=
  mem_shadowBad_iff.2 (mem_qrpmBad_of_cov hF ht (reaches_union_of_sub hs hc hr) hx)

end Keccak

end leanSphincs.QuantumGame.Qrpm.Shadow

end
