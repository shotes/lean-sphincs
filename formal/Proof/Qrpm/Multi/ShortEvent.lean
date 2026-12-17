module

public import Proof.Qrpm.Multi.Owner
public import Proof.Qrpm.Multi.Witness
public import Proof.Qrpm.Parallel.ShortEvent

@[expose] public section

/-!
# The joint short event `B7` of `n` users

One event for all users, read on the union `union F D` of one frozen register `F` (the whole
forest and trial registry) and the live databases:

`KeyBad7ₙ π str cov d U`: failure of `Good7`, or a short tail `t` reaching a full rate `x` such
that for **one** user `i` either `str i t = some (truncate160 x)` (a structural target of `i`) or
`cov i t` holds and `x` is covered by `d i` (an eligible digest tail of `i` covered by `i`'s own
completed disclosure). The existential over `i` sits inside the one event (`hitₙ`), never outside
a union of `n` events.

* `keyBad7ₙ_iff`: the event is `¬Good7 ∨ ∃ i, Short.KeyBad7 π (str i) (cov i) (d i)`; so it lies in
  the per-user scalar events (`shadow7ₙ_subset_shadowBad`, never the converse).
* `shadow7ₙ`: the event of the hardwired register, blind to the actual hardwired cells and the
  memory (`mem_shadow7ₙ_blind`), upward closed on every slice (`upClosed_slice_shadow7ₙ`),
  monotone in the disclosures (`shadow7ₙ_mono`) and in the coverage tails (`shadow7ₙ_mono_cov`).
* `mem_shadow7ₙ_of_struct`, `…_of_cov`, `…_of_hit` and the physical forms `…_sub`: what puts a
  state in the event, at the selected user only.
* `mem_shadow7ₙ_update_k`, `…_k'`, `…_h`: one witness of at most `28` rows per bad state.
* `OwnerUnique`: at most one structural owner and at most one coverage owner per tail, and no tail
  both; `ownerUnique_strAt_covAt` at actual words (`Function.Injective A`).
* `not_keyBad7ₙ_of_static`: a union whose every reached short tail is static carries no target of
  any user, for every disclosure (zero initial bank).
* `bad7ₙ`, `bookBad7ₙ`: the instance at the selection vector `sel` and the signed vector `signed`
  (the journals' visited pairs); `bookBad7ₙ_anti_pages`: more pages, a smaller event.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Sponge.Short
open _root_.Quantum.Qrom (Bits)
open leanSphincs.QuantumGame.Qrpm (Event.covOut ScanTarget.covTgtC)

section Keccak

variable [leanSphincs.Params] {n : ℕ}

/-- **The joint hit relation**: a structural target of one user, or a covered digest tail of one
user at that user's own disclosure. -/
def hitₙ (str : Fin n → List KeccakRate → Option (Bits 160)) (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) (t : List KeccakRate)
    (x : KeccakRate) : Prop :=
  ∃ i, str i t = some (truncate160 x) ∨ (cov i t = true ∧ Event.covOut (d i) x = true)

/-- **The joint short event of a database triple.** -/
def KeyBad7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : Fin n → List KeccakRate → Option (Bits 160)) (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View)
    (U : Dbs KeccakRate KeccakCapacity) : Prop :=
  U ∈ HitBad7 π (hitₙ str cov d)

variable {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {str str' : Fin n → List KeccakRate → Option (Bits 160)}
  {cov cov' : Fin n → List KeccakRate → Bool}
  {d d' : Fin n → Multiset leanSphincs.Security.ForsPrice.View}
  {U U' : Dbs KeccakRate KeccakCapacity}

/-- **The joint event is a union of the per-user scalar short events**, plus failure of
`Good7`. -/
theorem keyBad7ₙ_iff :
    KeyBad7ₙ π str cov d U ↔ ¬Good7 π U ∨ ∃ i, Short.KeyBad7 π (str i) (cov i) (d i) U := by
  constructor
  · rintro (h | ⟨t, x, ⟨i, hs | ⟨hc, hx⟩⟩, hr⟩)
    · exact .inl h
    · exact .inr ⟨i, .inl (mem_targetBad7_of_reach7 hs (reach7_iff_id.2 ⟨x, hr, rfl⟩))⟩
    · exact .inr ⟨i, .inr (mem_targetBad7_of_reach7 (covTgtC_eq_some_iff.2 ⟨hc, rfl⟩)
        (reach7_iff_id.2 ⟨x, hr, hx.symm⟩))⟩
  · rintro (h | ⟨i, (h | ⟨t, v, ht, hr⟩) | (h | ⟨t, v, ht, hr⟩)⟩)
    · exact .inl h
    · exact .inl h
    · obtain ⟨x, hr', rfl⟩ := reach7_iff_id.1 hr
      exact .inr ⟨t, x, ⟨i, .inl ht⟩, hr'⟩
    · exact .inl h
    · obtain ⟨x, hr', rfl⟩ := reach7_iff_id.1 hr
      obtain ⟨hc, hx⟩ := covTgtC_eq_some_iff.1 ht
      exact .inr ⟨t, x, ⟨i, .inr ⟨hc, hx⟩⟩, hr'⟩

/-- A per-user scalar short event lies in the joint event. -/
theorem keyBad7ₙ_of_keyBad7 (i : Fin n) (h : Short.KeyBad7 π (str i) (cov i) (d i) U) :
    KeyBad7ₙ π str cov d U :=
  keyBad7ₙ_iff.2 (.inr ⟨i, h⟩)

/-- **Upward closure** under extension of all three databases. -/
theorem KeyBad7ₙ.mono (hE : ExtendsAll U' U) (h : KeyBad7ₙ π str cov d U) :
    KeyBad7ₙ π str cov d U' :=
  HitBad7.mono hE h

/-- **Inflation** in every user's disclosure. -/
theorem hitₙ_mono_d (hd : ∀ i, d i ≤ d' i) {t : List KeccakRate} {x : KeccakRate}
    (h : hitₙ str cov d t x) : hitₙ str cov d' t x :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.imp id fun ⟨hc, hx⟩ ↦ ⟨hc, leanSphincs.QuantumGame.Qrpm.Room.covOut_mono (hd i) hx⟩⟩

/-- **More coverage tails** (and more structural targets), a larger event. -/
theorem hitₙ_mono (hs : ∀ i t v, str i t = some v → str' i t = some v)
    (hc : ∀ i t, cov i t = true → cov' i t = true) {t : List KeccakRate} {x : KeccakRate}
    (h : hitₙ str cov d t x) : hitₙ str' cov' d t x :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.imp (hs i t _) fun ⟨h1, hx⟩ ↦ ⟨hc i t h1, hx⟩⟩

theorem KeyBad7ₙ.mono_d (hd : ∀ i, d i ≤ d' i) (h : KeyBad7ₙ π str cov d U) :
    KeyBad7ₙ π str cov d' U :=
  hitBad7_mono (fun _ _ ↦ hitₙ_mono_d hd) h

/-- **The static exclusions give zero initial bank.** If a union `U` lies outside every
(unrestricted) target event whose target vanishes on the static paths `path k`, and no static path
carries a structural target or a coverage tail of any user, then `U` is outside the joint event for
every disclosure vector. -/
theorem not_keyBad7ₙ_of_static {ι : Type} (path : ι → List KeccakRate)
    (hU : ∀ (Y : Type) (out : KeccakRate → Y) (tgt : List KeccakRate → Option Y),
      (∀ k, tgt (path k) = none) → U ∉ TargetBad π out tgt)
    (hs : ∀ i k, str i (path k) = none) (hc : ∀ i k, cov i (path k) = false)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) : ¬KeyBad7ₙ π str cov d U := by
  rw [keyBad7ₙ_iff]
  rintro (h | ⟨i, h | h⟩)
  · exact hU Unit (fun _ ↦ ()) (fun _ ↦ none) (fun _ ↦ rfl) (.inl fun hg ↦ h hg.good7)
  · exact hU _ _ _ (hs i) (targetBad7_subset h)
  · refine hU _ _ _ (fun k ↦ ?_) (targetBad7_subset h)
    simp only [ScanTarget.covTgtC, hc i k, Bool.false_eq_true, ↓reduceIte]

/-! ## Ownership -/

/-- **Unique owners**: at most one user carries a structural target at a tail, at most one has it
as a coverage tail, and no tail is both. -/
structure OwnerUnique (str : Fin n → List KeccakRate → Option (Bits 160))
    (cov : Fin n → List KeccakRate → Bool) : Prop where
  str_unique : ∀ t i j (v v' : Bits 160), str i t = some v → str j t = some v' → i = j
  cov_unique : ∀ t i j, cov i t = true → cov j t = true → i = j
  sep : ∀ t i j (v : Bits 160), str i t = some v → cov j t = false

/-- **At a tail with a structural target, the joint hits are that owner's.** -/
theorem OwnerUnique.hit_of_str (hO : OwnerUnique str cov) {t : List KeccakRate} {i : Fin n}
    {v : Bits 160} (hv : str i t = some v) {x : KeccakRate} (h : hitₙ str cov d t x) :
    truncate160 x = v := by
  obtain ⟨j, hj | ⟨hc, -⟩⟩ := h
  · obtain rfl := hO.str_unique t i j v _ hv hj
    exact Option.some_inj.1 (hj.symm.trans hv)
  · rw [hO.sep t i j v hv] at hc
    cases hc

/-- **At a coverage tail, the joint hits are covered by the owner's disclosure.** -/
theorem OwnerUnique.hit_of_cov (hO : OwnerUnique str cov) {t : List KeccakRate} {i : Fin n}
    (hi : cov i t = true) {x : KeccakRate} (h : hitₙ str cov d t x) :
    Event.covOut (d i) x = true := by
  obtain ⟨j, hj | ⟨hc, hx⟩⟩ := h
  · rw [hO.sep t j i _ hj] at hi
    cases hi
  · obtain rfl := hO.cov_unique t i j hi hc
    exact hx

end Keccak

/-! ## The event of the hardwired register -/

section Shadow

variable [leanSphincs.Params] {n : ℕ} {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str str' : Fin n → List KeccakRate → Option (Bits 160)}
  {cov cov' : Fin n → List KeccakRate → Bool}
  {d d' : Fin n → Multiset leanSphincs.Security.ForsPrice.View}

/-- **The joint short shadow event**: `KeyBad7ₙ` of the union of the frozen register `F` and the
live databases. -/
abbrev shadow7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity)) (F : Hw KeccakRate KeccakCapacity)
    (str : Fin n → List KeccakRate → Option (Bits 160)) (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View) :
    Set (HwReg KeccakRate KeccakCapacity M) :=
  liveHit7 π F (hitₙ str cov d)

theorem mem_shadow7ₙ_iff {D : DbReg KeccakRate KeccakCapacity} {W : Hw KeccakRate KeccakCapacity}
    {m : M} : (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d ↔ KeyBad7ₙ π str cov d (union F D) :=
  Iff.rfl

/-- **Blind to the actual hardwired cells and the memory.** -/
theorem mem_shadow7ₙ_blind {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d ↔ (D, W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  Iff.rfl

/-- **Unchanged by updates masked by `F`.** -/
theorem mem_shadow7ₙ_congr_masked {D D' : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M}
    (h1 : ∀ z, F.1 z = none → D.1 z = D'.1 z) (h2 : ∀ x, F.2.1 x = none → D.2.1 x = D'.2.1 x)
    (h3 : ∀ x, F.2.2 x = none → D.2.2 x = D'.2.2 x) :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d ↔ (D', W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_liveHit7_congr_masked h1 h2 h3

/-- **The joint event is the union of the per-user scalar shadow events**, plus failure of
`Good7` on the union. -/
theorem mem_shadow7ₙ_iff_exists {s : HwReg KeccakRate KeccakCapacity M} :
    s ∈ shadow7ₙ (M := M) π F str cov d ↔
      ¬Good7 π (union F s.1) ∨ ∃ i, s ∈ Short.shadow7 (M := M) π F (str i) (cov i) (d i) :=
  keyBad7ₙ_iff

/-- **Inflation** in every user's disclosure. -/
theorem shadow7ₙ_mono (hd : ∀ i, d i ≤ d' i) :
    shadow7ₙ (M := M) π F str cov d ⊆ shadow7ₙ π F str cov d' :=
  liveHit7_mono fun _ _ ↦ hitₙ_mono_d hd

/-- **More structural targets and coverage tails, a larger event.** -/
theorem shadow7ₙ_mono_cov (hs : ∀ i t v, str i t = some v → str' i t = some v)
    (hc : ∀ i t, cov i t = true → cov' i t = true) :
    shadow7ₙ (M := M) π F str cov d ⊆ shadow7ₙ π F str' cov' d :=
  liveHit7_mono fun _ _ ↦ hitₙ_mono hs hc

/-- **Every slice is upward closed.** -/
theorem upClosed_slice_shadow7ₙ (W : Hw KeccakRate KeccakCapacity) (m : M) :
    UpClosed (slice (shadow7ₙ (M := M) π F str cov d) W m) :=
  upClosed_slice_liveHit7 W m

/-- **Into the unrestricted per-user event**: at `dbGrade F ≤ N`, a member of the joint event is in
the shadow event of one user, at any larger structural targets `str'` (such as the unfiltered
mixed targets); `i₀` pays the failure of `Good7`. -/
theorem shadow7ₙ_subset_shadowBad {N : ℕ} (hF : dbGrade F ≤ N) (i₀ : Fin n)
    (hs : ∀ i t v, str i t = some v → str' i t = some v) {s : HwReg KeccakRate KeccakCapacity M}
    (h : s ∈ shadow7ₙ (M := M) π F str cov d) :
    ∃ i, s ∈ leanSphincs.QuantumGame.Qrpm.Shadow.shadowBad π N F (fun _ _ ↦ str' i)
      (fun _ _ ↦ cov i) (d i) := by
  obtain ⟨D, W, m⟩ := s
  rcases mem_shadow7ₙ_iff_exists.1 h with hg | ⟨i, hi⟩
  · exact ⟨i₀, shadow7_subset_shadowBad hF (mem_shadow7_of_not_good7 hg W m)⟩
  · refine ⟨i, shadow7_subset_shadowBad hF ?_⟩
    exact KeyBad7.mono_cov (fun _ h ↦ h)
      (hi.imp (fun h ↦ targetBad7_mono (fun t v ht ↦ hs i t v ht) h) id)

/-! ### What puts a state in the event -/

theorem mem_shadow7ₙ_of_not_good7 {D : DbReg KeccakRate KeccakCapacity}
    (h : ¬Good7 π (union F D)) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_hitBad7_of_not_good7 h

/-- **A structural short reach of user `i`** on the union. -/
theorem mem_shadow7ₙ_of_struct {D : DbReg KeccakRate KeccakCapacity} (i : Fin n)
    {t : List KeccakRate} {v : Bits 160} (ht : str i t = some v)
    (hr : Reach7 π (union F D) truncate160 t v) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d := by
  obtain ⟨x, hr', rfl⟩ := reach7_iff_id.1 hr
  exact mem_hitBad7_of_reach7 ⟨i, .inl ht⟩ hr'

/-- **A covered short digest reach of user `i`**, covered by `i`'s own disclosure. -/
theorem mem_shadow7ₙ_of_cov {D : DbReg KeccakRate KeccakCapacity} (i : Fin n)
    {t : List KeccakRate} (ht : cov i t = true) {x : KeccakRate}
    (hr : Reach7 π (union F D) id t x)
    (hx : leanSphincs.Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      leanSphincs.Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) (d i))
    (W : Hw KeccakRate KeccakCapacity) (m : M) :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_hitBad7_of_reach7
    ⟨i, .inr ⟨ht, (leanSphincs.QuantumGame.Qrpm.Event.covOut_eq_true_iff (d i) x).2 hx⟩⟩ hr

/-- **A physical structural short reach of user `i`** (`W ⊆ F`, no contact with `F \ W`). -/
theorem mem_shadow7ₙ_of_struct_sub {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} (hs : leanSphincs.QuantumGame.Qrpm.Shadow.Sub W F)
    (hc : leanSphincs.QuantumGame.Qrpm.Shadow.NoContact F W D) (i : Fin n) {t : List KeccakRate}
    {v : Bits 160} (ht : str i t = some v) (hr : Reach7 π (union W D) truncate160 t v)
    (W' : Hw KeccakRate KeccakCapacity) (m : M) : (D, W', m) ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_shadow7ₙ_of_struct i ht
    (hr.mono (leanSphincs.QuantumGame.Qrpm.Shadow.extendsAll_union_of_sub hs hc)) W' m

/-- **A physical covered short digest reach of user `i`.** -/
theorem mem_shadow7ₙ_of_cov_sub {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} (hs : leanSphincs.QuantumGame.Qrpm.Shadow.Sub W F)
    (hc : leanSphincs.QuantumGame.Qrpm.Shadow.NoContact F W D) (i : Fin n) {t : List KeccakRate}
    (ht : cov i t = true) {x : KeccakRate} (hr : Reach7 π (union W D) id t x)
    (hx : leanSphincs.Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      leanSphincs.Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) (d i))
    (W' : Hw KeccakRate KeccakCapacity) (m : M) : (D, W', m) ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_shadow7ₙ_of_cov i ht
    (hr.mono (leanSphincs.QuantumGame.Qrpm.Shadow.extendsAll_union_of_sub hs hc)) hx W' m

/-- **A shadow hit of the selected user `i`** at its own targets (each on a short tail) is in the
joint event; no union over possible targets after the run. -/
theorem mem_shadow7ₙ_of_hit {D : DbReg KeccakRate KeccakCapacity} {m : M} (i : Fin n)
    (hs : ∀ t v, str i t = some v → t.length ≤ 7) (hc : ∀ t, cov i t = true → t.length ≤ 7)
    (h : leanSphincs.QuantumGame.Qrpm.Shadow.ShadowHit π F (fun _ _ ↦ str i)
      (fun _ _ ↦ cov i) (d i) D m) (W : Hw KeccakRate KeccakCapacity) :
    (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d := by
  rcases h with ⟨tl, v, ht, hr⟩ | ⟨tl, x, ht, hr, hx⟩
  · exact mem_shadow7ₙ_of_struct i ht ⟨hr, hs _ _ ht⟩ W m
  · exact mem_shadow7ₙ_of_cov i ht ⟨hr, hc _ ht⟩ hx W m

/-! ### One positive witness per bad state -/

/-- The fixed witness of a state (at most `28` rows of the union). -/
noncomputable def wit7ₙ (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : Fin n → List KeccakRate → Option (Bits 160))
    (cov : Fin n → List KeccakRate → Bool)
    (d : Fin n → Multiset leanSphincs.Security.ForsPrice.View)
    (D : DbReg KeccakRate KeccakCapacity) : List (SpongeRead KeccakRate KeccakCapacity) :=
  witLive7 π F (hitₙ str cov d) D

theorem wit7ₙ_length_le (D : DbReg KeccakRate KeccakCapacity) :
    (wit7ₙ π F str cov d D).length ≤ 28 :=
  witLive7_length_le D

/-- **Live rows off the witness do not matter.** -/
theorem mem_shadow7ₙ_of_keys {D D' : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M}
    (h : (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d)
    (hh : ∀ z ∈ hKeys (wit7ₙ π F str cov d D), D'.1 z = D.1 z)
    (hk : ∀ x ∈ kKeys (wit7ₙ π F str cov d D), D'.2.1 x = D.2.1 x)
    (hk' : ∀ x ∈ k'Keys (wit7ₙ π F str cov d D), D'.2.2 x = D.2.2 x) :
    (D', W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_liveHit7_of_keys h hh hk hk'

/-- **One `k` row** off the witness or masked by `F`. -/
theorem mem_shadow7ₙ_update_k {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M}
    (h : (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d) {x : KeccakRate}
    (hx : x ∉ kKeys (wit7ₙ π F str cov d D) ∨ (F.2.1 x).isSome) (v : Option KeccakCapacity) :
    ((D.1, Function.update D.2.1 x v, D.2.2), W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_liveHit7_update_k h hx v

/-- **One `k'` row.** -/
theorem mem_shadow7ₙ_update_k' {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M}
    (h : (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d) {x : KeccakRate}
    (hx : x ∉ k'Keys (wit7ₙ π F str cov d D) ∨ (F.2.2 x).isSome) (v : Option KeccakCapacity) :
    ((D.1, D.2.1, Function.update D.2.2 x v), W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_liveHit7_update_k' h hx v

/-- **One `h` row.** -/
theorem mem_shadow7ₙ_update_h {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M}
    (h : (D, W, m) ∈ shadow7ₙ (M := M) π F str cov d) {z : KeccakCapacity}
    (hz : z ∉ hKeys (wit7ₙ π F str cov d D) ∨ (F.1 z).isSome) (v : Option KeccakRate) :
    ((Function.update D.1 z v, D.2.1, D.2.2), W', m') ∈ shadow7ₙ (M := M) π F str cov d :=
  mem_liveHit7_update_h h hz v

end Shadow

/-! ## The instance at the world of `n` users -/

section World

open Spec Private StaticWave leanSphincs.QuantumGame.Qrpm leanSphincs.Security
  leanSphincs.Security.Graph Concrete
open leanSphincs.QuantumGame.Qrpm.Paths (Round)

variable {M : Type} (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → QuantumBridge.X)

/-- **Unique owners at actual words.** -/
theorem ownerUnique_strAt_covAt (hA : Function.Injective A)
    (sel : Fin n → @Qrom.Assembly.SelMem p.params)
    (signed : Fin n → Message → @Randomness p.params → Prop) :
    letI := p.params
    OwnerUnique (strAt p A T y sel) (covAt p A T y signed) where
  str_unique _ _ _ _ _ h h' := strAt_owner_unique hA h h'
  cov_unique _ _ _ h h' := covAt_owner_unique hA h h'
  sep _ _ _ _ h := covAt_of_strAt h

/-- **The static selection vector**: each user's committed selection at the static table of the
one background triple `t = (h, k, k')`. -/
noncomputable def staticSelₙ (t : SpongeKeys QuantumBridge.X QuantumBridge.Z) (i : Fin n) :
    @Qrom.Assembly.SelMem p.params :=
  letI := p.params
  Qrom.Assembly.Commit.staticSel (parOf p A T i) (dataOf p A T y i)
    (leanSphincs.QuantumGame.Qrpm.FixedTrial.keccakAt π t.2.1 t.2.2 t.1)

/-- **The joint short event `B7`** at the frozen register `F`, the selection vector `sel`, the
signed vector `signed` and the disclosure vector `d`. -/
noncomputable abbrev bad7ₙ (F : Hw QuantumBridge.X QuantumBridge.Z)
    (sel : Fin n → @Qrom.Assembly.SelMem p.params)
    (signed : Fin n → Message → @Randomness p.params → Prop)
    (d : Fin n → Multiset (@leanSphincs.Security.ForsPrice.View p.params)) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M) :=
  letI := p.params
  shadow7ₙ π F (strAt p A T y sel) (covAt p A T y signed) d

/-- **The ledger instance**: the static selections and the pairs visited by each user's journal. -/
noncomputable abbrev bookBad7ₙ (F : Hw QuantumBridge.X QuantumBridge.Z)
    (t : SpongeKeys QuantumBridge.X QuantumBridge.Z) (j : Fin n → @Journal p.params)
    (d : Fin n → Multiset (@leanSphincs.Security.ForsPrice.View p.params)) :
    Set (HwReg QuantumBridge.X QuantumBridge.Z M) :=
  bad7ₙ (M := M) π p A T y F (staticSelₙ π p A T y t)
    (fun i ↦ leanSphincs.QuantumGame.Qrpm.Book.visited p (j i)) d

variable {π p A T y}

/-- **Fewer signed pairs, a larger event.** -/
theorem bad7ₙ_anti_signed {F : Hw QuantumBridge.X QuantumBridge.Z}
    {sel : Fin n → @Qrom.Assembly.SelMem p.params}
    {signed signed' : Fin n → Message → @Randomness p.params → Prop}
    (hs : ∀ i m R, signed i m R → signed' i m R)
    {d : Fin n → Multiset (@leanSphincs.Security.ForsPrice.View p.params)} :
    bad7ₙ (M := M) π p A T y F sel signed' d ⊆ bad7ₙ (M := M) π p A T y F sel signed d :=
  letI := p.params
  shadow7ₙ_mono_cov (fun _ _ _ h ↦ h) fun _ _ h ↦ covAt_mono hs h

/-- **Shrinking**: journals with more pages exempt more pairs, a smaller event. -/
theorem bookBad7ₙ_anti_pages {F : Hw QuantumBridge.X QuantumBridge.Z}
    {t : SpongeKeys QuantumBridge.X QuantumBridge.Z} {j j' : Fin n → @Journal p.params}
    (h : ∀ i, letI := p.params; (j i).pages ⊆ (j' i).pages)
    {d : Fin n → Multiset (@leanSphincs.Security.ForsPrice.View p.params)} :
    bookBad7ₙ (M := M) π p A T y F t j' d ⊆ bookBad7ₙ (M := M) π p A T y F t j d :=
  bad7ₙ_anti_signed fun i _ _ ⟨r, hr, hv⟩ ↦ ⟨r, h i hr, hv⟩

/-- **Zero initial bank at actual words**: if the union lies outside every target event vanishing
on the honest prefixes and static trials of all users (the joint skeleton), it is outside `B7` for
every disclosure vector, every selection and signed vector, and every actual register and
memory. -/
theorem not_mem_bad7ₙ_of_static (hA : Function.Injective A)
    (hP : ∀ i, letI := p.params; MixedTarget.ParamApart (parOf p A T i))
    {F : Hw QuantumBridge.X QuantumBridge.Z} {D : DbReg QuantumBridge.X QuantumBridge.Z}
    (hU : letI := p.params
      ∀ (Y : Type) (out : QuantumBridge.X → Y) (tgt : List QuantumBridge.X → Option Y),
        (∀ (j : Fin n) (s : Position) (k : ℕ),
          tgt ((GraphTarget.honTail (matOf p A T j) (y j) s).take k) = none) →
        (∀ (j : Fin n) (q : OtsKey × ℕ), q ∈ FixedTrial.trials →
          tgt [FixedTrial.trialRate (parOf p A T j) (dataOf p A T y j) q.1 q.2] = none) →
        union F D ∉ TargetBad π out tgt)
    (sel : Fin n → @Qrom.Assembly.SelMem p.params)
    (signed : Fin n → Message → @Randomness p.params → Prop)
    (d : Fin n → Multiset (@leanSphincs.Security.ForsPrice.View p.params))
    (W : Hw QuantumBridge.X QuantumBridge.Z) (m : M) :
    (D, W, m) ∉ bad7ₙ (M := M) π p A T y F sel signed d := by
  let _ := p.params
  let path : (Fin n × Position × ℕ) ⊕ (Fin n × {q : OtsKey × ℕ // q ∈ FixedTrial.trials}) →
      List QuantumBridge.X
    | .inl ⟨j, s, k⟩ => (GraphTarget.honTail (matOf p A T j) (y j) s).take k
    | .inr ⟨j, q⟩ => [FixedTrial.trialRate (parOf p A T j) (dataOf p A T y j) q.1.1 q.1.2]
  refine not_keyBad7ₙ_of_static path (fun Y out tgt ht ↦ hU Y out tgt
      (fun j s k ↦ ht (.inl ⟨j, s, k⟩)) fun j q hq ↦ ht (.inr ⟨j, q, hq⟩))
    (fun i k ↦ ?_) (fun i k ↦ ?_) d
  · rcases k with ⟨j, s, k⟩ | ⟨j, q, hq⟩
    · exact strAt_take_honTail hA i j s k
    · exact strAt_trial hA i j hq
  · rcases k with ⟨j, s, k⟩ | ⟨j, q, hq⟩
    · exact covAt_take_honTail (hP i) j s k
    · exact covAt_trial i j q.1 q.2

end World

end leanSphincs.QuantumGame.Multi.Qrpm

end
