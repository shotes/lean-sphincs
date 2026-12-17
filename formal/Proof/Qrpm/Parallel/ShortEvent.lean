module

public import Proof.Qrpm.Parallel.ShortWitness
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.ScanTarget

@[expose] public section

/-!
# The short shadow event `B7`

`KeyBad7 π str cov d U`: the union `U` fails `Good7`, or a short tail (at most seven blocks)
reaches its fixed 160-bit structural target `str t`, or a short digest tail (`cov t`) reaches a
covered rate (`leanSphincs.QuantumGame.Qrpm.Event.covOut d`). `shadow7 π F str cov d` reads it on
the union `union F D` of the virtual full frozen register `F` and the live databases `D`, ignoring
the actual hardwired cells and the memory.
It carries **no** grade guard: the bound `dbGrade F ≤ N` is supplied explicitly where the event is
compared with the old shadow event (`shadow7_subset_shadowBad`).

`bad7 π p P T y f t j d` is the instance at the ledger's data: `F = startHw` (frozen structural
rows over the static trial rows), the mixed structural target at the static selection, and the
digest tails of the pairs no page of the journal visits (the targets of `Book.bad`).

* `shadow7_subset_shadowBad`, `bad7_subset_bad`: inside the old shadow event at `dbGrade F ≤ N`
  (resp. `dbGrade startHw ≤ 2^79`, `dbGrade_startHw_le`); never the converse.
* `mem_shadow7_blind`: no dependence on the actual hardwired cells or the memory.
* `upClosed_slice_shadow7`: filling missing rows keeps a state in the event.
* `shadow7_mono`, `bad7_mono`: inflation in `d`; `bad7_anti_pages`: more pages, a smaller event.
* `mem_bad7_congr_reg`: invariance off the static registry; `initial_not_bad7`: initially outside.
* `mem_shadow7_of_not_good7`, `mem_shadow7_of_struct`, `mem_shadow7_of_cov` and their physical
  forms `…_of_sub`: the facts that put a state in the event.
* `wit7S`, `mem_shadow7_of_keys`, `mem_shadow7_update_k` (`k'`, `h`): one positive witness of at
  most `28` rows per bad state; changing a live row at a key outside the witness, or hardwired in
  `F`, keeps the state in the event.
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge
open Quantum.Qrom (Bits)


/-! ## Two short target events on the union, generically -/

section Generic

variable {X Z Y Y' M : Type} [AddCommGroup X] [AddCommGroup Z] {π : Equiv.Perm (X × Z)}
  {o : X → Y} {g : List X → Option Y} {o' : X → Y'} {g' : List X → Option Y'}
  {F : Hw X Z}

/-- The states whose union with `F` lies in one of two short target events. -/
def Or7 (π : Equiv.Perm (X × Z)) (F : Hw X Z) (o : X → Y) (g : List X → Option Y) (o' : X → Y')
    (g' : List X → Option Y') : Set (HwReg X Z M) :=
  {x | union F x.1 ∈ TargetBad7 π o g ∨ union F x.1 ∈ TargetBad7 π o' g'}

theorem upClosed_slice_or7 [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (W : Hw X Z) (m : M) : UpClosed (slice (Or7 (M := M) π F o g o' g') W m) where
  h D hD z u hz := by
    have hE := leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F (D := (D.h, D.k, D.k'))
      (D' := (Function.update D.h z (some u), D.k, D.k'))
      (fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hz h) (fun _ _ h ↦ h)
      fun _ _ h ↦ h
    exact Or.imp (TargetBad7.mono hE) (TargetBad7.mono hE) hD
  k D hD x u hx := by
    have hE := leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F (D := (D.h, D.k, D.k'))
      (D' := (D.h, Function.update D.k x (some u), D.k')) (fun _ _ h ↦ h)
      (fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hx h) fun _ _ h ↦ h
    exact Or.imp (TargetBad7.mono hE) (TargetBad7.mono hE) hD
  k' D hD x u hx := by
    have hE := leanSphincs.QuantumGame.Qrpm.Event.extendsAll_union F (D := (D.h, D.k, D.k'))
      (D' := (D.h, D.k, Function.update D.k' x (some u))) (fun _ _ h ↦ h) (fun _ _ h ↦ h)
      fun _ _ h ↦ leanSphincs.QuantumGame.Qrpm.Event.update_some_of_none hx h
    exact Or.imp (TargetBad7.mono hE) (TargetBad7.mono hE) hD

open Classical in
/-- The fixed witness of a union: of the first event if it holds, else of the second. -/
noncomputable def witOr (π : Equiv.Perm (X × Z)) (o : X → Y) (g : List X → Option Y)
    (o' : X → Y') (g' : List X → Option Y') (U : Dbs X Z) : List (SpongeRead X Z) :=
  if U ∈ TargetBad7 π o g then wit7 π o g U else wit7 π o' g' U

theorem witOr_length_le (U : Dbs X Z) : (witOr π o g o' g' U).length ≤ 28 := by
  unfold witOr
  split_ifs
  · exact wit7_length_le
  · exact wit7_length_le

/-- **Rows off the witness do not matter**, for the union of two short events. -/
theorem or7_of_keys {U U' : Dbs X Z} (h : U ∈ TargetBad7 π o g ∨ U ∈ TargetBad7 π o' g')
    (hh : ∀ z ∈ hKeys (witOr π o g o' g' U), U'.h z = U.h z)
    (hk : ∀ x ∈ kKeys (witOr π o g o' g' U), U'.k x = U.k x)
    (hk' : ∀ x ∈ k'Keys (witOr π o g o' g' U), U'.k' x = U.k' x) :
    U' ∈ TargetBad7 π o g ∨ U' ∈ TargetBad7 π o' g' := by
  unfold witOr at hh hk hk'
  by_cases hs : U ∈ TargetBad7 π o g
  · simp only [hs, ite_true] at hh hk hk'
    exact .inl (mem_of_keys_wit7 hs hh hk hk')
  · simp only [hs, ite_false] at hh hk hk'
    exact .inr (mem_of_keys_wit7 (h.resolve_left hs) hh hk hk')

private theorem or_update_eq {α β : Type} [DecidableEq α] {f : Option β} {r : α → Option β}
    {a a' : α} {v : Option β} (h : a' = a → f.isSome) :
    f.or (Function.update r a v a') = f.or (r a') := by
  by_cases e : a' = a
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h e)
    rw [hb, Option.some_or, Option.some_or]
  · rw [Function.update_of_ne e]

/-- **Live rows off the witness do not matter.** -/
theorem mem_or7_of_keys {D D' : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ Or7 (M := M) π F o g o' g')
    (hh : ∀ z ∈ hKeys (witOr π o g o' g' (union F D)), D'.1 z = D.1 z)
    (hk : ∀ x ∈ kKeys (witOr π o g o' g' (union F D)), D'.2.1 x = D.2.1 x)
    (hk' : ∀ x ∈ k'Keys (witOr π o g o' g' (union F D)), D'.2.2 x = D.2.2 x) :
    (D', W', m') ∈ Or7 (M := M) π F o g o' g' :=
  or7_of_keys h
    (fun z hz ↦ show (F.1 z).or (D'.1 z) = (F.1 z).or (D.1 z) by rw [hh z hz])
    (fun x hx ↦ show (F.2.1 x).or (D'.2.1 x) = (F.2.1 x).or (D.2.1 x) by rw [hk x hx])
    fun x hx ↦ show (F.2.2 x).or (D'.2.2 x) = (F.2.2 x).or (D.2.2 x) by rw [hk' x hx]

theorem mem_or7_update_k [DecidableEq X] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ Or7 (M := M) π F o g o' g') {x : X}
    (hx : x ∉ kKeys (witOr π o g o' g' (union F D)) ∨ (F.2.1 x).isSome) (v : Option Z) :
    ((D.1, Function.update D.2.1 x v, D.2.2), W', m') ∈ Or7 (M := M) π F o g o' g' :=
  or7_of_keys h (fun _ _ ↦ rfl)
    (fun x' hx' ↦ show (F.2.1 x').or (Function.update D.2.1 x v x') = (F.2.1 x').or (D.2.1 x')
      from or_update_eq fun e ↦ by subst e; exact hx.resolve_left (not_not_intro hx'))
    fun _ _ ↦ rfl

theorem mem_or7_update_k' [DecidableEq X] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ Or7 (M := M) π F o g o' g') {x : X}
    (hx : x ∉ k'Keys (witOr π o g o' g' (union F D)) ∨ (F.2.2 x).isSome) (v : Option Z) :
    ((D.1, D.2.1, Function.update D.2.2 x v), W', m') ∈ Or7 (M := M) π F o g o' g' :=
  or7_of_keys h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun x' hx' ↦ show (F.2.2 x').or (Function.update D.2.2 x v x') = (F.2.2 x').or (D.2.2 x')
      from or_update_eq fun e ↦ by subst e; exact hx.resolve_left (not_not_intro hx')

theorem mem_or7_update_h [DecidableEq Z] {D : DbReg X Z} {W W' : Hw X Z} {m m' : M}
    (h : (D, W, m) ∈ Or7 (M := M) π F o g o' g') {z : Z}
    (hz : z ∉ hKeys (witOr π o g o' g' (union F D)) ∨ (F.1 z).isSome) (v : Option X) :
    ((Function.update D.1 z v, D.2.1, D.2.2), W', m') ∈ Or7 (M := M) π F o g o' g' :=
  or7_of_keys h
    (fun z' hz' ↦ show (F.1 z').or (Function.update D.1 z v z') = (F.1 z').or (D.1 z')
      from or_update_eq fun e ↦ by subst e; exact hz.resolve_left (not_not_intro hz'))
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Generic

/-! ## The event on the union -/

section Keccak

variable [leanSphincs.Params]

/-- **The short QRPM event of a database triple**: a structural or a coverage short target event. -/
def KeyBad7 (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (str : List KeccakRate → Option (Bits 160)) (cov : List KeccakRate → Bool)
    (d : Multiset leanSphincs.Security.ForsPrice.View) (U : Dbs KeccakRate KeccakCapacity) :
    Prop :=
  U ∈ TargetBad7 π truncate160 str ∨ U ∈ TargetBad7 π (leanSphincs.QuantumGame.Qrpm.Event.covOut d) (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov)

/-- **The short shadow event**: `KeyBad7` of the union of the frozen register `F` and the live
databases. -/
def shadow7 {M : Type} (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset leanSphincs.Security.ForsPrice.View) :
    Set (HwReg KeccakRate KeccakCapacity M) :=
  {x | KeyBad7 π str cov d (union F x.1)}

variable {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset leanSphincs.Security.ForsPrice.View}
  {U U' : Dbs KeccakRate KeccakCapacity}

theorem mem_shadow7_iff {D : DbReg KeccakRate KeccakCapacity} {W : Hw KeccakRate KeccakCapacity}
    {m : M} : (D, W, m) ∈ shadow7 π F str cov d ↔ KeyBad7 π str cov d (union F D) :=
  Iff.rfl

/-- **Blind to the actual hardwired cells and the memory.** -/
theorem mem_shadow7_blind {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} :
    (D, W, m) ∈ shadow7 π F str cov d ↔ (D, W', m') ∈ shadow7 π F str cov d :=
  Iff.rfl

/-- The coverage target of a covered tail. -/
theorem covTgtC_eq_some_iff {t : List KeccakRate} {v : Bool} :
    leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov t = some v ↔ cov t = true ∧ v = true := by
  unfold leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC
  by_cases h : cov t = true
  · simp [h, eq_comm]
  · simp [h]

/-- **Into the old event**: the short event at `dbGrade F ≤ N` is `leanSphincs.QuantumGame.Qrpm.ScanTarget.KeyBad`. -/
theorem KeyBad7.keyBad {N : ℕ} (hF : dbGrade F ≤ N) (h : KeyBad7 π str cov d U) :
    leanSphincs.QuantumGame.Qrpm.ScanTarget.KeyBad π N F str cov d U :=
  ⟨hF, h.imp (fun h ↦ targetBad7_subset h) fun h ↦ targetBad7_subset h⟩

/-- **The short shadow event lies inside the shadow event** at `dbGrade F ≤ N`. -/
theorem shadow7_subset_shadowBad {N : ℕ} (hF : dbGrade F ≤ N) :
    shadow7 (M := M) π F str cov d ⊆
      leanSphincs.QuantumGame.Qrpm.Shadow.shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d :=
  fun ⟨_, _, _⟩ h ↦ leanSphincs.QuantumGame.Qrpm.ScanTarget.mem_shadowBad_iff_keyBad.2 (KeyBad7.keyBad hF h)

/-- Upward closure of `KeyBad7` under extension of all three databases. -/
theorem KeyBad7.mono (hE : ExtendsAll U' U) (h : KeyBad7 π str cov d U) :
    KeyBad7 π str cov d U' :=
  h.imp (TargetBad7.mono hE) (TargetBad7.mono hE)

/-- **Inflation** in the disclosure `d`. -/
theorem KeyBad7.mono_d {d' : Multiset leanSphincs.Security.ForsPrice.View} (hd : d ≤ d')
    (h : KeyBad7 π str cov d U) : KeyBad7 π str cov d' U := by
  refine h.imp id fun h ↦ h.imp id ?_
  rintro ⟨t, v, ht, ⟨z, xi, w, hht, hw, rfl⟩, hl⟩
  obtain ⟨-, hv⟩ := covTgtC_eq_some_iff.1 ht
  exact ⟨t, true, (covTgtC_eq_some_iff.2 ⟨(covTgtC_eq_some_iff.1 ht).1, rfl⟩),
    ⟨z, xi, w, hht, hw, (leanSphincs.QuantumGame.Qrpm.Room.covOut_mono hd hv).symm⟩, hl⟩

/-- **More covered tails, a larger event.** -/
theorem KeyBad7.mono_cov {cov' : List KeccakRate → Bool}
    (hc : ∀ t, cov t = true → cov' t = true) (h : KeyBad7 π str cov d U) :
    KeyBad7 π str cov' d U :=
  h.imp id fun h ↦ targetBad7_mono (fun t v ht ↦ by
    obtain ⟨h1, rfl⟩ := covTgtC_eq_some_iff.1 ht
    exact covTgtC_eq_some_iff.2 ⟨hc t h1, rfl⟩) h

theorem shadow7_mono {d' : Multiset leanSphincs.Security.ForsPrice.View} (hd : d ≤ d') :
    shadow7 (M := M) π F str cov d ⊆ shadow7 π F str cov d' :=
  fun _ h ↦ KeyBad7.mono_d hd h

/-- **Every slice is upward closed**: a filled live row is shadowed by `F` or fills the union. -/
theorem upClosed_slice_shadow7 (W : Hw KeccakRate KeccakCapacity) (m : M) :
    UpClosed (slice (shadow7 π F str cov d) W m) :=
  upClosed_slice_or7 (o := truncate160) (g := str) (o' := leanSphincs.QuantumGame.Qrpm.Event.covOut d)
    (g' := leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov) W m

/-! ### What puts a state in the event -/

theorem mem_shadow7_of_not_good7 {D : DbReg KeccakRate KeccakCapacity}
    (h : ¬Good7 π (union F D)) (W : Hw KeccakRate KeccakCapacity) (m : M) :
    (D, W, m) ∈ shadow7 π F str cov d :=
  .inl (mem_targetBad7_of_not_good7 h)

/-- **A structural short reach of the union.** -/
theorem mem_shadow7_of_struct {D : DbReg KeccakRate KeccakCapacity} {t : List KeccakRate}
    {v : Bits 160} (ht : str t = some v) (hr : Reach7 π (union F D) truncate160 t v)
    (W : Hw KeccakRate KeccakCapacity) (m : M) : (D, W, m) ∈ shadow7 π F str cov d :=
  .inl (mem_targetBad7_of_reach7 ht hr)

/-- **A covered short digest reach of the union.** -/
theorem mem_shadow7_of_cov {D : DbReg KeccakRate KeccakCapacity} {t : List KeccakRate}
    (ht : cov t = true) {x : KeccakRate} (hr : Reach7 π (union F D) id t x)
    (hx : leanSphincs.Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      leanSphincs.Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d)
    (W : Hw KeccakRate KeccakCapacity) (m : M) : (D, W, m) ∈ shadow7 π F str cov d := by
  obtain ⟨⟨z, xi, w, hht, hw, rfl⟩, hl⟩ := hr
  exact .inr (mem_targetBad7_of_reach7 (covTgtC_eq_some_iff.2 ⟨ht, rfl⟩)
    ⟨⟨z, xi, w, hht, hw, ((leanSphincs.QuantumGame.Qrpm.Event.covOut_eq_true_iff d _).2 hx).symm⟩, hl⟩)

/-- **A physical structural short reach** (`W ⊆ F`, no contact with `F \ W`) is a shadow hit. -/
theorem mem_shadow7_of_struct_sub {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} (hs : leanSphincs.QuantumGame.Qrpm.Shadow.Sub W F)
    (hc : leanSphincs.QuantumGame.Qrpm.Shadow.NoContact F W D) {t : List KeccakRate}
    {v : Bits 160} (ht : str t = some v) (hr : Reach7 π (union W D) truncate160 t v)
    (W' : Hw KeccakRate KeccakCapacity) (m : M) : (D, W', m) ∈ shadow7 π F str cov d :=
  mem_shadow7_of_struct ht
    (hr.mono (leanSphincs.QuantumGame.Qrpm.Shadow.extendsAll_union_of_sub hs hc)) W' m

/-- **A physical covered short digest reach** is a shadow hit. -/
theorem mem_shadow7_of_cov_sub {D : DbReg KeccakRate KeccakCapacity}
    {W : Hw KeccakRate KeccakCapacity} (hs : leanSphincs.QuantumGame.Qrpm.Shadow.Sub W F)
    (hc : leanSphincs.QuantumGame.Qrpm.Shadow.NoContact F W D) {t : List KeccakRate}
    (ht : cov t = true) {x : KeccakRate} (hr : Reach7 π (union W D) id t x)
    (hx : leanSphincs.Landed (leanSphincs.Quantum.Fibers.rateView x).1 ∧
      leanSphincs.Security.ForsPrice.CoverAll (leanSphincs.Quantum.Fibers.rateKept x) d)
    (W' : Hw KeccakRate KeccakCapacity) (m : M) : (D, W', m) ∈ shadow7 π F str cov d :=
  mem_shadow7_of_cov ht
    (hr.mono (leanSphincs.QuantumGame.Qrpm.Shadow.extendsAll_union_of_sub hs hc)) hx W' m

/-! ### One positive witness per bad state -/

/-- **The fixed witness of a state** (at most `28` rows of the union). -/
noncomputable def wit7S (π : Equiv.Perm (KeccakRate × KeccakCapacity))
    (F : Hw KeccakRate KeccakCapacity) (str : List KeccakRate → Option (Bits 160))
    (cov : List KeccakRate → Bool) (d : Multiset leanSphincs.Security.ForsPrice.View)
    (D : DbReg KeccakRate KeccakCapacity) : List (SpongeRead KeccakRate KeccakCapacity) :=
  witOr π truncate160 str (leanSphincs.QuantumGame.Qrpm.Event.covOut d)
    (leanSphincs.QuantumGame.Qrpm.ScanTarget.covTgtC cov) (union F D)

theorem wit7S_length_le (D : DbReg KeccakRate KeccakCapacity) :
    (wit7S π F str cov d D).length ≤ 28 :=
  witOr_length_le _

/-- **Rows of the union off the witness do not matter.** -/
theorem keyBad7_of_union_keys {D : DbReg KeccakRate KeccakCapacity}
    (h : KeyBad7 π str cov d (union F D)) {U' : Dbs KeccakRate KeccakCapacity}
    (hh : ∀ z ∈ hKeys (wit7S π F str cov d D), U'.h z = (union F D).h z)
    (hk : ∀ x ∈ kKeys (wit7S π F str cov d D), U'.k x = (union F D).k x)
    (hk' : ∀ x ∈ k'Keys (wit7S π F str cov d D), U'.k' x = (union F D).k' x) :
    KeyBad7 π str cov d U' :=
  or7_of_keys h hh hk hk'

/-- **Live rows off the witness do not matter**: a state whose live rows agree with a bad state's
at the keys of its witness is bad, at every actual register and memory. -/
theorem mem_shadow7_of_keys {D D' : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} (h : (D, W, m) ∈ shadow7 π F str cov d)
    (hh : ∀ z ∈ hKeys (wit7S π F str cov d D), D'.1 z = D.1 z)
    (hk : ∀ x ∈ kKeys (wit7S π F str cov d D), D'.2.1 x = D.2.1 x)
    (hk' : ∀ x ∈ k'Keys (wit7S π F str cov d D), D'.2.2 x = D.2.2 x) :
    (D', W', m') ∈ shadow7 π F str cov d :=
  mem_or7_of_keys (M := M) h hh hk hk'

/-- **One `k` row**: changing the live `k` row at `x` keeps a bad state bad, if `x` is not a `k`
key of the witness or is hardwired in `F`. -/
theorem mem_shadow7_update_k {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} (h : (D, W, m) ∈ shadow7 π F str cov d)
    {x : KeccakRate} (hx : x ∉ kKeys (wit7S π F str cov d D) ∨ (F.2.1 x).isSome)
    (v : Option KeccakCapacity) :
    ((D.1, Function.update D.2.1 x v, D.2.2), W', m') ∈ shadow7 π F str cov d :=
  mem_or7_update_k (M := M) h hx v

/-- **One `k'` row.** -/
theorem mem_shadow7_update_k' {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} (h : (D, W, m) ∈ shadow7 π F str cov d)
    {x : KeccakRate} (hx : x ∉ k'Keys (wit7S π F str cov d D) ∨ (F.2.2 x).isSome)
    (v : Option KeccakCapacity) :
    ((D.1, D.2.1, Function.update D.2.2 x v), W', m') ∈ shadow7 π F str cov d :=
  mem_or7_update_k' (M := M) h hx v

/-- **One `h` row.** -/
theorem mem_shadow7_update_h {D : DbReg KeccakRate KeccakCapacity}
    {W W' : Hw KeccakRate KeccakCapacity} {m m' : M} (h : (D, W, m) ∈ shadow7 π F str cov d)
    {z : KeccakCapacity} (hz : z ∉ hKeys (wit7S π F str cov d D) ∨ (F.1 z).isSome)
    (v : Option KeccakRate) :
    ((Function.update D.1 z v, D.2.1, D.2.2), W', m') ∈ shadow7 π F str cov d :=
  mem_or7_update_h (M := M) h hz v

end Keccak

/-! ## The ledger instance `B7` -/

section Book

open leanSphincs leanSphincs.QuantumGame leanSphincs.QuantumGame.Qrpm
open Spec Private StaticWave Paths Core Qrom.Assembly.Commit
open GraphRuntime.Staged.Pruning (Store)

/-- **The short shadow ledger event `B7`** of the world `(π, p, P, T, y, f)`, the static keys
`t = (h, k, k')`, the journal `j` and the disclosure `d`: the targets of `Book.bad`, on the union
of `startHw` and the live databases. -/
noncomputable abbrev bad7 {M : Type}
    (π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)) (p : Profile) (P : Word) (T : Table)
    (y : @Round p.params → QuantumBridge.X) (f : JointKey)
    (t : SpongeKeys QuantumBridge.X QuantumBridge.Z) (j : @Journal p.params)
    (d : Multiset (@Security.ForsPrice.View p.params)) : Set (Store p M) :=
  letI := p.params
  shadow7 π (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1)
    (MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (Book.data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1)))
    (Event.pairTail (material p P T).P (Book.data p P T y).root (Book.visited p j)) d

variable {M : Type} {π : Equiv.Perm (QuantumBridge.X × QuantumBridge.Z)} {p : Profile} {P : Word}
  {T : Table} {y : @Round p.params → QuantumBridge.X} {f : JointKey}
  {t : SpongeKeys QuantumBridge.X QuantumBridge.Z} {j : @Journal p.params}
  {d : Multiset (@Security.ForsPrice.View p.params)}

/-- **The static size bound** of the frozen register: `dbGrade startHw ≤ 2^79`. -/
theorem dbGrade_startHw_le :
    letI := p.params
    dbGrade (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) ≤ 2 ^ 79 :=
  SkeletonMixed.dbGrade_start_profile79 p _ _ _ _ _ _ _

/-- **`B7 ⊆ bad`**, with the static size bound of the frozen register supplied explicitly. -/
theorem bad7_subset_bad
    (hF : letI := p.params;
      dbGrade (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) ≤ 2 ^ 79) :
    bad7 (M := M) π p P T y f t j d ⊆ Book.bad π p P T y f t j d :=
  letI := p.params
  shadow7_subset_shadowBad hF

/-- **Memory- and hardwire-blind.** -/
theorem mem_bad7_blind {D : DbReg QuantumBridge.X QuantumBridge.Z}
    {W W' : Hw QuantumBridge.X QuantumBridge.Z} {m m' : Finset (@Joint.Coord p.params) × M} :
    (D, W, m) ∈ bad7 (M := M) π p P T y f t j d ↔ (D, W', m') ∈ bad7 (M := M) π p P T y f t j d :=
  Iff.rfl

/-- **Inflation**: more disclosed views, a larger event. -/
theorem bad7_mono {d' : Multiset (@Security.ForsPrice.View p.params)} (h : d ≤ d') :
    bad7 (M := M) π p P T y f t j d ⊆ bad7 (M := M) π p P T y f t j d' :=
  letI := p.params
  shadow7_mono h

/-- **Shrinking**: a journal with more pages exempts more pairs, a smaller event. -/
theorem bad7_anti_pages {j' : @Journal p.params} (h : letI := p.params; j.pages ⊆ j'.pages) :
    bad7 (M := M) π p P T y f t j' d ⊆ bad7 (M := M) π p P T y f t j d := by
  let _ := p.params
  refine fun _ hx ↦ KeyBad7.mono_cov (fun t ht ↦ ?_) hx
  obtain ⟨m, ρ, rfl, hn⟩ := Event.pairTail_eq_true_iff.1 ht
  exact Event.pairTail_eq_true_iff.2 ⟨m, ρ, rfl, fun ⟨r, hr, hv⟩ ↦ hn ⟨r, h hr, hv⟩⟩

/-- **Upward closure** of every slice. -/
theorem upClosed_slice_bad7 (W : Hw QuantumBridge.X QuantumBridge.Z)
    (m : Finset (@Joint.Coord p.params) × M) :
    UpClosed (slice (bad7 (M := M) π p P T y f t j d) W m) :=
  letI := p.params
  upClosed_slice_shadow7 W m

/-- **The static registry is reserved**: databases agreeing off `(trialCaps, trialRates, trialXis)`
have the same membership. -/
theorem mem_bad7_congr_reg {D D' : DbReg QuantumBridge.X QuantumBridge.Z}
    {W : Hw QuantumBridge.X QuantumBridge.Z} {m : Finset (@Joint.Coord p.params) × M}
    (h1 : letI := p.params; ∀ z ∉ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2,
      D.1 z = D'.1 z)
    (h2 : letI := p.params; ∀ x ∉ SkeletonMixed.trialRates (material p P T) y, D.2.1 x = D'.2.1 x)
    (h3 : letI := p.params; ∀ x ∉ SkeletonMixed.trialXis (material p P T) y π t.2.1,
      D.2.2 x = D'.2.2 x) :
    (D, W, m) ∈ bad7 (M := M) π p P T y f t j d ↔ (D', W, m) ∈ bad7 (M := M) π p P T y f t j d := by
  let _ := p.params
  have e : union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D =
      union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D' := by
    rw [union, union, SkeletonMixed.hwView_startHw_congr h1 h2 h3]
  exact (mem_shadow7_iff.trans (by rw [e])).trans mem_shadow7_iff.symm

/-- **Initially not bad**: for a separated skeleton and a digest parameter apart from the
structural addresses, databases supported on the static registry are outside `B7`, for every
disclosure, actual hardwire and memory. -/
theorem initial_not_bad7
    (hg : letI := p.params; Skeleton.Separated (SkeletonMixed.xIn (material p P T) y)
      SkeletonMixed.prevIn π (SkeletonMixed.aIn (material p P T) y π f t.2.1)
      (SkeletonMixed.capIn (material p P T) y π f t.2.1 t.2.2))
    (hP : letI := p.params; MixedTarget.ParamApart (material p P T).P)
    {D : DbReg QuantumBridge.X QuantumBridge.Z}
    (h1 : letI := p.params; ∀ z, (D.1 z).isSome →
      z ∈ SkeletonMixed.trialCaps (material p P T) y π t.2.1 t.2.2)
    (h2 : letI := p.params; ∀ x, (D.2.1 x).isSome → x ∈ SkeletonMixed.trialRates (material p P T) y)
    (h3 : letI := p.params; ∀ x, (D.2.2 x).isSome →
      x ∈ SkeletonMixed.trialXis (material p P T) y π t.2.1)
    (W : Hw QuantumBridge.X QuantumBridge.Z) (m : Finset (@Joint.Coord p.params) × M)
    (d : Multiset (@Security.ForsPrice.View p.params)) :
    (D, W, m) ∉ bad7 (M := M) π p P T y f t j d := by
  let _ := p.params
  have hv := SkeletonMixed.hwView_startHw_of_reg (f := f) (H := t.1) h1 h2 h3
  have key {Y : Type} (out : QuantumBridge.X → Y) (tgt : List QuantumBridge.X → Option Y)
      (ht : ∀ i, tgt (SkeletonMixed.pathIn (material p P T) y (some i)) = none) :
      union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1) D ∉
        TargetBad7 π out tgt :=
    fun h ↦ SkeletonMixed.union_not_bad_start t.1 hg hv out tgt ht (targetBad7_subset h)
  have hmix : ∀ i, MixedTarget.mixed (material p P T) y
      (staticSel (material p P T).P (Book.data p P T y) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1))
      (SkeletonMixed.pathIn (material p P T) y (some i)) = none := by
    rintro (r | q)
    · rw [SkeletonMixed.pathIn_eq_take]
      exact MixedTarget.mixed_take_honTail _ _ _ _ _
    · exact MixedTarget.mixed_trial _ _ _ q.2
  have hcov : ∀ i, ScanTarget.covTgtC
      (Event.pairTail (material p P T).P (Book.data p P T y).root (Book.visited p j))
      (SkeletonMixed.pathIn (material p P T) y (some i)) = none := by
    intro i
    have hf : Event.pairTail (material p P T).P (Book.data p P T y).root (Book.visited p j)
        (SkeletonMixed.pathIn (material p P T) y (some i)) = false := by
      rcases i with r | q
      · rw [SkeletonMixed.pathIn_eq_take]
        exact MixedTarget.pairTail_take_honTail _ _ hP _ _
      · exact MixedTarget.pairTail_trial _ _ _ _
    simp only [ScanTarget.covTgtC, hf, Bool.false_eq_true, ↓reduceIte]
  rintro (hb | hb)
  · exact key _ _ hmix hb
  · exact key _ _ hcov hb

end Book

end Quantum.Sponge.Short

end
