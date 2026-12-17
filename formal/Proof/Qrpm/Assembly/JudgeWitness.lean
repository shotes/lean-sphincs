module

public import Proof.Qrpm.Assembly.JudgeRoundReads

@[expose] public section

/-!
# A total witness of a held log in the shadow world

A log `L` is held (`DbReg.Agrees`) twice with the same installed rows `W ⊆ F` (`Sub W F`):

1. by a decompressed view `hwView W D₀`, whose databases `D₀` hold the static cells `A`
   (`Sub A D₀`) and arbitrary values at the uninstalled frozen rows;
2. by the physical view `hwView W D`, with live databases `D` free on the uninstalled frozen rows
   (`NoContact F W D`); the static cells of `D` may be wrong.

Here:

* `meet U U'`: the common cells of two views; `agrees_meet`, `agrees_of_sub`.
* `agrees_hwView_overlay`, `agrees_hwView_static`, `agrees_hwView_frozen_static`: `L` is held by
  the frozen register over the decompressed databases `hwView F D₀`, by the installed rows over
  the static cells over the live databases `hwView W (hwView A D)`, and by the full frozen register
  over them `hwView F (hwView A D)`.
* `witnessView F W A D D₀ := meet (hwView W (hwView A D)) (hwView F D₀)`: a view holding `L`
  (`agrees_witnessView`), inside the static physical view, the full shadow view and the decompressed
  shadow view, and filled by the total functions `shadowKeys F D₀ = overwrite F D₀.toDbs.fill`
  (`fills_witnessView`), which agree with the static cells when `F` does (`fills_static`).
* `witness_verify`: for a held verifier run along `L`, the verifier over the projected Keccak
  permutation of `spongePerm (shadowKeys F D₀) π` returns the held value, and every read of every
  byte call under `shadowKeys F D₀` is held by all three views.
-/

namespace leanSphincs.QuantumGame.Qrpm.Judge

open OracleSpec _root_.Quantum _root_.Quantum.Sponge QuantumBridge Core Shadow Spec Private Stopped

/-! ## Cells -/

section cells

variable {Y : Type} {w f d d₀ s : Option Y} {a : Y}

theorem or_frozen_of_held (hs : ∀ v, w = some v → f = some v)
    (hc : w = none → f ≠ none → d = none) (h₀ : w.or d₀ = some a) (h : w.or d = some a) :
    f.or d₀ = some a := by
  cases w with
  | some v => rw [hs v rfl]; exact h₀
  | none =>
    cases f with
    | none => exact h₀
    | some v =>
      rw [hc rfl (Option.some_ne_none v)] at h
      cases h

theorem or_static_of_held (hA : ∀ v, s = some v → d₀ = some v) (h₀ : w.or d₀ = some a)
    (h : w.or d = some a) : w.or (s.or d) = some a := by
  cases w with
  | some v => exact h
  | none =>
    cases s with
    | none => exact h
    | some v => exact (hA v rfl).symm.trans h₀

theorem or_frozen_static_of_held (hs : ∀ v, w = some v → f = some v)
    (hc : w = none → f ≠ none → d = none) (hA : ∀ v, s = some v → d₀ = some v)
    (h₀ : w.or d₀ = some a) (h : w.or d = some a) : f.or (s.or d) = some a := by
  cases w with
  | some v => rw [hs v rfl]; exact h₀
  | none =>
    cases f with
    | none => exact or_static_of_held (w := none) hA h₀ h
    | some v =>
      rw [hc rfl (Option.some_ne_none v)] at h
      cases h

theorem or_frozen_of_or (hs : ∀ v, w = some v → f = some v) {e : Option Y}
    (h : w.or e = some a) (h₀ : f.or d₀ = some a) : f.or e = some a := by
  cases f with
  | some v => exact h₀
  | none =>
    cases w with
    | none => exact h
    | some v => exact absurd (hs v rfl) (Option.some_ne_none v).symm

variable [DecidableEq Y]

theorem ite_eq_some_iff {o o' : Option Y} :
    (if o = o' then o else none) = some a ↔ o = some a ∧ o' = some a := by
  by_cases h : o = o'
  · rw [ite_eq_left h, ← h, and_self]
  · rw [ite_eq_right h]
    exact ⟨fun h' ↦ absurd h' (Option.some_ne_none a).symm,
      fun h' ↦ absurd (h'.1.trans h'.2.symm) h⟩

end cells

/-! ## Common cells of two views -/

/-- The common cells of two views. -/
def meet (U U' : DbReg X Z) : DbReg X Z :=
  (fun z ↦ if U.1 z = U'.1 z then U.1 z else none,
    fun x ↦ if U.2.1 x = U'.2.1 x then U.2.1 x else none,
    fun x ↦ if U.2.2 x = U'.2.2 x then U.2.2 x else none)

theorem sub_meet_left (U U' : DbReg X Z) : Sub (meet U U') U :=
  ⟨fun _ _ h ↦ (ite_eq_some_iff.1 h).1, fun _ _ h ↦ (ite_eq_some_iff.1 h).1,
    fun _ _ h ↦ (ite_eq_some_iff.1 h).1⟩

theorem sub_meet_right (U U' : DbReg X Z) : Sub (meet U U') U' :=
  ⟨fun _ _ h ↦ (ite_eq_some_iff.1 h).2, fun _ _ h ↦ (ite_eq_some_iff.1 h).2,
    fun _ _ h ↦ (ite_eq_some_iff.1 h).2⟩

theorem agrees_of_sub {L : QueryLog (spongeOSpec X Z)} {U U' : DbReg X Z} (h : DbReg.Agrees L U)
    (hU : Sub U U') : DbReg.Agrees L U' := by
  rintro ⟨q, a⟩ he
  have h := h _ he
  cases q with
  | h z => exact hU.1 z a h
  | k x => exact hU.2.1 x a h
  | k' x => exact hU.2.2 x a h

theorem agrees_meet {L : QueryLog (spongeOSpec X Z)} {U U' : DbReg X Z} (h : DbReg.Agrees L U)
    (h' : DbReg.Agrees L U') : DbReg.Agrees L (meet U U') := by
  rintro ⟨q, a⟩ he
  have h := h _ he
  have h' := h' _ he
  cases q with
  | h z => exact ite_eq_some_iff.2 ⟨h, h'⟩
  | k x => exact ite_eq_some_iff.2 ⟨h, h'⟩
  | k' x => exact ite_eq_some_iff.2 ⟨h, h'⟩

/-! ## The held log in the shadow views -/

section held

variable {F W A D D₀ : DbReg X Z}

/-- The common cells of the decompressed and physical views lie in the frozen register over the
decompressed databases. -/
theorem sub_meet_overlay (hs : Sub W F) (hc : NoContact F W D) :
    Sub (meet (hwView W D₀) (hwView W D)) (hwView F D₀) :=
  ⟨fun z _ h ↦ or_frozen_of_held (hs.1 z) (hc.1 z) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_frozen_of_held (hs.2.1 x) (hc.2.1 x) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_frozen_of_held (hs.2.2 x) (hc.2.2 x) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2⟩

/-- The common cells of the decompressed and physical views lie in the installed rows over the
static cells over the live databases. -/
theorem sub_meet_static (hA : Sub A D₀) :
    Sub (meet (hwView W D₀) (hwView W D)) (hwView W (hwView A D)) :=
  ⟨fun z _ h ↦ or_static_of_held (hA.1 z) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_static_of_held (hA.2.1 x) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_static_of_held (hA.2.2 x) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2⟩

/-- The common cells of the decompressed and physical views lie in the full frozen register over
the static cells over the live databases. -/
theorem sub_meet_frozen_static (hs : Sub W F) (hc : NoContact F W D) (hA : Sub A D₀) :
    Sub (meet (hwView W D₀) (hwView W D)) (hwView F (hwView A D)) :=
  ⟨fun z _ h ↦ or_frozen_static_of_held (hs.1 z) (hc.1 z) (hA.1 z) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_frozen_static_of_held (hs.2.1 x) (hc.2.1 x) (hA.2.1 x) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2,
    fun x _ h ↦ or_frozen_static_of_held (hs.2.2 x) (hc.2.2 x) (hA.2.2 x) (ite_eq_some_iff.1 h).1
      (ite_eq_some_iff.1 h).2⟩

variable {L : QueryLog (spongeOSpec X Z)}

/-- **The log is held by the frozen register over the decompressed databases.** -/
theorem agrees_hwView_overlay (hs : Sub W F) (hc : NoContact F W D)
    (h₀ : DbReg.Agrees L (hwView W D₀)) (h : DbReg.Agrees L (hwView W D)) :
    DbReg.Agrees L (hwView F D₀) :=
  agrees_of_sub (agrees_meet h₀ h) (sub_meet_overlay hs hc)

/-- **The log is held by the installed rows over the static cells over the live databases.** -/
theorem agrees_hwView_static (hA : Sub A D₀) (h₀ : DbReg.Agrees L (hwView W D₀))
    (h : DbReg.Agrees L (hwView W D)) : DbReg.Agrees L (hwView W (hwView A D)) :=
  agrees_of_sub (agrees_meet h₀ h) (sub_meet_static hA)

/-- **The log is held by the full frozen register over the static cells over the live
databases**, even where the live static cells are wrong. -/
theorem agrees_hwView_frozen_static (hs : Sub W F) (hc : NoContact F W D) (hA : Sub A D₀)
    (h₀ : DbReg.Agrees L (hwView W D₀)) (h : DbReg.Agrees L (hwView W D)) :
    DbReg.Agrees L (hwView F (hwView A D)) :=
  agrees_of_sub (agrees_meet h₀ h) (sub_meet_frozen_static hs hc hA)

/-! ## The witness view -/

/-- The witness view: the cells of the static physical view that the frozen register over the
decompressed databases shares. -/
def witnessView (F W A D D₀ : DbReg X Z) : DbReg X Z :=
  meet (hwView W (hwView A D)) (hwView F D₀)

theorem sub_witnessView_static : Sub (witnessView F W A D D₀) (hwView W (hwView A D)) :=
  sub_meet_left _ _

theorem sub_witnessView_overlay : Sub (witnessView F W A D D₀) (hwView F D₀) :=
  sub_meet_right _ _

theorem sub_witnessView_frozen_static (hs : Sub W F) :
    Sub (witnessView F W A D D₀) (hwView F (hwView A D)) := by
  refine ⟨fun z _ h ↦ ?_, fun x _ h ↦ ?_, fun x _ h ↦ ?_⟩
  · exact or_frozen_of_or (hs.1 z) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2
  · exact or_frozen_of_or (hs.2.1 x) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2
  · exact or_frozen_of_or (hs.2.2 x) (ite_eq_some_iff.1 h).1 (ite_eq_some_iff.1 h).2

/-- **The witness view holds the log.** -/
theorem agrees_witnessView (hs : Sub W F) (hc : NoContact F W D) (hA : Sub A D₀)
    (h₀ : DbReg.Agrees L (hwView W D₀)) (h : DbReg.Agrees L (hwView W D)) :
    DbReg.Agrees L (witnessView F W A D D₀) :=
  agrees_meet (agrees_hwView_static hA h₀ h) (agrees_hwView_overlay hs hc h₀ h)

/-- **The total functions `overwrite F D₀.toDbs.fill` fill the witness view.** -/
theorem fills_witnessView : Fills (witnessView F W A D D₀) (shadowKeys F D₀) :=
  fills_of_sub sub_witnessView_overlay (fills_shadowKeys F D₀)

/-- The total functions agree with the static cells where the frozen register does. -/
theorem fills_static (hFA : Sub A (hwView F D₀)) : Fills A (shadowKeys F D₀) :=
  fills_of_sub hFA (fills_shadowKeys F D₀)

/-- Static cells held by the decompressed databases and compatible with the frozen register lie in
the frozen register over the decompressed databases. -/
theorem sub_hwView_of_compat (hA : Sub A D₀)
    (hFA : (∀ z v w, F.1 z = some v → A.1 z = some w → v = w) ∧
      (∀ x v w, F.2.1 x = some v → A.2.1 x = some w → v = w) ∧
      ∀ x v w, F.2.2 x = some v → A.2.2 x = some w → v = w) :
    Sub A (hwView F D₀) := by
  refine ⟨fun z a h ↦ ?_, fun x a h ↦ ?_, fun x a h ↦ ?_⟩
  · change (F.1 z).or (D₀.1 z) = some a
    cases hF : F.1 z with
    | none => exact hA.1 z a h
    | some v => exact congrArg some (hFA.1 z v a hF h)
  · change (F.2.1 x).or (D₀.2.1 x) = some a
    cases hF : F.2.1 x with
    | none => exact hA.2.1 x a h
    | some v => exact congrArg some (hFA.2.1 x v a hF h)
  · change (F.2.2 x).or (D₀.2.2 x) = some a
    cases hF : F.2.2 x with
    | none => exact hA.2.2 x a h
    | some v => exact congrArg some (hFA.2.2 x v a hF h)

/-- Static cells held by the decompressed databases on no frozen row lie in the frozen register
over the decompressed databases. -/
theorem sub_hwView_of_disjoint (hA : Sub A D₀)
    (hFA : (∀ z, F.1 z = none ∨ A.1 z = none) ∧ (∀ x, F.2.1 x = none ∨ A.2.1 x = none) ∧
      ∀ x, F.2.2 x = none ∨ A.2.2 x = none) :
    Sub A (hwView F D₀) :=
  sub_hwView_of_compat hA
    ⟨fun z _ _ hF hA' ↦ ((hFA.1 z).elim (fun h ↦ by rw [h] at hF; cases hF)
        fun h ↦ by rw [h] at hA'; cases hA'),
      fun x _ _ hF hA' ↦ ((hFA.2.1 x).elim (fun h ↦ by rw [h] at hF; cases hF)
        fun h ↦ by rw [h] at hA'; cases hA'),
      fun x _ _ hF hA' ↦ ((hFA.2.2 x).elim (fun h ↦ by rw [h] at hF; cases hF)
        fun h ↦ by rw [h] at hA'; cases hA')⟩

/-- **`t` agrees with static cells off the frozen register.** -/
theorem fills_static_of_disjoint (hA : Sub A D₀)
    (hFA : (∀ z, F.1 z = none ∨ A.1 z = none) ∧ (∀ x, F.2.1 x = none ∨ A.2.1 x = none) ∧
      ∀ x, F.2.2 x = none ∨ A.2.2 x = none) :
    Fills A (shadowKeys F D₀) :=
  fills_static (sub_hwView_of_disjoint hA hFA)

/-- **A total witness of the held log**: a view holding `L`, filled by `shadowKeys F D₀`, inside the
static physical view and the full shadow view. -/
theorem exists_witness (hs : Sub W F) (hc : NoContact F W D) (hA : Sub A D₀)
    (h₀ : DbReg.Agrees L (hwView W D₀)) (h : DbReg.Agrees L (hwView W D)) :
    ∃ V : DbReg X Z, DbReg.Agrees L V ∧ Fills V (shadowKeys F D₀) ∧
      Sub V (hwView W (hwView A D)) ∧ Sub V (hwView F (hwView A D)) ∧ Sub V (hwView F D₀) :=
  ⟨_, agrees_witnessView hs hc hA h₀ h, fills_witnessView, sub_witnessView_static,
    sub_witnessView_frozen_static hs, sub_witnessView_overlay⟩

/-! ## The held verifier -/

/-- **A held verifier run along the log is the verifier in the shadow world of the witness**, and
every read of every byte call under the witness functions is held by the static physical view, the
full shadow view and the decompressed shadow view. -/
theorem witness_verify {π : Equiv.Perm (X × Z)} (hs : Sub W F) (hc : NoContact F W D)
    (hA : Sub A D₀) (h₀ : DbReg.Agrees L (hwView W D₀)) (h : DbReg.Agrees L (hwView W D))
    (P : Word) (T : Table) (pk : Bytes) (f : QuantumGame.F) {a : Bool}
    (hrun : ∀ V : DbReg X Z, DbReg.Agrees L V → heldEval π V (verifyProg P T pk f) = some a) :
    Id.run (Gen.verify (hashes (withBases (publicH (toKeccak (spongePerm (shadowKeys F D₀) π)))
      zeroBases) P zeros T) pk f.1.toList f.2) = a ∧
    ∀ x, ByteCalls (fun x ↦ (keccakProg x).eval (toKeccak (spongePerm (shadowKeys F D₀) π)))
        (Gen.verify byteHashes pk f.1.toList f.2) x →
      ∀ e ∈ spongeReads π (shadowKeys F D₀).1 (shadowKeys F D₀).2.1 (shadowKeys F D₀).2.2
          (blocks x),
        e.HeldBy (union W (hwView A D)) ∧ e.HeldBy (union F (hwView A D)) ∧
          e.HeldBy (union F D₀) := by
  have hV := hrun _ (agrees_witnessView hs hc hA h₀ h)
  refine ⟨(Gen.lifts_verify (hashLifts (toKeccak (spongePerm (shadowKeys F D₀) π)) zeroBases P T)
    _ _ _).symm.trans (heldEval_eval fills_witnessView _ hV), fun x hx e he ↦ ?_⟩
  have he := heldBy_verify_calls fills_witnessView P T pk f hV x hx e he
  exact ⟨heldBy_toDbs_of_sub sub_witnessView_static he,
    heldBy_toDbs_of_sub (sub_witnessView_frozen_static hs) he,
    heldBy_toDbs_of_sub sub_witnessView_overlay he⟩

end held

end leanSphincs.QuantumGame.Qrpm.Judge

end
