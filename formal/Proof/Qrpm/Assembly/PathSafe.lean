module

public import Proof.Qrpm.Assembly.Programmed
public import Proof.Quantum.StaticWave.SupportRules

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Support
open scoped Classical

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M] {D : S → Type}
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s}
  {B C : QReg} {α : Type} {I Q : Book X Z S → Prop} {d : Book X Z S}

/-- Every hardwired cell present in `W` is present in `W'`. -/
def HwKept (W W' : Hw X Z) : Prop :=
  (∀ z, W.1 z ≠ none → W'.1 z ≠ none) ∧ (∀ x, W.2.1 x ≠ none → W'.2.1 x ≠ none) ∧
    (∀ x, W.2.2 x ≠ none → W'.2.2 x ≠ none)

theorem HwKept.trans {W W' W'' : Hw X Z} (h : HwKept W W') (h' : HwKept W' W'') :
    HwKept W W'' :=
  ⟨fun z hz ↦ h'.1 z (h.1 z hz), fun x hx ↦ h'.2.1 x (h.2.1 x hx),
    fun x hx ↦ h'.2.2 x (h.2.2 x hx)⟩

/-- The cell a program port hardwires is present. -/
def HwHas : HwProg X Z → Hw X Z → Prop
  | .programH z _, W => W.1 z ≠ none
  | .programK x _, W => W.2.1 x ≠ none
  | .programK' x _, W => W.2.2 x ≠ none

theorem update_ne_none {κ ν : Type} [DecidableEq κ] {g : κ → Option ν} (b : κ) (c : ν) {a : κ}
    (h : g a ≠ none) : Function.update g b (some c) a ≠ none := by
  by_cases e : a = b
  · subst e
    rw [Function.update_self]
    exact Option.some_ne_none c
  · rwa [Function.update_of_ne e]

theorem hwKept_progUpdate (c : HwProg X Z) (W : Hw X Z) : HwKept W (progUpdate c W) := by
  cases c with
  | programH z x => exact ⟨fun _ h ↦ update_ne_none z x h, fun _ h ↦ h, fun _ h ↦ h⟩
  | programK x w => exact ⟨fun _ h ↦ h, fun _ h ↦ update_ne_none x w h, fun _ h ↦ h⟩
  | programK' x w => exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ update_ne_none x w h⟩

theorem hwHas_progUpdate (c : HwProg X Z) (W : Hw X Z) : HwHas c (progUpdate c W) := by
  cases c with
  | programH z x =>
    change Function.update W.1 z (some x) z ≠ none
    rw [Function.update_self]
    exact Option.some_ne_none x
  | programK x w =>
    change Function.update W.2.1 x (some w) x ≠ none
    rw [Function.update_self]
    exact Option.some_ne_none w
  | programK' x w =>
    change Function.update W.2.2 x (some w) x ≠ none
    rw [Function.update_self]
    exact Option.some_ne_none w

theorem HwHas.kept {c : HwProg X Z} {W W' : Hw X Z} (h : HwHas c W) (hk : HwKept W W') :
    HwHas c W' := by
  cases c with
  | programH z _ => exact hk.1 z h
  | programK x _ => exact hk.2.1 x h
  | programK' x _ => exact hk.2.2 x h

theorem hwKept_progUpdate₃ (c₁ c₂ c₃ : HwProg X Z) (W : Hw X Z) :
    HwKept W (progUpdate c₃ (progUpdate c₂ (progUpdate c₁ W))) :=
  ((hwKept_progUpdate c₁ W).trans (hwKept_progUpdate c₂ _)).trans (hwKept_progUpdate c₃ _)

theorem hwHas_progUpdate₁ (c₁ c₂ c₃ : HwProg X Z) (W : Hw X Z) :
    HwHas c₁ (progUpdate c₃ (progUpdate c₂ (progUpdate c₁ W))) :=
  ((hwHas_progUpdate c₁ W).kept (hwKept_progUpdate c₂ _)).kept (hwKept_progUpdate c₃ _)

theorem hwHas_progUpdate₂ (c₁ c₂ c₃ : HwProg X Z) (W : Hw X Z) :
    HwHas c₂ (progUpdate c₃ (progUpdate c₂ (progUpdate c₁ W))) :=
  (hwHas_progUpdate c₂ _).kept (hwKept_progUpdate c₃ _)

/-- A reveal of `T` records `T` and continues with the realized values on `T`. -/
theorem safe_reveal (T : Finset S)
    {k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B C α}
    (h : ∀ m (e : Book X Z S), e.1 = d.1 → e.2 = d.2 ∪ T →
      Safe I Q (realizeT v (k (restrictTo T v, m))) e) :
    Safe I Q (realizeT v (revealThen good T k)) d :=
  ⟨trivial, fun b _ ↦ h b.down _ rfl rfl⟩

/-- A program port hardwires the cell it realizes and keeps the label. -/
theorem safe_prog (p : LazyProg X Z S D) (hp : good p) {k : QComp (tmplSpec X Z S D M good) B C α}
    (h : ∀ e : Book X Z S, e.1 = progUpdate (p.realize v) d.1 → e.2 = d.2 →
      Safe I Q (realizeT v k) e) :
    Safe I Q (realizeT v (progThen p hp k)) d :=
  ⟨trivial, fun _ _ ↦ h _ rfl rfl⟩

end generic

section rounds

variable [Params] {M : Type} [Fintype M] [DecidableEq M] {A B : QReg} {α : Type}
  {I Q : Book X Z Joint.Coord → Prop} {d : Book X Z Joint.Coord}

theorem safe_peek {v : (s : Joint.Coord) → Field Val s} (i : Paths.Slot)
    {k : Val i → QComp (Joint.Circuit M) A B α}
    (h : ∀ e : Book X Z Joint.Coord, e.1 = d.1 → e.2 = d.2 ∪ {.inl i} →
      Safe I Q (realizeT v (k (v (.inl i)))) e) :
    Safe I Q (realizeT v (Joint.peek i k)) d :=
  safe_reveal _ fun _ ↦ h

variable (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)

/-- The three cells programmed by round `r` on the realized path are hardwired. -/
def SetAt (d : Book X Z Joint.Coord) (r : Round) : Prop :=
  d.1.2.1 (xp mat y r) ≠ none ∧ d.1.2.2 (midAt mat π y f r).1 ≠ none ∧
    d.1.1 (capAt mat π y f r) ≠ none

variable {π mat y f} in
theorem SetAt.kept {d e : Book X Z Joint.Coord} {r : Round} (h : SetAt π mat y f d r)
    (hk : HwKept d.1 e.1) : SetAt π mat y f e r :=
  ⟨hk.2.1 _ h.1, hk.2.2 _ h.2.1, hk.1 _ h.2.2⟩

variable (T : Private.Table) {U : Finset Joint.Coord}
  (hkey : ∀ c : X ⊕ X, (.inl (.inr c) : Joint.Coord) ∈ U)

include hkey in
/-- One realized round: its three cells become hardwired, earlier cells stay, and the
label only grows by the round's coordinate and two key coordinates. -/
theorem openRound_safe (r : Round) (hr : (.inl (.inl r) : Joint.Coord) ∈ U)
    {k : X × Z → QComp (Joint.Circuit M) A B α} (hd : d.2 ⊆ U)
    (h : ∀ e, HwKept d.1 e.1 → SetAt π mat y f e r → e.2 ⊆ U →
      Safe I Q (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
        (k (y r, capAt mat π y f r))) e) :
    Safe I Q (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k)) d := by
  refine safe_peek _ fun e₁ h₁ h₁' ↦ safe_peek _ fun e₂ h₂ h₂' ↦ safe_peek _ fun e₃ h₃ h₃' ↦
    safe_prog _ trivial fun e₄ h₄ h₄' ↦ safe_prog _ trivial fun e₅ h₅ h₅' ↦
    safe_prog _ trivial fun e₆ h₆ h₆' ↦ ?_
  rw [h₃, h₂, h₁] at h₄
  rw [h₄] at h₅
  rw [h₅] at h₆
  rw [h₅', h₄', h₃', h₂', h₁'] at h₆'
  refine h e₆ ?_ ⟨?_, ?_, ?_⟩ ?_
  · rw [h₆]
    exact hwKept_progUpdate₃ _ _ _ _
  · rw [h₆, xp, ← entr_fst mat π (keys f).1 (keys f).2]
    exact hwHas_progUpdate₁ (.programK _ _) _ _ _
  · rw [h₆]
    exact hwHas_progUpdate₂ _ (.programK' _ _) _ _
  · rw [h₆]
    exact hwHas_progUpdate (.programH _ _) _
  · rw [h₆']
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset hd
      (Finset.singleton_subset_iff.mpr (hkey _))) (Finset.singleton_subset_iff.mpr (hkey _)))
      (Finset.singleton_subset_iff.mpr hr)

variable (s : Position)

include hkey in
/-- The realized path through round `j` hardwires the cells of rounds `0, …, j`. -/
theorem openThrough_safe (hs : ∀ r : Round, r.1.1 = s → (.inl (.inl r) : Joint.Coord) ∈ U)
    (j : ℕ) (hj : j < nBlk s) {k : X × Z → QComp (Joint.Circuit M) A B α} (hd : d.2 ⊆ U)
    (h : ∀ e, HwKept d.1 e.1 → (∀ i (hi : i ≤ j), SetAt π mat y f e (atBlock s i (by omega))) →
      e.2 ⊆ U → Safe I Q (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
        (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj)))) e) :
    Safe I Q (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openThrough π s (bl mat y s) j hj k)) d := by
  induction j generalizing k with
  | zero =>
    refine openRound_safe π mat y f T hkey (atBlock s 0 hj) (hs _ rfl) hd fun e he hset hsub ↦ ?_
    refine h e he (fun i hi ↦ ?_) hsub
    obtain rfl : i = 0 := by omega
    exact hset
  | succ j ih =>
    rw [Joint.openThrough]
    refine ih (by omega) fun e he hset hsub ↦ ?_
    have hy : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [hy]
    refine openRound_safe π mat y f T hkey (atBlock s (j+1) hj) (hs _ rfl) hsub
      fun e' he' hset' hsub' ↦ h e' (he.trans he') (fun i hi ↦ ?_) hsub'
    by_cases hij : i = j + 1
    · subst hij
      exact hset'
    · exact (hset i (by omega)).kept he'

end rounds

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (B : QReg)
  (y : @Round p.params → X) (f : JointKey)

/-- **Emitting position `s`** hardwires the three cells of every round of `s`, keeps every
hardwired cell, and discloses only the payload, the rounds of `s`, and key coordinates. -/
theorem emit_safe {I : Book X Z (@Joint.Coord p.params) → Prop} (s : @Position p.params)
    {U : Finset (@Joint.Coord p.params)} {d : Book X Z (@Joint.Coord p.params)}
    (hd : d.2 ⊆ U)
    (hn : letI := p.params; ((reader p P T).payload (material p P T).P s).need ⊆ U)
    (hs : letI := p.params; ∀ r : Round, r.1.1 = s → (.inl (.inl r) : Joint.Coord) ∈ U)
    (hkey : letI := p.params; ∀ c : X ⊕ X, (.inl (.inr c) : Joint.Coord) ∈ U) :
    letI := p.params
    Safe I (fun e ↦ HwKept d.1 e.1 ∧
        (∀ r, SetAt π (material p P T) y f d r ∨ r.1.1 = s → SetAt π (material p P T) y f e r) ∧
        e.2 ⊆ U)
      (realizeT (GraphSigner.assign (V := Val) (assignment y f) T) (emit (M := M) π p P T B s)) d := by
  let _ := p.params
  refine Support.fetch _ ?_
  rw [payload_eq]
  refine openThrough_safe π (material p P T) y f T hkey s hs _ _
    (Finset.union_subset hd hn) fun e he hset hsub ↦ ⟨he, fun r hr ↦ ?_, hsub⟩
  rcases hr with hr | hr
  · exact hr.kept he
  · obtain ⟨⟨s', i⟩, hi⟩ := r
    obtain rfl : s' = s := hr
    exact hset i.val (Nat.le_sub_one_of_lt hi)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
