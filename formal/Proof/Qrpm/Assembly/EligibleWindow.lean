module

public import Proof.Qrpm.Assembly.EligibleLoad
public import Proof.Qrpm.Assembly.Window
public import Proof.Qrpm.Assembly.Freeze

@[expose] public section

/-!
# The prior window with the structural hardwire

`Load.prior_window` charges every database cell as eighteen `H_msg` labels (`touched_card`), so
the live database `D` and the earlier programs `W` must stay below `6 q + K`, `K + 38 ≤ 2^48`. A
database carrying the frozen structural table (`Paths.frozen`, one row per round, `R ≤ 2^64`)
would cost `18 R` labels per request this way. Here such cells are charged by their **actual
label fibers**:

* `Covered D D₀ Hh Hk Hk'`: every cell of `D` is a cell of `D₀` or lies in the hardwired sets
  `Hh, Hk, Hk'` (`frozen_covered`: the frozen table lies in the structural sets `hwH, hwK, hwK'` of
  `EligibleStruct`, whatever the remaining database).
* `prior_window_hw`: if `D` and `W` are covered by `D₀`, `W₀` of size at most `6 q + K` and the
  labels of each request incident to the hardwired sets lie in at most two bases (`hload`), the
  prior-window mass is still `priorRate (108 q + 2^53) (limit p)` times the trace, for both
  profiles: `18 (6 q + K) + 36 + 2 ≤ 108 q + 2^53`, the self-aliases and the two hardwired bases.
  Only the request's own fiber is charged: the window of request `m` meets only labels `(m, ·)`.
* `prior_window_struct`: the same with the structural sets of `(π, k, k', y)` under the static
  event `HwLoad2` (`EligibleLoad`), which fails for at most `2^-94` of uniform `(y, π, k, k')`
  with an arbitrary root (`avg_not_hwLoad2_masked_le`).
-/

namespace leanSphincs.QuantumGame.Qrpm.Load

open Finset Spec QuantumBridge Stopped Stopped.Grades _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid Paths
open scoped ENNReal ComplexOrder

/-- Every cell of `D` is a cell of `D₀` or lies in the hardwired sets. -/
def Covered (D D₀ : DbReg X Z) (Hh : Finset Z) (Hk Hk' : Finset X) : Prop :=
  (∀ z, (D.1 z).isSome = true → (D₀.1 z).isSome = true ∨ z ∈ Hh) ∧
    (∀ x, (D.2.1 x).isSome = true → (D₀.2.1 x).isSome = true ∨ x ∈ Hk) ∧
    (∀ x, (D.2.2 x).isSome = true → (D₀.2.2 x).isSome = true ∨ x ∈ Hk')

theorem mem_supp_iff {A B : Type} [Fintype A] (D : _root_.Quantum.Database A B) (x : A) :
    x ∈ supp D ↔ (D x).isSome = true := by
  simp [supp]

/-- An incident label of a covered database is incident to `D₀` or to the hardwired sets. -/
theorem incident_of_covered {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    {D D₀ : DbReg X Z} {Hh : Finset Z} {Hk Hk' : Finset X} (hc : Covered D D₀ Hh Hk Hk')
    {d : Lab} (hd : incident P root k k' π D d) :
    incident P root k k' π D₀ d ∨ Hit P root k k' π Hh Hk Hk' d := by
  unfold incident at hd ⊢
  unfold Hit
  simp only [mem_supp_iff] at hd ⊢
  rcases hd with h | h | h
  · rcases hc.1 _ h with e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inl e)
  · rcases hc.2.1 _ h with e | e
    · exact Or.inl (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inl e))
  · rcases hc.2.2 _ h with e | e
    · exact Or.inl (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inr e))

/-- **The prior window with a hardwire charged by label fibers.** `D` and `W` may contain any
cells of `Hh, Hk, Hk'` beyond `D₀`, `W₀`; the labels of each request incident to these sets lie in
at most two bases. -/
theorem prior_window_hw (p : Profile) {α : Type} [Fintype α] (m : α → Req)
    (D W D₀ W₀ : α → DbReg X Z) {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    {Hh : Finset Z} {Hk Hk' : Finset X} (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (ha : SelfLoad36 P root k k' π)
    {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (hD : ∀ a, Covered (D a) (D₀ a) Hh Hk Hk') (hW : ∀ a, Covered (W a) (W₀ a) Hh Hk Hk')
    (hsize : ∀ a, 0 < (σ a a).re → size (D₀ a) + size (W₀ a) ≤ 6*q + K)
    (hload : ∀ m : Req, ∃ S : Finset Base, #S ≤ 2 ∧
      ∀ b, Hit P root k k' π Hh Hk Hk' (m, b) → b ∈ S) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π (D a) ∪
        touched P root k k' π (W a) ∪ aliasLabels P root k k' π (m a),
        d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re := by
  choose S hS hSm using hload
  have hsub : ∀ b, {a | ∃ d ∈ touched P root k k' π (D a) ∪ touched P root k k' π (W a) ∪
      aliasLabels P root k k' π (m a), d ∈ window (Prod.mk (m a)) b (limit p)} ⊆
      {a | ∃ d ∈ touched P root k k' π (D₀ a) ∪ touched P root k k' π (W₀ a) ∪
        aliasLabels P root k k' π (m a) ∪ (S (m a)).image (Prod.mk (m a)),
        d ∈ window (Prod.mk (m a)) b (limit p)} := by
    intro b a ha
    simp only [Set.mem_ofPred_eq, mem_union, mem_touched] at ha ⊢
    obtain ⟨d, hd, hw⟩ := ha
    obtain ⟨i, -, rfl⟩ := Diagonal.mem_window.mp hw
    refine ⟨_, ?_, hw⟩
    rcases hd with (h | h) | h
    · rcases incident_of_covered (hD a) h with e | e
      · exact Or.inl (Or.inl (Or.inl e))
      · exact Or.inr (mem_image.mpr ⟨_, hSm (m a) _ e, rfl⟩)
    · rcases incident_of_covered (hW a) h with e | e
      · exact Or.inl (Or.inl (Or.inr e))
      · exact Or.inr (mem_image.mpr ⟨_, hSm (m a) _ e, rfl⟩)
    · exact Or.inl (Or.inr h)
  refine (avg_mono fun b ↦ diagMass_mono (hsub b) σ).trans ?_
  refine avg_diagMass_window_le_adaptive (fun a ↦ Prod.mk (m a))
    (fun _ _ _ h ↦ (Prod.mk.inj h).2) _ (limit p) hσ ?_
  intro a hpos
  have hD₀ := touched_card hp hr hs (D₀ a)
  have hW₀ := touched_card hp hr hs (W₀ a)
  have h := hsize a hpos
  have hal : #(aliasLabels P root k k' π (m a)) ≤ 36 :=
    card_image_le.trans (ha (m a))
  have him : #((S (m a)).image (Prod.mk (m a))) ≤ 2 := card_image_le.trans (hS (m a))
  refine (card_union_le _ _).trans ((Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _).trans ?_)
  norm_num at hk ⊢
  omega

section params

variable [Params] (M : Mat)

/-- **The labels incident to the structural rows lie in two bases per request** under
`HwLoad2`. -/
theorem hload_of_hwLoad2 {P root : Bytes} {π : Equiv.Perm (X × Z)} {k k' : X → Z}
    {y : Round → X} (h : HwLoad2 M P π k k' y) (hr : root.length = N) (m : Req) :
    ∃ S : Finset Base, #S ≤ 2 ∧
      ∀ b, Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b) → b ∈ S := by
  classical
  by_cases h1 : ∃ b, Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b)
  · obtain ⟨b₁, hb₁⟩ := h1
    by_cases h2 : ∃ b, b ≠ b₁ ∧
        Hit P root k k' π (hwH M π k k' y) (hwK M y) (hwK' M π k k' y) (m, b)
    · obtain ⟨b₂, hne, hb₂⟩ := h2
      refine ⟨{b₁, b₂}, (card_insert_le _ _).trans (by rw [card_singleton]), fun b hb ↦ ?_⟩
      by_contra hn
      rw [mem_insert, mem_singleton, not_or] at hn
      exact h root hr m b₁ b₂ b (Ne.symm hne) (Ne.symm hn.1) (Ne.symm hn.2) hb₁ hb₂ hb
    · refine ⟨{b₁}, by rw [card_singleton]; omega, fun b hb ↦ ?_⟩
      by_contra hn
      exact h2 ⟨b, by simpa using hn, hb⟩
  · exact ⟨∅, by rw [card_empty]; omega, fun b hb ↦ (h1 ⟨b, hb⟩).elim⟩

/-- **The strengthened prior window**: `D` and `W` may carry any cells of the structural rows of
`(π, k, k', y)` beside `D₀`, `W₀` of size `6 q + K`, on the static event `HwLoad2`. -/
theorem prior_window_struct (p : Profile) {α : Type} [Fintype α] (m : α → Req)
    (D W D₀ W₀ : α → DbReg X Z) {P root : Bytes} {k k' : X → Z} {π : Equiv.Perm (X × Z)}
    {y : Round → X} (hp : P.length = N) (hr : root.length = N)
    (hs : HStatic18 P root k k' π) (ha : SelfLoad36 P root k k' π) (hL : HwLoad2 M P π k k' y)
    {q K : ℕ} (hk : K + 38 ≤ 2 ^ 48) {σ : Matrix α α ℂ} (hσ : σ.PosSemidef)
    (hD : ∀ a, Covered (D a) (D₀ a) (hwH M π k k' y) (hwK M y) (hwK' M π k k' y))
    (hW : ∀ a, Covered (W a) (W₀ a) (hwH M π k k' y) (hwK M y) (hwK' M π k k' y))
    (hsize : ∀ a, 0 < (σ a a).re → size (D₀ a) + size (W₀ a) ≤ 6*q + K) :
    avg (fun b ↦ diagMass {a | ∃ d ∈ touched P root k k' π (D a) ∪
        touched P root k k' π (W a) ∪ aliasLabels P root k k' π (m a),
        d ∈ window (Prod.mk (m a)) b (limit p)} σ) ≤
      priorRate (108*q + 2 ^ 53) (limit p) * ENNReal.ofReal σ.trace.re :=
  prior_window_hw p m D W D₀ W₀ hp hr hs ha hk hσ hD hW hsize (hload_of_hwLoad2 M hL hr)

/-! ## The frozen table lies in the structural sets -/

theorem mem_of_isSome_lookup_expose {A B : Type} [DecidableEq A] (S : List A) (f : A → B)
    {a : A} (h : ((expose S f).lookup a).isSome = true) : a ∈ S := by
  induction S with
  | nil => simp [expose] at h
  | cons c S ih =>
    by_cases e : a = c
    · exact e ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (ih ?_)
      have e' : (a == c) = false := beq_false_of_ne e
      simpa [expose, List.lookup, e'] using h

theorem mem_ports {π : Equiv.Perm (X × Z)} {y : Round → X} {f : JointKey} {a : X ⊕ X}
    (h : a ∈ ports M π y f) :
    (∃ r, a = .inl (xp M y r)) ∨ ∃ r, a = .inr (midAt M π y f r).1 := by
  unfold ports at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨r, -, e⟩ := List.mem_map.mp h
    exact Or.inl ⟨r, e.symm⟩
  · obtain ⟨r, -, e⟩ := List.mem_map.mp h
    exact Or.inr ⟨r, e.symm⟩

/-- **The frozen structural table is covered by the structural sets**, beside any database. -/
theorem frozen_covered (π : Equiv.Perm (X × Z)) (y : Round → X) (f : JointKey)
    (D₀ : DbReg X Z) :
    Covered (frozen M π y f) D₀ (hwH M π (keys f).1 (keys f).2 y) (hwK M y)
      (hwK' M π (keys f).1 (keys f).2 y) := by
  refine ⟨fun z hz ↦ Or.inr ?_, fun x hx ↦ Or.inr ?_, fun x hx ↦ Or.inr ?_⟩
  · by_cases hc : ∃ r, capAt M π y f r = z
    · obtain ⟨r, rfl⟩ := hc
      exact mem_image.mpr ⟨r, mem_univ r, rfl⟩
    · exfalso
      change (installed (capAt M π y f) (fun r ↦ y r - (midAt M π y f r).1) z).isSome = true
        at hz
      unfold installed at hz
      simp [hc] at hz
  · have hm := mem_of_isSome_lookup_expose (ports M π y f) f (a := .inl x) hx
    rcases mem_ports M hm with ⟨r, e⟩ | ⟨r, e⟩
    · exact mem_image.mpr ⟨r, mem_univ r, (Sum.inl.inj e).symm⟩
    · exact absurd e Sum.inl_ne_inr
  · have hm := mem_of_isSome_lookup_expose (ports M π y f) f (a := .inr x) hx
    rcases mem_ports M hm with ⟨r, e⟩ | ⟨r, e⟩
    · exact absurd e Sum.inr_ne_inl
    · exact mem_image.mpr ⟨r, mem_univ r, (Sum.inr.inj e).symm⟩

end params

end leanSphincs.QuantumGame.Qrpm.Load

end
