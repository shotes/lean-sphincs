module

public import Proof.Qrpm.Assembly.PrunedBound
public import Proof.Qrpm.Assembly.MaskCost

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Live

open Finset Spec Private Stopped Stopped.Grades StaticWave QuantumBridge Paths Core Load
  GraphLabels GraphRuntime.Staged.Pruning FullPrior _root_.Quantum _root_.Quantum.Sponge
open scoped Classical

variable {X₀ Z₀ M : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]

def rates (s : HwReg X₀ Z₀ M) : Finset X₀ := supp s.1.2.2 ∪ supp s.2.1.2.2

def caps (s : HwReg X₀ Z₀ M) : Finset Z₀ := supp s.1.1 ∪ supp s.2.1.1

private theorem size_rows {A B : Type} [Fintype A] [DecidableEq A]
    (D W : Database A B) (E : Finset A) :
    #(supp D ∪ supp W) ≤ dbGrade ∅ D + dbGrade E W + #E := by
  refine (card_union_le _ _).trans ?_
  simp only [Stopped.Grades.dbGrade, Stopped.Grades.grade, sdiff_empty, add_assoc]
  exact Nat.add_le_add_left ((card_le_card (show supp W ⊆ (supp W \ E) ∪ E from fun a ha ↦
    mem_union.mpr (or_iff_not_imp_right.mpr fun h ↦ mem_sdiff.mpr ⟨ha,h⟩))).trans
    (card_union_le _ _)) _

theorem rates_le (s : HwReg X₀ Z₀ M) (Hh : Finset Z₀) (Hk Hk' : Finset X₀) :
    #(rates s) ≤ fullGrade Hh Hk Hk' s + #Hk' := by
  refine (size_rows s.1.2.2 s.2.1.2.2 Hk').trans (Nat.add_le_add_right ?_ _)
  exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem caps_le (s : HwReg X₀ Z₀ M) (Hh : Finset Z₀) (Hk Hk' : Finset X₀) :
    #(caps s) ≤ fullGrade Hh Hk Hk' s + #Hh := by
  refine (size_rows s.1.1 s.2.1.1 Hh).trans (Nat.add_le_add_right ?_ _)
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

/-- At a signing prefix we may charge the whole structural path family for a
*downstream* hit. This count is not used to charge the first randomizer window. -/
theorem occupancy (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
    (y : @Paths.Round p.params → X) (f : JointKey) {q : ℕ} (hq : q ≤ 2^65)
    (s : HwReg X Z M) (hs : letI := p.params; GraphRuntime.Staged.Pruning.grade π mat y f s ≤
      6*q + GraphCost.graphReads p) : #(rates s) ≤ 2^77 ∧ #(caps s) ≤ 2^77 := by
  let _ := p.params
  have h1 : #(hwK' mat π (keys f).1 (keys f).2 y) ≤ 2^76 :=
    card_image_le.trans (card_univ.trans_le (round_count p))
  have h2 : #(hwH mat π (keys f).1 (keys f).2 y) ≤ 2^76 :=
    card_image_le.trans (card_univ.trans_le (round_count p))
  have ht : 6*q + GraphCost.graphReads p + 2^76 ≤ 2^77 := by
    have := GraphCost.graphReads_add_le p
    omega
  exact ⟨(rates_le s _ _ _).trans ((Nat.add_le_add hs h1).trans ht),
    (caps_le s _ _ _).trans ((Nat.add_le_add hs h2).trans ht)⟩

/-- The actual first K address is determined before either mask is drawn. -/
theorem entry_free (P root : Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z))
    (D : DbReg X Z) (d : Lab) (h : d ∉ touched P root k k' π D) : D.2.1 (hmIn P root d).1 = none := by
  simp only [mem_touched, incident, mem_supp_iff] at h
  exact not_not.mp fun hn ↦ h (.inr (.inl (Option.isSome_iff_ne_none.mpr hn)))

private theorem omit_pair {A : Type} [DecidableEq A] (S T U : Finset A) (L : List A)
    (ha : ¬∃ x ∈ S ∪ T ∪ U, x ∈ L) {d : A} (hd : d ∈ L) : d ∉ S ∧ d ∉ T :=
  ⟨fun h ↦ ha ⟨d, mem_union_left _ (mem_union_left _ h), hd⟩,
   fun h ↦ ha ⟨d, mem_union_left _ (mem_union_right _ h), hd⟩⟩

theorem window_free (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
    (y : @Paths.Round p.params → X) (f : JointKey) (B : QReg) (m : Req) (w : Word)
    (a : B × Store p M) (ha : a ∈ clear π p P y f M B m w) {d : Lab}
    (hd : d ∈ window (Prod.mk m) (base w) (limit p)) :
    let x := (hmIn P.toList (rootBytes p y) d).1
    a.2.1.2.1 x = none ∧ a.2.2.1.2.1 x = none := by
  let _ := p.params
  let hit := touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π
  have he := omit_pair (hit a.2.1) (hit a.2.2.1)
    (aliasLabels P.toList (rootBytes p y) (keys f).1 (keys f).2 π m) _ ha hd
  exact ⟨entry_free P.toList (rootBytes p y) (keys f).1 (keys f).2 π a.2.1 d he.1,
    entry_free P.toList (rootBytes p y) (keys f).1 (keys f).2 π a.2.2.1 d he.2⟩

end leanSphincs.QuantumGame.Qrpm.Live
