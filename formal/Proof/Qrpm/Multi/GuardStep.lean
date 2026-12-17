module

public import Proof.Qrpm.Multi.Guards

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Live Trial Book FullPrior

/-- Passing from global exclusions to one user's exclusions charges at most the entire
structural registry once. The live databases do not change. -/
theorem grade_le {N : Type} (H : Finset Z) (K K' : Finset X)
    (H₀ : Finset Z) (K₀ K₀' : Finset X) (a : HwReg X Z N) :
    fullGrade H₀ K₀ K₀' a ≤ fullGrade H K K' a + (H.card + K.card + K'.card) := by
  have h := Room.size_hw_le H K K' a.2.1
  have h₀ := Grades.dbGrade_le_size H₀ a.2.1.1
  have h₁ := Grades.dbGrade_le_size K₀ a.2.1.2.1
  have h₂ := Grades.dbGrade_le_size K₀' a.2.1.2.2
  unfold fullGrade hwGrade at *
  omega

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word)
  (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : QReg}

theorem selected_grade (i : Fin n) {H : Finset Z} {K K' : Finset X}
    {g : ℕ} {ρ : SubState (D × Live.State X Z S M)}
    (hg : QuerySupportedOn (fun a ↦ fullGrade H K K' a.2) (Set.Iic g) ρ.matrix) :
    Trial.Graded π p (material p (A i) (T i)) (y i) f (g + (H.card + K.card + K'.card)) ρ := by
  let _ := p.params
  exact hg.imp fun a ha ↦ (grade_le H K K' _ _ _ a.2).trans (Nat.add_le_add_right ha _)

variable (m₀ : Finset S × M) (h : Hist) (s : X × Z) (u : X × Z → M → Option X → M)
  (ρ : SubState (D × Live.State X Z S M)) (r₁ r₂ : Option Z × (Finset S × M))
  (r₃ : Option X × (Finset S × M))

theorem g₃_good (hx : (wv π s r₁).1 ∉ guardX π p A T y f t h)
    (hz : cv π s r₁ r₂ ∉ guardZ π p A T y f t h) :
    g₃ m₀ π (first π p A T y f t h) (second π p A T y f t h) s u ρ r₁ r₂ r₃ =
      t₃ m₀ π true s u ρ r₁ r₂ r₃ := by
  have e₁ : first π p A T y f t h s r₁ = Trial.guard true {a | Fresh true (wv π s r₁).1 a} := by
    ext a
    simp only [first, rateGuard, missK, Trial.guard, Set.mem_ofPred_eq, ↓reduceIte, and_iff_left hx]
  have e₂ : second π p A T y f t h s r₁ r₂ = Trial.guard true {a | Stopped.FreshH (cv π s r₁ r₂) a} := by
    ext a
    simp only [second, capGuard, missH, Trial.guard, Set.mem_ofPred_eq, ↓reduceIte,
      and_iff_left hz, and_iff_left hx]
  unfold g₃ g₂ g₁ t₃ t₂ t₁
  rw [e₁, e₂]

theorem g₃_zero (hb : (wv π s r₁).1 ∈ guardX π p A T y f t h ∨
    cv π s r₁ r₂ ∈ guardZ π p A T y f t h) :
    (g₃ m₀ π (first π p A T y f t h) (second π p A T y f t h) s u ρ r₁ r₂ r₃).matrix = 0 := by
  have hz : (g₂ m₀ π (first π p A T y f t h) (second π p A T y f t h) s ρ r₁ r₂).matrix = 0 := by
    ext a a'
    by_contra hn
    have ha := (supp_g₂ m₀ π (first π p A T y f t h) (second π p A T y f t h) s ρ r₁ r₂ a a' hn).1
    exact hb.elim ha.2 ha.1.2
  have hq : (qH m₀ (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂))
      (g₂ m₀ π (first π p A T y f t h) (second π p A T y f t h) s ρ r₁ r₂) r₃).matrix = 0 :=
    zero_read m₀ (liftRead (.readH (cv π s r₁ r₂) (u ((wv π s r₁).1, cv π s r₁ r₂)))) r₃ hz
  rw [g₃, join_eq, hq]
  rfl

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
