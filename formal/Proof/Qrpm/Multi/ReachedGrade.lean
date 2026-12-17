module

public import Proof.Qrpm.Multi.GuardReach

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open QuantumGame.Qrpm Paths Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  GraphRuntime.Staged Trial Pages
open scoped Classical ENNReal

variable {n : ℕ} {π : Equiv.Perm (X × Z)} {p : Profile} {A : Fin n → Word}
  {T : Fin n → Table} {y : Fin n → @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] {D : QReg}
  {m₀ : Finset S × M} {h : Book.Hist} {ρ : SubState (D × Live.State X Z S M)}

private theorem guarded_grade (s : X × Z) (u : X × Z → M → Option X → M)
    {g : ℕ} (hg : GradedJ π p A T y f g ρ) (r₁ r₂ r₃) :
    GradedJ π p A T y f (g + 3) (g₃ m₀ π (first π p A T y f t h)
      (second π p A T y f t h) s u ρ r₁ r₂ r₃) := by
  by_cases hb : (wv π s r₁).1 ∈ guardX π p A T y f t h ∨ cv π s r₁ r₂ ∈ guardZ π p A T y f t h
  · intro a b hab
    rw [g₃_zero π p A T y f t m₀ h s u ρ r₁ r₂ r₃ hb] at hab
    exact (hab rfl).elim
  obtain ⟨hx,hz⟩ := not_or.mp hb
  rw [g₃_good π p A T y f t m₀ h s u ρ r₁ r₂ r₃ hx hz]
  exact gradedJ_t₃ m₀ true s u hg r₁ r₂ r₃

/-- A guarded search stops on a hit, but needs space for at most the entire window. -/
theorem reached_grade {inp : Base → Input} {u : Mark M} {bs : List Base}
    {tr : List (Base × HashOutput)} {σ : SubState (D × Live.State X Z S M)}
    (hr : Reached m₀ π (first π p A T y f t) (second π p A T y f t) (Book.upd π)
      inp u (@digestLands p.params) h bs ρ tr σ) :
    ∀ g, GradedJ π p A T y f g ρ → GradedJ π p A T y f (g + 3 * bs.length) σ := by
  induction hr with
  | nil => intro g hg; simpa using hg
  | hit r₁ r₂ r₃ _ =>
    intro g hg
    exact (guarded_grade _ _ hg r₁ r₂ r₃).mono (by simp only [List.length_cons]; omega)
  | miss r₁ r₂ r₃ _ _ ih =>
    intro g hg
    exact (ih _ (guarded_grade _ _ hg r₁ r₂ r₃)).mono (by simp only [List.length_cons]; omega)

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
