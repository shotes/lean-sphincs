module

public import Proof.Quantum.StaticWave.Award

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β ι : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (F : α → SubState (B × R.D) → ℝ≥0∞) (parts : Partition R.D ι)

theorem award_partition (suffix : α → QComp (recHwSpec X Z S M) B C β)
    (hc : Compatible ports R v sg suffix G parts)
    (hf : ∀ a ρ, F a (parts.cut (A := B) none ρ) = ∑' i, F a (parts.cut (A := B) (some i) ρ))
    (x : QComp (spec (wires ports X Z)) A B α) (t : Memo) (ρ : SubState (A × R.D)) :
    award ports R v sg G F x t (parts.cut none ρ) =
      ∑' i, award ports R v sg G F x t (parts.cut (some i) ρ) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact hf a ρ
  | primBind A B o k ih =>
    let d := (LocalSig.Interp.instruments o).frame R.D
    let f := fun b ↦ award ports R v sg G F (k b) t
    change (∑' b, f b (d.post (parts.cut none ρ) b)) =
      ∑' i, ∑' b, f b (d.post (parts.cut (some i) ρ) b)
    rw [tsum_comm]
    simp_rw [show ∀ i b, d.post (parts.cut i ρ) b =
      parts.cut (A := LocalSig.instruments.next o b) i (d.post ρ b) from fun i b ↦ hc.prim o i ρ b]
    exact tsum_congr fun b ↦ ih b F suffix hc hf t (d.post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact parts.across (A := A) (B := QReg.of (wires ports X Z i × E)) _
        (hc.direct i E e) (fun r ↦ award ports R v sg G F (k r) t)
        (fun r ↦ ih r F suffix hc hf t) ρ
    | sign m =>
      let pay := fun (w : Word) (t' : Memo) (σ : SubState (A × R.D)) ↦
        ∑' r, award ports R v sg G F (k r) t' ((request R v sg m E e w).post σ r)
      have split (w : Word) (u : Memo) (σ : SubState (A × R.D)) :
          pay w u (parts.cut none σ) = ∑' i, pay w u (parts.cut (some i) σ) :=
        parts.across (A := A) (B := QReg.of (U × E)) _ (hc.sign m E e w)
          (fun r ↦ award ports R v sg G F (k r) u) (fun r ↦ ih r F suffix hc hf u) σ
      let next := fun σ ↦ match t m with
        | some w => pay w t σ
        | none => avg fun w ↦ pay w (Function.update t m (some w)) (retain (G A m w) σ)
      have he (σ : SubState (A × R.D)) : award ports R v sg G F
          (QuantumComp₂.queryBind (.sign m) E e k) t σ = next σ := by
        erw [award.eq_4 ports R v sg G F A t σ m E e (fun b ↦ k b.down)]
        unfold next
        cases t m <;> rfl
      refine (he _).trans (Eq.trans ?_ (tsum_congr fun i ↦ (he (parts.cut (some i) ρ)).symm))
      unfold next
      cases t m with
      | some w => exact split w t ρ
      | none =>
        dsimp only
        rw [← avg_tsum]
        simp_rw [hc.clear]
        exact avg_congr fun w ↦ split w _ _

end leanSphincs.QuantumGame.StaticWave.Cut
