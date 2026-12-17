module

public import Proof.Quantum.StaticWave.Award
public import Proof.Quantum.StaticWave.PrunedGame
public import Proof.Quantum.StaticWave.Reserve

@[expose] public section

/-!
# The unprojected award is the plain game

`award_plain`: with no projection on first requests (`G = univ`) and the final effect
`F a τ = ∑' r, wt (retain {x | x.2 ∈ J} ((run₂ (suffix a)).post τ r))`, the award equals the
average over completed tables `memoFill t r` of the same weight on the actual play.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

private theorem retain_univ_eq {A : Type} [Fintype A] [DecidableEq A] (ρ : SubState A) :
    retain Set.univ ρ = ρ :=
  SubState.ext (by
    ext a b
    change (setProj (Set.univ : Set A) * ρ.matrix * (setProj Set.univ)ᴴ : Matrix A A ℂ) a b = _
    rw [conjTranspose_setProj, setProj, mul_diagonal, diagonal_mul]
    simp)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β) (J : Set R.D)

private theorem payoff_keep : Payoff (fun τ : SubState (C × R.D) ↦ wt (retain {x | x.2 ∈ J} τ)) :=
  Payoff.restrict ⟨Weight.total, fun _ ↦ le_rfl⟩ _

private theorem keep_prim (a : Bases) (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (spec (wires ports X Z)) (LocalSig.instruments.next o b) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (QuantumComp₂.primBind o k)).post ρ y)) =
      ∑' b, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k b)).post
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (QuantumComp₂.primBind o fun b ↦
    QuantumComp₂.bind (realizeT v (template ports (fun m ↦ sg (a m) m) (k b))) suffix)).post ρ y)) = _
  rw [run₂_primBind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

private theorem keep_query (a : Bases) (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
    (k : Unit → QComp (spec (wires ports X Z)) (QReg.of (wires ports X Z i × E)) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix a (QuantumComp₂.queryBind (.direct i) E e k)).post ρ y)) =
      ∑' r, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k r)).post
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments
    (QuantumComp₂.queryBind (.inl (.inl (.inl (ports i)))) E e fun r ↦
      QuantumComp₂.bind (realizeT v (template ports (fun m ↦ sg (a m) m) (k r))) suffix)).post
        ρ y)) = _
  erw [run₂_queryBind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

private theorem keep_sign (a : Bases) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (spec (wires ports X Z)) (QReg.of (U × E)) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix a (QuantumComp₂.queryBind (.sign m) E e k)).post ρ y)) =
      ∑' r, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k r)).post
        ((request R v sg m E e (a m)).post ρ r) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (QuantumComp₂.bind
    (realizeT v ((framed (sg (a m)) m E e).bind fun r ↦
      template ports (fun m ↦ sg (a m) m) (k r))) suffix)).post ρ y)) = _
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc, run₂_bind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

/-- **The unprojected award is the plain game**: without first-request projections and with the
final weight of `J` on the oracle register after the suffix, the award is exactly the average over
completed tables of that weight on the actual play. -/
theorem award_plain (x : QComp (spec (wires ports X Z)) A B α) (t : Memo)
    (ρ : SubState (A × R.D)) :
    award ports R v sg (fun _ _ _ ↦ Set.univ)
        (fun a τ ↦ ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post τ r)))
        x t ρ =
      avg fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix (memoFill t r) x).post ρ y)) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a =>
    let p := ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post ρ r))
    change p = avg fun _ : Bases ↦ p
    rw [avg_const]
  | primBind A B o k ih =>
    simp only [keep_prim ports R v sg suffix J]
    rw [avg_tsum]
    exact tsum_congr fun b ↦ ih b suffix t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      simp only [keep_query ports R v sg suffix J]
      rw [avg_tsum]
      exact tsum_congr fun r ↦ ih r suffix t _
    | sign m =>
      have next (t' : Memo) (w : Word) (hw : ∀ r, memoFill t' r m = w) :
          (avg fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix (memoFill t' r)
            (QuantumComp₂.queryBind (.sign m) E e k)).post ρ y))) =
          ∑' b, award ports R v sg (fun _ _ _ ↦ Set.univ)
            (fun a τ ↦ ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post τ r)))
            (k b) t' ((request R v sg m E e w).post ρ b) := by
        simp only [keep_sign ports R v sg suffix J, hw]
        rw [avg_tsum]
        exact tsum_congr fun b ↦ (ih b suffix t' _).symm
      erw [award.eq_4 ports R v sg (fun _ _ _ ↦ Set.univ) _ A t ρ m E e (fun b ↦ k b.down)]
      cases hm : t m with
      | some w => exact (next t w fun r ↦ by simp [memoFill, hm]).symm
      | none =>
        rw [miss t m hm (fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix r
          (QuantumComp₂.queryBind (.sign m) E e k)).post ρ y)))]
        refine avg_congr fun w ↦ ?_
        rw [retain_univ_eq]
        exact (next _ w fun r ↦ memoFill_update_self t m r w).symm

end leanSphincs.QuantumGame.StaticWave.Cut
