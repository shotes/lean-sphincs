module

public import Proof.Qrpm.Multi.Pruned
public import Proof.Qrpm.Multi.Hidden
public import Proof.Qrpm.Assembly.ShadowResidualPlain
public import Proof.Quantum.Multi.Twin

@[expose] public section

/-!
# The unprojected keyed contact residual is the contact weight of the linked program

The multi-user analogue of `Staged.Pruning.residual_univ_entry`.

* `keyed_award_plain`: with no projection on first requests (`G = univ`) and the final weight of
  `J` after the suffix, the keyed award is the average over the completions of the keyed memo of
  that weight on the eager tagged play.
* **`contactAt_univ`**: the uncut contact residual at the state after the users' setups is the
  average over the private words `R : Fin n → Bases` of all keys of `contactWeightₙ`, the weight
  of global contact at the end of the whole linked program `programmedₙ`, judge included.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.Private
open _root_.leanSphincs.QuantumGame.Multi.Keyed (Memo Key award play request)
open Stopped (Answer framed wires)
open StaticWave.Cut (retain wt Payoff)
open scoped ENNReal

section keyed

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β) (J : Set R.D)

private theorem payoff_keep :
    Payoff (fun τ : SubState (C × R.D) ↦ wt (retain {x | x.2 ∈ J} τ)) :=
  Payoff.restrict ⟨Cut.Weight.total, fun _ ↦ le_rfl⟩ _

private theorem keep_prim (a : Key n → Word) (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (taggedSpec n (wires ports X Z)) (LocalSig.instruments.next o b) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix a (QuantumComp₂.primBind o k)).post ρ y)) =
      ∑' b, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k b)).post
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (QuantumComp₂.primBind o fun b ↦
    QuantumComp₂.bind (realizeT v (Keyed.template ports (fun u m ↦ sg (a (u, m)) u m) (k b)))
      suffix)).post ρ y)) = _
  rw [run₂_primBind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

private theorem keep_query (a : Key n → Word) (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
    (k : Unit → QComp (taggedSpec n (wires ports X Z)) (QReg.of (wires ports X Z i × E)) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix a (QuantumComp₂.queryBind (.direct i) E e k)).post ρ y)) =
      ∑' r, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k r)).post
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments
    (QuantumComp₂.queryBind (.inl (.inl (.inl (ports i)))) E e fun r ↦
      QuantumComp₂.bind (realizeT v (Keyed.template ports (fun u m ↦ sg (a (u, m)) u m) (k r)))
        suffix)).post ρ y)) = _
  erw [run₂_queryBind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

private theorem keep_sign (a : Key n → Word) (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (taggedSpec n (wires ports X Z)) (QReg.of (U × E)) B α)
    (ρ : SubState (A × R.D)) :
    ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix a (QuantumComp₂.queryBind (.sign u m) E e k)).post ρ y)) =
      ∑' r, ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix a (k r)).post
        ((request R v sg u m E e (a (u, m))).post ρ r) y)) := by
  unfold play
  change ∑' y, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (QuantumComp₂.bind
    (realizeT v ((framed (sg (a (u, m)) u) m E e).bind fun r ↦
      Keyed.template ports (fun u m ↦ sg (a (u, m)) u m) (k r))) suffix)).post ρ y)) = _
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc, run₂_bind]
  exact Payoff.bind_sum _ _ _ (fun _ ↦ payoff_keep R J) ρ

/-- **The unprojected keyed award is the plain game**: without first-request projections and with
the final weight of `J` after the suffix, the keyed award is the average over the completions of
the keyed memo of that weight on the eager tagged play. -/
theorem keyed_award_plain (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × R.D)) :
    award ports R v sg (fun _ _ _ ↦ Set.univ)
        (fun a τ ↦ ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post τ r)))
        x t ρ =
      avg fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J}
        ((play ports R v sg suffix (memoFill t r) x).post ρ y)) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a =>
    let p := ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post ρ r))
    change p = avg fun _ : Key n → Word ↦ p
    rw [avg_const]
  | primBind A B o k ih =>
    simp only [keep_prim ports R v sg suffix J]
    rw [Cut.avg_tsum]
    exact tsum_congr fun b ↦ ih b suffix t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      simp only [keep_query ports R v sg suffix J]
      rw [Cut.avg_tsum]
      exact tsum_congr fun r ↦ ih r suffix t _
    | sign u m =>
      have next (t' : Memo (Key n)) (w : Word) (hw : ∀ r, memoFill t' r (u, m) = w) :
          (avg fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J} ((play ports R v sg suffix (memoFill t' r)
            (QuantumComp₂.queryBind (.sign u m) E e k)).post ρ y))) =
          ∑' b, award ports R v sg (fun _ _ _ ↦ Set.univ)
            (fun a τ ↦ ∑' r, wt (retain {x | x.2 ∈ J} ((R.run₂ .instruments (suffix a)).post τ r)))
            (k b) t' ((request R v sg u m E e w).post ρ b) := by
        simp only [keep_sign ports R v sg suffix J, hw]
        rw [Cut.avg_tsum]
        exact tsum_congr fun b ↦ (ih b suffix t' _).symm
      erw [award.eq_4 ports R v sg (fun _ _ _ ↦ Set.univ) _ A t ρ u m E e (fun b ↦ k b.down)]
      cases hm : t (u, m) with
      | some w => exact (next t w fun r ↦ Keyed.memoFill_hit hm r).symm
      | none =>
        rw [Keyed.miss t (u, m) hm (fun r ↦ ∑' y, wt (retain {x | x.2 ∈ J}
          ((play ports R v sg suffix r (QuantumComp₂.queryBind (.sign u m) E e k)).post ρ y)))]
        refine avg_congr fun w ↦ ?_
        rw [Parallel.Amortized.keep_univ]
        exact (next _ w fun r ↦ memoFill_update_self t (u, m) r w).symm

end keyed

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  Spec QuantumBridge
open scoped Classical Kronecker

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  {n P : ℕ} (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M) (m₀ : Fin n → M)
  (b : Multi.Adversary n P Parallel.Rpm)

/-- **The uncut contact residual is the contact weight of the linked program**: at the state
after the users' setups, without first-request projections, the keyed contact residual is the
average over the private words of all keys of the global contact weight at the end of the whole
linked program, judge included. -/
theorem contactAt_univ :
    contactAtₙ π p A w us m₀ b (contactSetₙ π p A w) (fun _ _ _ ↦ Set.univ) =
      avg fun R : Fin n → Bases ↦ contactWeightₙ π p A m₀ (programmedₙ π p A R us b) w := by
  let _ := p.params
  unfold contactAtₙ keyedResidual
  refine (keyed_award_plain id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w)
    (contactSetₙ π p A w) (userAt π p A w b) (fun _ ↦ none) (entryAt π p A w m₀)).trans ?_
  have hm (r : Key n → Word) : memoFill (fun _ ↦ none) r = r := funext fun _ ↦ rfl
  simp only [hm]
  rw [← avg_equiv (Equiv.curry (Fin n) Req Word).symm]
  refine avg_congr fun R ↦ ?_
  symm
  unfold contactWeightₙ
  rw [← SubState.matrix_prod]
  refine (Pruning.eventWeight_eq_keep ((∅ : Finset (Coord n)), m₀)
    (realizeT w (programmedₙ π p A R us b)) (contactSetₙ π p A w) _).trans ?_
  erw [factorₙ π p A w R us b]
  exact Pruning.keep_after (oracleₙ p m₀) (setupPrefix π p A w)
    (QuantumComp₂.bind (realizeT w (Keyed.template id
      (fun i m ↦ issueAt π p A w us (R i m) i m) (userAt π p A w b))) (judgeₙ π p A w))
    (contactSetₙ π p A w) _

end leanSphincs.QuantumGame.Multi.Qrpm
