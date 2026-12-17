module

public import Proof.Quantum.StaticWave.Backward

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M β H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A C : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : Output → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (book : Account R.D H) (hW : MeasurableSet W) (rules : Rules ports R v sg suffix W G book)

include hW rules in
/-- The suffix is applied to the actual chronological log. A repeated request
uses the old base; a first request projects and averages with no normalization. -/
theorem backward (x : QComp (spec (wires ports X Z)) A U F) {q s : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t q s ρ) :
    pruned ports R v sg suffix W G (logSigns logLeaf x l) t ρ ^ (2⁻¹ : ℝ) ≤
      book.bound h q s ρ := by
  induction x using IFreeM.inductionOn generalizing q s h l t with
  | pure A a =>
    obtain ⟨rfl,y⟩ := a
    exact rules.leaf (y,l) h t q s ρ hi
  | liftBind A cmd k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,cost⟩ := rules.prim o h l t q s ρ hi
      refine book.local_step (Y := LocalSig.instruments.next o) (h := h) (ρ := ρ)
        ((LocalSig.Interp.instruments o).frame R.D) cost
        (f := fun b ↦ pruned ports R v sg suffix W G (logSigns logLeaf (k (ULift.up b)) l) t
          (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) ?_
      intro b
      exact ih (ULift.up b) (hq.2 _) (hs.2 _) h l t _ (keep b)
    cases i with
    | direct i =>
      have hq' : 1 ≤ q := hq.1
      let d := R.queryStep (.inl (.inl (.inl (ports i)))) E e
      have hm : wt (d.post ρ ()) ≤ wt ρ :=
        ENNReal.ofReal_le_ofReal (d.trace_re_branch_apply_le _ ρ.posSemidef)
      obtain ⟨keep,cost⟩ := rules.oracle i E e h l t q s ρ hq' hi
      change (∑' r : Unit, pruned ports R v sg suffix W G (logSigns logLeaf (k (ULift.up r)) l)
        t (d.post ρ r)) ^ (2⁻¹ : ℝ) ≤ _
      rw [tsum_fintype, Fintype.sum_unique]
      exact (ih (ULift.up ()) (hq.2 _) (hs.2 _) h l t _ keep).trans
        (book.direct_step (B := QReg.of (wires ports X Z i × E)) hq' hm cost)
    | sign m =>
      have hs' : 1 ≤ s := hs.1
      let follow (t' : Memo) (r : Resp) := pruned ports R v sg suffix W G
        (logSigns logLeaf (k (ULift.up r)) (l ++ [(m,r)])) t'
      have pay (t' : Memo) (r : Resp) : Payoff (follow t' r) :=
        pruned_payoff ports R v sg suffix W G hW _ _
      have recStep (t' : Memo) (r : Resp) (h' : H) (τ : SubState ((U × E) × R.D))
          (hk : book.valid (A := QReg.of (U × E)) h' (l ++ [(m,r)]) t' q (s-1) τ) :
          follow t' r τ ^ (2⁻¹ : ℝ) ≤ book.bound (A := QReg.of (U × E)) h' q (s-1) τ :=
        ih (ULift.up r) (hq.2 _) (hs.2 _) h' _ t' τ hk
      have step := rules.requestStep m E e h l t q s ρ hs' hi follow pay recStep
      unfold issue at step
      erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e
        (fun b ↦ logSigns logLeaf (k b) (l ++ [(m,b.down)]))]
      cases ht : t m <;> rw [ht] at step <;> exact step

end leanSphincs.QuantumGame.StaticWave.Cut
