module

public import Proof.Quantum.StaticWave.Award

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (P : Output → SubState (U × R.D) → ℝ≥0∞) (book : Account R.D H)

/-- `Rules` with a generic terminal effect `P` in place of a suffix event. The
`prim`, `oracle` and `requestStep` fields have exactly the types of those of `Rules`. -/
structure AwardRules : Prop where
  payoff : ∀ o, Payoff (P o)
  leaf : ∀ (o : Output) h t q s (ρ : SubState (U × R.D)), book.valid h o.2 t q s ρ →
    P o ρ ^ (2⁻¹ : ℝ) ≤ book.bound h q s ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l t q s (ρ : SubState (A × R.D)),
    book.valid h l t q s ρ → let d := (LocalSig.Interp.instruments o).frame R.D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h l t q s (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤ book.bank h s ρ
  oracle : ∀ {A : QReg} (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E) h l t q s
    (ρ : SubState (A × R.D)), 1 ≤ q → book.valid h l t q s ρ →
    let σ := (R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ ()
    book.valid (A := QReg.of (wires ports X Z i × E)) h l t (q-1) s σ ∧
    book.bank (A := QReg.of (wires ports X Z i × E)) h s σ ^ (2⁻¹ : ℝ) ≤
      book.bank h s ρ ^ (2⁻¹ : ℝ) + (book.rate h s * wt ρ) ^ (2⁻¹ : ℝ)
  requestStep : IssueRule R v sg G book

/-- Reuse the interaction fields of `Rules` with a new terminal effect. -/
theorem Rules.toAward {C : QReg} {β : Type} {suffix : Output → QComp (recHwSpec X Z S M) U C β}
    [MeasurableSpace β] {W : Set β} (rules : Rules ports R v sg suffix W G book)
    (pay : ∀ o, Payoff (P o))
    (leaf : ∀ (o : Output) h t q s (ρ : SubState (U × R.D)), book.valid h o.2 t q s ρ →
      P o ρ ^ (2⁻¹ : ℝ) ≤ book.bound h q s ρ) :
    AwardRules ports R v sg G P book :=
  ⟨pay, leaf, rules.prim, rules.oracle, rules.requestStep⟩

variable {ports R v sg G P book}

/-- `backward` for `award`: the terminal effect is applied to the chronological log. -/
theorem award_backward (rules : AwardRules ports R v sg G P book)
    (x : QComp (spec (wires ports X Z)) A U F) {q s : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t q s ρ) :
    award ports R v sg G P (logSigns logLeaf x l) t ρ ^ (2⁻¹ : ℝ) ≤ book.bound h q s ρ := by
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
        (f := fun b ↦ award ports R v sg G P (logSigns logLeaf (k (ULift.up b)) l) t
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
      change (∑' r : Unit, award ports R v sg G P (logSigns logLeaf (k (ULift.up r)) l)
        t (d.post ρ r)) ^ (2⁻¹ : ℝ) ≤ _
      rw [tsum_fintype, Fintype.sum_unique]
      exact (ih (ULift.up ()) (hq.2 _) (hs.2 _) h l t _ keep).trans
        (book.direct_step (B := QReg.of (wires ports X Z i × E)) hq' hm cost)
    | sign m =>
      have hs' : 1 ≤ s := hs.1
      let follow (t' : Memo) (r : Resp) := award ports R v sg G P
        (logSigns logLeaf (k (ULift.up r)) (l ++ [(m,r)])) t'
      have pay (t' : Memo) (r : Resp) : Payoff (follow t' r) :=
        award_payoff ports R v sg G P rules.payoff _ _
      have recStep (t' : Memo) (r : Resp) (h' : H) (τ : SubState ((U × E) × R.D))
          (hk : book.valid (A := QReg.of (U × E)) h' (l ++ [(m,r)]) t' q (s-1) τ) :
          follow t' r τ ^ (2⁻¹ : ℝ) ≤ book.bound (A := QReg.of (U × E)) h' q (s-1) τ :=
        ih (ULift.up r) (hq.2 _) (hs.2 _) h' _ t' τ hk
      have step := rules.requestStep m E e h l t q s ρ hs' hi follow pay recStep
      unfold issue at step
      erw [award.eq_4 ports R v sg G P A t ρ m E e
        (fun b ↦ logSigns logLeaf (k b) (l ++ [(m,b.down)]))]
      cases ht : t m <;> rw [ht] at step <;> exact step

/-- Squared form of `award_backward`: a table account whose initial bound is at most
`c * √wt` gives a terminal effect of at most `c² * wt`. -/
theorem table_bound (rules : AwardRules ports R v sg G P book)
    (x : QComp (spec (wires ports X Z)) A U F) {q s : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t q s ρ)
    {c : ℝ≥0∞} (hc : book.bound h q s ρ ≤ c * wt ρ ^ (2⁻¹ : ℝ)) :
    award ports R v sg G P (logSigns logLeaf x l) t ρ ≤ c ^ 2 * wt ρ := by
  have hb := ((award_backward rules x hq hs h l t ρ hi).trans hc)
  rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_two] at hb
  exact hb

end leanSphincs.QuantumGame.StaticWave.Cut
