module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.StaticWave.Award
public import Proof.Quantum.Multi.Memo

@[expose] public section

/-!
# Keyed awards of a tagged scalar expansion

A tagged adversary on `taggedSpec n (wires ports X Z)` is compiled onto a template machine: each
direct call becomes the corresponding sponge port, each signing request `(u, m)` the framed
signing block of user `u` at message `m`, with the private word of the key `(u, m)`.

* `template`, `cost_template`: the compilation and its charge, `d q + c s` for direct charge `d`
  and signing-block charge `c`, whatever the users.
* `play`: the eager game at a complete table `Key n → Word`, followed by a suffix.
* `pruned`, `award`: the lazy games with a keyed memo. Only the first request of a key projects,
  by `G A k w`; a repeated request (also after a failed scan) runs the actual signer again on
  the post-state with the recorded word. `award` ends with an arbitrary terminal effect.
* `play_award`: the uniform average of the eager play is the unprojected award of the actual
  output effect; `pruned_award`: the pruned game is the projected award of that effect.
-/

namespace leanSphincs.QuantumGame.Multi.Keyed

open IPFunctor MeasureTheory Private StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Stopped (Answer framed wires cost_framed)
open StaticWave.Cut (retain Payoff)
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)

/-- The tagged expansion on the template machine. User `u` answers with `sg u`. -/
noncomputable def template (sg : Fin n → Answer (tmplSpec X Z S D M good)) :
    {A : QReg} → IFreeM (SignTree (taggedSpec n (wires ports X Z))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (tmplSpec X Z S D M good)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ template sg (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inl (.inl (.inl (ports i)))) E e) fun r ↦ template sg (k r)
  | _, .liftBind (.query (.sign u m) E e) k =>
    QuantumComp₂.bind (framed (sg u) m E e) fun r ↦ template sg (k (ULift.up r))

section cost

variable (sg : Fin n → Answer (tmplSpec X Z S D M good)) (v : (s : S) → D s)
  (κ : (recHwSpec X Z S M).Port → ℕ)

/-- **The charge of the tagged expansion.** Direct calls cost at most `d`, every signing block of
every user at most `c`: the total is `d q + c s` for `q` direct calls and `s` signing requests. -/
theorem cost_template {d c q s : ℕ}
    (hd : ∀ i, κ (.inl (.inl (.inl (ports i)))) ≤ d)
    (hc : ∀ u m B, IFreeM.IsChargeBound (realizeT v (sg u m B)) (portCharge κ) c)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : IFreeM.IsChargeBound x (Multi.charge Multi.signing) s) :
    IFreeM.IsChargeBound (realizeT v (template ports sg x)) (portCharge κ) (d*q + c*s) := by
  induction x using QuantumComp₂.inductionOn generalizing q s with
  | pure => trivial
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun b ↦
      ih b.down (hq.2 b) (hs.2 b)⟩
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq hs
    cases i with
    | direct i =>
      have h1 : 1 ≤ q := hq.1
      have h2 := hd i
      have eq : d * q = d * (q - 1) + d := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h2.trans (by omega), fun b ↦ ?_⟩
      refine (ih b.down (hq.2 b) (hs.2 b)).mono ?_
      change d * (q - 1) + c * s ≤ d * q + c * s - κ (.inl (.inl (.inl (ports i))))
      omega
    | sign u m =>
      change IFreeM.IsChargeBound (realizeT v ((framed (sg u) m E e).bind fun r ↦
        template ports sg (k r))) _ _
      erw [realizeT_bind₂]
      have h1 : 1 ≤ s := hs.1
      have eq : c * s = c * (s - 1) + c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₂ := d * q + c * (s - 1))
        (cost_framed (sg u) v κ E e (hc u m A)) fun r ↦ ?_) (by omega)
      exact ih r (hq.2 (ULift.up r)) (hs.2 (ULift.up r))

end cost

variable (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)

/-- The eager game at a complete table of private words. -/
noncomputable def play (a : Key n → Word) (x : QComp (taggedSpec n (wires ports X Z)) A B α) :=
  R.run₂ .instruments
    (QuantumComp₂.bind (realizeT v (template ports (fun u m ↦ sg (a (u, m)) u m) x)) suffix)

/-- The signing block of user `u` at message `m` with private word `w`, framed beside the
workspace. -/
noncomputable def request (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word) :=
  R.run₂ .instruments (realizeT v (framed (sg w u) m E e))

variable [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Key n → Word → Set (A × R.D))

/-- Only the first request of a key makes a projection. All requests, including repeats and
failed scans, run the entire actual signer on the post-state. -/
noncomputable def pruned : {A : QReg} → IFreeM (SignTree (taggedSpec n (wires ports X Z)))
    (QuantumComp₂.Leaf B α) A → Memo (Key n) → SubState (A × R.D) → ℝ≥0∞
  | _, .pure ⟨rfl, a⟩, _, ρ => (R.run₂ .instruments (suffix a)).outcomeMeasure ρ W
  | _, .liftBind (.prim o) k, t, ρ => ∑' b, pruned (k (ULift.up b)) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | _, .liftBind (.query (.direct i) E e) k, t, ρ => ∑' r, pruned (k (ULift.up r)) t
      ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)
  | A, .liftBind (.query (.sign u m) E e) k, t, ρ =>
    match t (u, m) with
    | some w => ∑' r, pruned (k (ULift.up r)) t ((request R v sg u m E e w).post ρ r)
    | none => avg fun w ↦ ∑' r, pruned (k (ULift.up r)) (Function.update t (u, m) (some w))
        ((request R v sg u m E e w).post (retain (G A (u, m) w) ρ) r)

variable (F : α → SubState (B × R.D) → ℝ≥0∞)

/-- As `pruned`, with an arbitrary terminal effect on the classical output and the terminal
state. -/
noncomputable def award : {A : QReg} → IFreeM (SignTree (taggedSpec n (wires ports X Z)))
    (QuantumComp₂.Leaf B α) A → Memo (Key n) → SubState (A × R.D) → ℝ≥0∞
  | _, .pure ⟨rfl, a⟩, _, ρ => F a ρ
  | _, .liftBind (.prim o) k, t, ρ => ∑' b, award (k (ULift.up b)) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | _, .liftBind (.query (.direct i) E e) k, t, ρ => ∑' r, award (k (ULift.up r)) t
      ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)
  | A, .liftBind (.query (.sign u m) E e) k, t, ρ =>
    match t (u, m) with
    | some w => ∑' r, award (k (ULift.up r)) t ((request R v sg u m E e w).post ρ r)
    | none => avg fun w ↦ ∑' r, award (k (ULift.up r)) (Function.update t (u, m) (some w))
        ((request R v sg u m E e w).post (retain (G A (u, m) w) ρ) r)

theorem award_payoff (h : ∀ a, Payoff (F a)) (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Memo (Key n)) : Payoff (award ports R v sg G F x t) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact h a
  | primBind A B o k ih =>
    exact Payoff.instrument ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ award ports R v sg G F (k b) t) (fun b ↦ ih b F h t)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact Payoff.instrument (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ award ports R v sg G F (k r) t) (fun r ↦ ih r F h t)
    | sign u m =>
      have hh (w : Word) (t' : Memo (Key n)) := Payoff.instrument (request R v sg u m E e w)
        (fun r ↦ award ports R v sg G F (k r) t') (fun r ↦ ih r F h t')
      cases ht : t (u, m) with
      | some w =>
        convert hh w t using 1
        funext ρ
        erw [award.eq_4 ports R v sg G F A t ρ u m E e (fun b ↦ k b.down), ht]
        rfl
      | none =>
        have hp := Payoff.average fun w ↦
          (hh w (Function.update t (u, m) (some w))).restrict (G A (u, m) w)
        convert hp using 1
        funext ρ
        erw [award.eq_4 ports R v sg G F A t ρ u m E e (fun b ↦ k b.down), ht]
        rfl

/-- Removing whole classical branches of the private words is monotone for every nonnegative
terminal effect. -/
theorem award_thin (ok : Key n → Word → Prop) (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Memo (Key n)) (ρ : SubState (A × R.D)) (h : ∀ a, Payoff (F a)) :
    award ports R v sg (fun A k w ↦ {a | ok k w ∧ a ∈ G A k w}) F x t ρ ≤
      award ports R v sg G F x t ρ := by
  let G' := fun A k w ↦ {a | ok k w ∧ a ∈ G A k w}
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact le_rfl
  | primBind A B o k ih => exact tsum_le_tsum fun b ↦ ih b F t _ h
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact tsum_le_tsum fun r ↦ ih r F t _ h
    | sign u m =>
      erw [award.eq_4 ports R v sg G' F A t ρ u m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G F A t ρ u m E e (fun b ↦ k b.down)]
      cases t (u, m) with
      | some w => exact tsum_le_tsum fun r ↦ ih r F t _ h
      | none =>
        refine avg_mono fun w ↦ ?_
        by_cases hw : ok (u, m) w
        · rw [show G' A (u, m) w = G A (u, m) w from Set.ext fun _ ↦ and_iff_right hw]
          exact tsum_le_tsum fun r ↦ ih r F _ _ h
        · have hp := Payoff.instrument (request R v sg u m E e w)
            (fun r ↦ award ports R v sg G' F (k r) (Function.update t (u, m) (some w)))
            (fun r ↦ award_payoff ports R v sg G' F h (k r) _)
          refine (hp.le _).trans ?_
          rw [Cut.wt_retain, show G' A (u, m) w = ∅ from Set.ext fun _ ↦ by simp [G', hw]]
          simp [diagMass]

section effect

/-- The actual output effect: the suffix run on the terminal state, at the winning outcomes. -/
noncomputable def effect (a : α) (τ : SubState (B × R.D)) : ℝ≥0∞ :=
  (R.run₂ .instruments (suffix a)).outcomeMeasure τ W

/-- The pruned game is the award of the actual output effect. -/
theorem pruned_award (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G x t ρ = award ports R v sg G (effect R suffix W) x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => rfl
  | primBind A B o k ih => exact tsum_congr fun b ↦ ih b _ t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact tsum_congr fun r ↦ ih r _ t _
    | sign u m =>
      erw [pruned.eq_4 ports R v sg suffix W G A t ρ u m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G (effect R suffix W) A t ρ u m E e (fun b ↦ k b.down)]
      cases t (u, m) with
      | some w => exact tsum_congr fun r ↦ ih r _ t _
      | none => exact avg_congr fun w ↦ tsum_congr fun r ↦ ih r _ _ _

end effect

section eager

variable (hW : MeasurableSet W) (a : Key n → Word)
include hW

theorem play_prim (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (taggedSpec n (wires ports X Z)) (LocalSig.instruments.next o b) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.primBind o k)).outcomeMeasure ρ W =
      ∑' b, (play ports R v sg suffix a (k b)).outcomeMeasure
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.primBind o fun b ↦
    QuantumComp₂.bind (realizeT v (template ports (fun u m ↦ sg (a (u, m)) u m) (k b)))
      suffix)).outcomeMeasure ρ W = _
  rw [run₂_primBind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hW]

theorem play_query (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
    (k : Unit → QComp (taggedSpec n (wires ports X Z)) (QReg.of (wires ports X Z i × E)) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.queryBind (.direct i) E e k)).outcomeMeasure ρ W =
      ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.queryBind (.inl (.inl (.inl (ports i)))) E e fun r ↦
    QuantumComp₂.bind (realizeT v (template ports (fun u m ↦ sg (a (u, m)) u m) (k r)))
      suffix)).outcomeMeasure ρ W = _
  erw [run₂_queryBind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hW]
  rfl

theorem play_sign (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (taggedSpec n (wires ports X Z)) (QReg.of (U × E)) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.queryBind (.sign u m) E e k)).outcomeMeasure ρ W =
      ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
        ((request R v sg u m E e (a (u, m))).post ρ r) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.bind (realizeT v ((framed (sg (a (u, m)) u) m E e).bind
    fun r ↦ template ports (fun u m ↦ sg (a (u, m)) u m) (k r))) suffix)).outcomeMeasure ρ W = _
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc, run₂_bind, DSubInstrument.outcomeMeasure_bind,
    Measure.sum_apply _ hW]
  rfl

end eager

end leanSphincs.QuantumGame.Multi.Keyed
