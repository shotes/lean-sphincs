module

public import Proof.Quantum.Multi.Award
public import Proof.Quantum.Multi.Backward
public import Proof.Quantum.Multi.Serial
public import Proof.Quantum.Parallel.Backward
public import Proof.Qrom.Multi.Regroup

@[expose] public section

/-!
# The pruned value of a serial expansion, on the multi-user source tree

The keyed pruned game (`Keyed.pruned`) of the serial expansion of a multi-user parallel adversary
is a valuation of the **source** tree, whose classical context is the chronological signing log
and the keyed memo (`Ctx n`). The source keeps the original unlogged leaves `Forgery n`; the log
grows as signing occurs and is attached at the leaf.

* `value`: the pruned game of `logSigns logLeafₙ (expand x) l` at memo `t`.
* `layerOf`: a whole direct layer as one state map, the post-state of its scalar calls
  (`Cut.flow` of `Parallel.callMacro`); `hwLayer m₀` on the hardwired runtime.
* `keyedIss`: one request is `keyedIssue` of the actual signer at the key `(u, m)`, with the
  openings `G A (u, m)`; the log is extended by `(u, m, r)` on every path.
* `value_unfolds`: **the one-step equations** (`Unfolds`) of `value`, with the exact `Payoff`.
* `value_regroupT`: the moves inserted by `regroupT` cancel in the value, so the regrouped
  adversary has the same pruned value (`pruned_serial_regroup`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid StaticWave Private
open Stopped (Answer wires)
open StaticWave.Cut (retain Payoff flow directOf Weight)
open scoped ENNReal

/-- The classical context of the source valuation: the chronological signing log and the memo of
private words. -/
abbrev Ctx (n : ℕ) := Log n × Keyed.Memo (Keyed.Key n)

/-- Attach the signing log to a forgery leaf, as `Multi.logged` does. -/
def logLeafₙ {n : ℕ} :
    ∀ u, QuantumComp₂.Leaf U (Forgery n) u → Log n → QuantumComp₂.Leaf U (Output n) u :=
  fun _ l log ↦ ⟨l.1, (l.2, log)⟩

theorem logged_eq {n : ℕ} {J : Type} {T : J → QReg} (x : QComp (taggedSpec n T) U U (Forgery n)) :
    logged x = logSigns logLeafₙ x [] :=
  rfl

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {C : QReg} {β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : Output n → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))

/-! ## The valuation, the layer map and the request -/

/-- **The source valuation**: the keyed pruned game of the serial expansion, after the log `c.1`
and at the memo `c.2`. -/
noncomputable def value (P : ℕ) {A : QReg}
    (x : SourceTree n (Parallel.reg P (wires ports X Z)) (QuantumComp₂.Leaf U (Forgery n)) A)
    (c : Ctx n) (ρ : SubState (A × R.D)) : ℝ≥0∞ :=
  Keyed.pruned ports R v sg suffix W G (logSigns logLeafₙ (expand x) c.1) c.2 ρ

/-- A whole direct layer: the post-state of its `P` scalar calls against the direct steps. -/
noncomputable def layerOf (P : ℕ) : LayerMap (Parallel.reg P (wires ports X Z)) R.D :=
  fun b E e ρ ↦ flow ports R (Parallel.callMacro b E e) ρ ()

/-- **The one-request operator**: the memoized actual signer of the key `(u, m)` with openings
`G A (u, m)`; the response is appended to the log on every path. -/
noncomputable def keyedIss : IssueMap n R.D (Ctx n) :=
  fun {A} u m E e c ρ f ↦
    keyedIssue (Keyed.request R v sg u m E e) (G A (u, m)) (u, m) c.2 ρ
      fun t' r τ ↦ f (c.1 ++ [(u, m, r)], t') r τ

/-! ## Payoff -/

variable {W} in
/-- The keyed pruned game is a payoff of the state. -/
theorem keyed_payoff (hW : MeasurableSet W) {A : QReg}
    (x : QComp (taggedSpec n (wires ports X Z)) A U (Output n)) (t : Keyed.Memo (Keyed.Key n)) :
    Payoff (Keyed.pruned ports R v sg suffix W G x t) := by
  have h := Keyed.award_payoff ports R v sg G (Keyed.effect R suffix W)
    (fun a ↦ Payoff.outcome (R.run₂ .instruments (suffix a)) hW) x t
  convert h using 1
  exact funext fun ρ ↦ Keyed.pruned_award ports R v sg suffix W G x t ρ

/-! ## Programs on the direct interface -/

theorem run₂_pure_matrix {A : QReg} (ρ : SubState (A × R.D)) :
    (((directOf ports R).run₂ .instruments
      (QuantumComp₂.pure () : QComp (directSpec (wires ports X Z)) A A Unit)).post ρ ()).matrix =
      ρ.matrix := by
  erw [run₂_pure, DSubInstrument.matrix_post]
  erw [SubInstrument.branch_pure_self]
  rfl

variable {W} in
/-- **The keyed pruned game through an embedded direct program**: the same log and memo, the
continuation at the post-state of the program. -/
theorem pruned_embed_bind (hW : MeasurableSet W) {A B : QReg}
    (y : QComp (directSpec (wires ports X Z)) A B Unit)
    (g : Unit → QComp (taggedSpec n (wires ports X Z)) B U (Forgery n)) (l : Log n)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G
        (logSigns logLeafₙ (QuantumComp₂.bind (embed (n := n) y) g) l) t ρ =
      Keyed.pruned ports R v sg suffix W G (logSigns logLeafₙ (g ()) l) t
        (((directOf ports R).run₂ .instruments y).post ρ ()) := by
  have pay := keyed_payoff ports R v sg suffix G hW (logSigns logLeafₙ (g ()) l) t
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    exact congrArg _ (SubState.ext (run₂_pure_matrix ports R ρ).symm)
  | primBind A B o k ih =>
    change (∑' b, Keyed.pruned ports R v sg suffix W G
      (logSigns logLeafₙ (QuantumComp₂.bind (embed (n := n) (k b)) g) l) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) = _
    refine (tsum_congr fun b ↦ ih b g _ pay).trans ?_
    refine (pay.weight.bind ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ (directOf ports R).run₂ .instruments (k b)) () ρ).symm.trans ?_
    refine congrArg _ (SubState.ext ?_)
    rw [run₂_primBind]
    rfl
  | queryBind A B i E e k ih =>
    change (∑' r, Keyed.pruned ports R v sg suffix W G
      (logSigns logLeafₙ (QuantumComp₂.bind (embed (n := n) (k r)) g) l) t
      ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)) = _
    refine (tsum_congr fun r ↦ ih r g _ pay).trans ?_
    refine (pay.weight.bind (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
      (fun r ↦ (directOf ports R).run₂ .instruments (k r)) () ρ).symm.trans ?_
    refine congrArg _ (SubState.ext ?_)
    rw [run₂_queryBind]
    rfl

/-- A layer is the post-state of its framed serial block against the direct steps. -/
theorem layerOf_eq {P : ℕ} {A : QReg} (b : Fin P → I) (E : QReg)
    (e : A ≃ Parallel.reg P (wires ports X Z) b × E) (ρ : SubState (A × R.D)) :
    layerOf ports R P b E e ρ =
      ((directOf ports R).run₂ .instruments
        (frameBlock (Parallel.serialPrefix (wires ports X Z) b P le_rfl) E e)).post ρ () := by
  unfold layerOf flow
  rw [Parallel.callMacro_eq, QuantumGame.run₂_embed]
  rfl

/-! ## The one-step equations -/

variable {W} in
/-- **The one-step equations of the source valuation**, with its exact payoff. -/
theorem value_unfolds (hW : MeasurableSet W) (P : ℕ) :
    Unfolds (value ports R v sg suffix W G P) (layerOf ports R P) (keyedIss R v sg G) where
  prim o k c ρ := rfl
  direct b E e k c ρ := by
    have hx := expand_queryBind_direct (n := n) (P := P) (R := wires ports X Z) b E e
      (fun r ↦ k (ULift.up r))
    change Keyed.pruned ports R v sg suffix W G (logSigns logLeafₙ (expand
      (QuantumComp₂.queryBind (spec := spec n P (wires ports X Z)) (.direct b) E e
        fun r ↦ k (ULift.up r))) c.1) c.2 ρ = _
    rw [hx, layerOf_eq]
    exact pruned_embed_bind ports R v sg suffix G hW _ (fun _ ↦ expand (k (ULift.up ()))) c.1 c.2 ρ
  sign u m E e k c ρ := by
    unfold value keyedIss keyedIssue
    erw [Keyed.pruned.eq_4 ports R v sg suffix W G _ c.2 ρ u m E e
      (fun r ↦ logSigns logLeafₙ (expand (k r)) (c.1 ++ [(u, m, r.down)]))]
    cases c.2 (u, m) <;> rfl
  payoff x c := keyed_payoff ports R v sg suffix G hW _ c.2

/-! ## Regrouping -/

section regroup

open Qrom.Parallel (move)

variable {W} (hW : MeasurableSet W) {P : ℕ}
include hW

/-- A move and its inverse leave the value unchanged. -/
theorem value_move {A B : QReg} (a : A ≃ B)
    (y : SourceTree n (Parallel.reg P (wires ports X Z)) (QuantumComp₂.Leaf U (Forgery n)) A)
    (c : Ctx n) (σ : SubState (A × R.D)) :
    value ports R v sg suffix W G P (move a (move a.symm y)) c σ =
      value ports R v sg suffix W G P y c σ := by
  have pay := (value_unfolds ports R v sg suffix G hW P).payoff y c
  have hb := Cut.Payoff.bind_sum ((SubInstrument.relabel a).frame R.D)
    (fun _ ↦ (SubInstrument.relabel a.symm).frame R.D) (fun _ ↦ value ports R v sg suffix W G P y c)
    (fun _ ↦ pay) σ
  have he : (a.prodCongr (Equiv.refl R.D)).trans (a.symm.prodCongr (Equiv.refl R.D)) =
      Equiv.refl _ := Equiv.ext fun _ ↦ by simp
  have hp : DSubInstrument.bind ((SubInstrument.relabel a).frame R.D)
      (fun _ ↦ (SubInstrument.relabel a.symm).frame R.D) = SubInstrument.pure () := by
    change SubInstrument.bind _ _ = _
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel,
      SubInstrument.relabel_bind_relabel, he, SubInstrument.relabel_refl]
  rw [hp, tsum_fintype, Fintype.sum_unique] at hb
  refine hb.symm.trans (congrArg _ (SubState.ext ?_))
  erw [DSubInstrument.matrix_post, SubInstrument.branch_pure_self]
  rfl

end regroup
/-! ## The serial adversary -/

/-- The keyed pruned game of the logged serial expansion is the source valuation at the empty
log. -/
theorem pruned_serial {P : ℕ} (b : Adversary n P (wires ports X Z)) (pk : Fin n → PK)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (U × R.D)) :
    Keyed.pruned ports R v sg suffix W G (logged (serial P b pk)) t ρ =
      value ports R v sg suffix W G P (b pk) ([], t) ρ :=
  rfl

section hport

variable {W} (hW : MeasurableSet W) {P : ℕ} (R : QuantumRuntime (recHwSpec X Z S M))
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : Output n → QComp (recHwSpec X Z S M) U C β)
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))
include hW

/-- **The regrouping moves cancel in the value.** -/
theorem value_regroupT {A : QReg} (x : QComp (wspec n X Z P) A U (Forgery n)) (c : Ctx n)
    (ρ : SubState (A × R.D)) :
    value (fun _ : Unit ↦ .h) R v sg suffix W G P (regroupT x) c ρ =
      value (fun _ : Unit ↦ .h) R v sg suffix W G P x c ρ := by
  have hv := value_unfolds (fun _ : Unit ↦ .h) R v sg suffix G hW P
  induction x using IFreeM.inductionOn generalizing c with
  | pure A a => rfl
  | liftBind A cmd k ih =>
    rcases cmd with ⟨o⟩ | ⟨i, E, e⟩
    · exact tsum_congr fun b ↦ ih (ULift.up b) c _
    cases i with
    | direct i =>
      exact (hv.direct i E e _ c ρ).trans ((value_move _ R v sg suffix G hW _ _ c _).trans
        ((ih (ULift.up ()) c _).trans (hv.direct i E e k c ρ).symm))
    | sign u m =>
      exact (hv.sign u m E e _ c ρ).trans ((congrArg (keyedIss R v sg G u m E e c ρ)
        (funext fun c' ↦ funext fun r ↦ funext fun τ ↦ ih (ULift.up r) c' τ)).trans
        (hv.sign u m E e k c ρ).symm)

/-- **The regrouped serial adversary has the pruned value of the source adversary.** -/
theorem pruned_serial_regroup (b : Adversary n P (Parallel.wiresOf Z X)) (pk : Fin n → PK)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (U × R.D)) :
    Keyed.pruned (fun _ : Unit ↦ .h) R v sg suffix W G (logged (serial P (regroup b) pk)) t ρ =
      value (fun _ : Unit ↦ .h) R v sg suffix W G P (b pk) ([], t) ρ :=
  value_regroupT v hW R sg suffix G (b pk) ([], t) ρ

end hport

end leanSphincs.QuantumGame.Multi.Shared
