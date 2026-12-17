module

public import Proof.Qrpm.Multi.Macro
public import Proof.Qrpm.Parallel.Block
public import Proof.Qrom.Multi.Valuation

@[expose] public section

/-!
# The six-sublayer layer map of the tagged simulated serial adversary

The metered backward induction runs on the **source** tree of a multi-user parallel adversary: a
direct layer is one state map, a signing request of user `u` one keyed request. Here the valuation
is the keyed pruned game of the tagged simulated serial expansion (`value`), the layer map is the
post-state of the whole compiled layer (`layerOf`, the scalar `Cut.flow` of `Cut.compiledMacro`),
and the request is the memoized actual signer of the key `(u, m)` (`Shared.keyedIss`).

* `pruned_signFree_bind`: the keyed pruned game passes through a prefix without signing request
  at the post-state of the prefix against the direct steps, whatever the tagged signers.
* `value_unfolds`: **the one-step equations** (`Unfolds`) of `value`: local operations are summed,
  a direct layer is `layerOf`, a request is the keyed request; the signers inside a layer are
  never called.
* `layerOf_runtimeR`, `layerOf_runtime1R`: the layer map is the framed post-state of the six
  synchronized sublayers `Schedule.layerBlock` against `mixR` / `mix1R`.
* `layerOf_bound`: for any per-sublayer rule (`LayerRule`) of the grouped runtime with grade
  increments `P`, one layer increases the root of the potential by at most `6 √(r wt)`, from a
  state of grade `k` with `k + 6 P ≤ C`; the weight does not grow (`wt_layerOf`).
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Private
open Stopped (Answer wires)
open StaticWave.Cut (Payoff flow directOf wt_flow wt)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel.Qrpm.Round (mixR mix1R mixSpec)
open leanSphincs.QuantumGame.Parallel.Qrpm.Schedule (layerBlock layerBlock_charge)
open leanSphincs.QuantumGame.Parallel (reg)
open Shared (Ctx logLeafₙ keyedIss keyed_payoff)

/-! ## The keyed pruned game through a signing-free prefix -/

section signFree

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {C : QReg} {β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : Output n → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] {W : Set β} (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))

/-- **The keyed pruned game through a prefix without signing request**: the same log and memo,
the continuation at the post-state of the prefix against the direct steps, for every vector of
tagged signers. -/
theorem pruned_signFree_bind (hW : MeasurableSet W) (sgn : Fin n → Req → Resp) {A B : QReg}
    (y : QComp (taggedSpec n (wires ports X Z)) A B Unit)
    (hy : IFreeM.IsChargeBound y (charge signing) 0)
    (g : Unit → QComp (taggedSpec n (wires ports X Z)) B U (Forgery n)) (l : Log n)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G (logSigns logLeafₙ (QuantumComp₂.bind y g) l) t ρ =
      Keyed.pruned ports R v sg suffix W G (logSigns logLeafₙ (g ()) l) t
        (((runtimeOf (directOf ports R) sgn).run₂ .instruments y).post ρ ()) := by
  have pay := keyed_payoff ports R v sg suffix G hW (logSigns logLeafₙ (g ()) l) t
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    refine congrArg _ (SubState.ext ?_)
    erw [run₂_pure, DSubInstrument.matrix_post, SubInstrument.branch_pure_self]
    rfl
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    change (∑' b, Keyed.pruned ports R v sg suffix W G
      (logSigns logLeafₙ (QuantumComp₂.bind (k b) g) l) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) = _
    refine (tsum_congr fun b ↦ ih b (hy.2 (ULift.up b)) g _ pay).trans ?_
    refine (pay.weight.bind ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ (runtimeOf (directOf ports R) sgn).run₂ .instruments (k b)) () ρ).symm.trans ?_
    refine congrArg _ (SubState.ext ?_)
    rw [run₂_primBind]
    rfl
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases i with
    | sign u m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i =>
      change (∑' r, Keyed.pruned ports R v sg suffix W G
        (logSigns logLeafₙ (QuantumComp₂.bind (k r) g) l) t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)) = _
      refine (tsum_congr fun r ↦ ih r (hy.2 (ULift.up r)) g _ pay).trans ?_
      refine (pay.weight.bind (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ (runtimeOf (directOf ports R) sgn).run₂ .instruments (k r)) () ρ).symm.trans ?_
      refine congrArg _ (SubState.ext ?_)
      rw [run₂_queryBind]
      rfl

end signFree

/-! ## The valuation of the source tree -/

section value

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} {D : S → Type} {M : Type} {C : QReg} {β : Type}
  {good : LazyProg X Z S D → Prop} {n : ℕ}
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (suffix : Output n → QComp (recHwSpec X Z S M) U C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))

/-- **The source valuation**: the keyed pruned game of the tagged simulated serial expansion,
after the log `c.1` and at the memo `c.2`. -/
noncomputable def value (π : Equiv.Perm (X × Z)) (P : ℕ) {A : QReg}
    (x : SourceTree n (reg P (rpmReg (X × Z))) (QuantumComp₂.Leaf U (Forgery n)) A)
    (c : Ctx n) (ρ : SubState (A × R.D)) : ℝ≥0∞ :=
  Keyed.pruned id R v sg suffix W G
    (logSigns logLeafₙ (Compile.translate (simCompiler π) (expand x)) c.1) c.2 ρ

/-- **The layer map**: the post-state of a whole direct layer, the `P` lanes each run as the
six-call simulation against the direct steps. -/
noncomputable def layerOf (π : Equiv.Perm (X × Z)) (P : ℕ) :
    LayerMap (reg P (rpmReg (X × Z))) R.D :=
  fun b E e ρ ↦ flow id R (StaticWave.Cut.compiledMacro id (simCompiler π) b E e) ρ ()

/-- The layer map is the post-state of the tagged lane-major layer, at every vector of signers. -/
theorem layerOf_eq (π : Equiv.Perm (X × Z)) {P : ℕ} (sgn : Fin n → Req → Resp) {A : QReg}
    (b : Fin P → Bool) (E : QReg) (e : A ≃ reg P (rpmReg (X × Z)) b × E)
    (ρ : SubState (A × R.D)) :
    layerOf R π P b E e ρ =
      ((runtimeOf (directOf id R) sgn).run₂ .instruments (simMacro π b E e)).post ρ () :=
  (congrArg (fun V ↦ DSubInstrument.post V ρ ())
    (run₂_compiledMacro (simCompiler π) (directOf id R) sgn (fun _ ↦ none) b E e)).symm

theorem wt_layerOf (π : Equiv.Perm (X × Z)) {P : ℕ} {A : QReg} (b : Fin P → Bool) (E : QReg)
    (e : A ≃ reg P (rpmReg (X × Z)) b × E) (ρ : SubState (A × R.D)) :
    wt (layerOf R π P b E e ρ) ≤ wt ρ :=
  wt_flow id R _ ρ ()

variable {W} in
/-- **The one-step equations of the source valuation**, with its exact payoff. -/
theorem value_unfolds (hW : MeasurableSet W) (π : Equiv.Perm (X × Z)) (P : ℕ) :
    Unfolds (value R v sg suffix W G π P) (layerOf R π P) (keyedIss R v sg G) where
  prim o k c ρ := rfl
  direct b E e k c ρ := by
    have hx := translate_expand_direct (n := n) (simCompiler π) b E e fun r ↦ k (ULift.up r)
    refine (congrArg (fun y ↦ Keyed.pruned id R v sg suffix W G (logSigns logLeafₙ y c.1) c.2 ρ)
      hx).trans ?_
    rw [layerOf_eq R π (fun _ _ ↦ none)]
    exact pruned_signFree_bind id R v sg suffix G hW (fun _ _ ↦ none) _
      (compiledMacro_charge_signing _ b E e) _ c.1 c.2 ρ
  sign u m E e k c ρ := by
    unfold value keyedIss Multi.keyedIssue
    erw [Keyed.pruned.eq_4 id R v sg suffix W G _ c.2 ρ u m E e
      (fun r ↦ logSigns logLeafₙ (Compile.translate (simCompiler π) (expand (k r)))
        (c.1 ++ [(u, m, r.down)]))]
    cases c.2 (u, m) <;> rfl
  payoff x c := keyed_payoff id R v sg suffix G hW _ c.2

end value

/-! ## The layer map and the six sublayers -/

section grouped

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] [Nonempty X] [Nonempty Z] {S M : Type} [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {P : ℕ}

/-- **Runtime 2**: the layer map is the framed post-state of the six synchronized sublayers. -/
theorem layerOf_runtimeR (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) {A : QReg}
    (b : Fin P → Bool) (E : QReg) (e : A ≃ reg P (rpmReg (X × Z)) b × E)
    (ρ : SubState (A × QReg.of (HwReg X Z (Finset S × M)))) :
    layerOf (runtimeR m₀) π P b E e ρ =
      ((mixR X Z P m₀).run₂ .instruments (layerBlock S M π b E e)).post ρ () :=
  flow_simMacro m₀ π b E e ρ

/-- **Runtime 1**, at every hardwired table. -/
theorem layerOf_runtime1R (L : Hw X Z) (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) {A : QReg}
    (b : Fin P → Bool) (E : QReg) (e : A ≃ reg P (rpmReg (X × Z)) b × E)
    (ρ : SubState (A × QReg.of (HwReg X Z (Finset S × M)))) :
    layerOf (runtime1R X Z L m₀) π P b E e ρ =
      ((mix1R X Z P L m₀).run₂ .instruments (layerBlock S M π b E e)).post ρ () :=
  congrArg (fun V ↦ DSubInstrument.post V ρ ())
    (Parallel.Qrpm.Macro.run₂_compiledMacro_runtime1R L m₀ (fun _ ↦ none) π b E e)

/-- **One layer of the source tree** increases the root of the potential by at most six
sublayer increments, for any rule of the grouped runtime with grade increments `P`. -/
theorem layerOf_bound (m₀ : Finset S × M) (π : Equiv.Perm (X × Z))
    {B : Matrix (mixR X Z P m₀).D (mixR X Z P m₀).D ℂ} {g : (mixR X Z P m₀).D → ℕ}
    {disabled : (mixSpec X Z S M P).Port → ℕ} {C : ℕ} {r : ℝ≥0∞}
    (hs : Parallel.Qrpm.LayerRule (mixR X Z P m₀) B g disabled P C r)
    (hd : ∀ c, disabled (.inr c) = 0) {A : QReg} (b : Fin P → Bool) (E : QReg)
    (e : A ≃ reg P (rpmReg (X × Z)) b × E) (ρ : SubState (A × QReg.of (HwReg X Z (Finset S × M))))
    {k : ℕ} (hn : k + 6 * P ≤ C) (hg : QuerySupportedOn (fun a ↦ g a.2) (Set.Iic k) ρ.matrix) :
    potential B (layerOf (runtimeR m₀) π P b E e ρ).matrix ^ (2⁻¹ : ℝ) ≤
      potential B ρ.matrix ^ (2⁻¹ : ℝ) + 6 * (r * wt ρ) ^ (2⁻¹ : ℝ) := by
  have h0 := layerBlock_charge disabled (n := 0) (fun c ↦ (hd c).le) π b E e
  have h6 : IFreeM.IsChargeBound (layerBlock S M π b E e) (portCharge fun _ ↦ 1) 6 :=
    layerBlock_charge (X := X) (Z := Z) (S := S) (M' := M) (P := P) (fun _ ↦ 1)
      (n := 1) (fun _ ↦ le_rfl) π b E e
  rw [layerOf_runtimeR m₀ π b E e ρ]
  refine (Parallel.Qrpm.block_bound (mixR X Z P m₀) B g disabled P C r hs
    (layerBlock S M π b E e) ρ h0 h6 hn hg).trans_eq ?_
  rw [StaticWave.Cut.reserve, zero_mul, add_zero, Nat.cast_ofNat]
  rfl

end grouped

end leanSphincs.QuantumGame.Multi.Qrpm

end
