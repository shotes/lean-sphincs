module

public import Proof.Qrpm.Parallel.BackwardFlow
public import Proof.Qrpm.Assembly.CoreSim

@[expose] public section

/-!
# The backward account of a compiled serial expansion

The grouped induction of `Cut.grouped_backward`, for the award game and for a source layer that is
first serialized and then compiled block by block (`compiledMacro`), as the actual lane-major
program `(simCompiler π).compile (Parallel.serial N a)` of a width-`N` permutation adversary.

Two budgets run side by side and are decoupled. With `k` source layers left:

* the account is **valid** at physical room `m * k` (`m` is the number of scalar calls of one
  compiled layer, `6 N` for the permutation simulation), and a layer consumes `m` units of it;
* the **bound** is that of the account shifted by `k * c` in its real verifier coefficient, at
  scalar argument `0` (`c = 6 √N`, not rounded to a natural); a layer pays one `c`.

Signing requests keep the room and spend one request (`IssueAt`); local instruments keep
everything.

* `IssueAt`: the request rule with validity at a fixed room and the bound at argument `0`;
  `IssueRule.issueAt_room` obtains it from a scalar rule of the reindexed account `atRoom`.
* `BlockRules`, `block_backward`, `block_table`: the rules and the induction on the source tree.
* `serial_award`, `sim_serial_award`: the compiled serial expansion of a bounded parallel adversary,
  in particular through `simCompiler π`.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D)) (book : Account R.D H)

/-- **The request rule at a physical room.** As `IssueRule`, but validity is at the fixed room
`q`, kept by the request, and the bound is taken at scalar argument `0`: the verifier
coefficient of `book` alone carries the remaining direct work. -/
def IssueAt (q : ℕ) : Prop :=
  ∀ {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (h : H) (l : Log) (t : Memo) (s : ℕ)
    (ρ : SubState (A × R.D)), 1 ≤ s → book.valid h l t q s ρ →
    ∀ k : Memo → Resp → SubState ((U × E) × R.D) → ℝ≥0∞, (∀ t' r, Payoff (k t' r)) →
      (∀ t' r h' τ, book.valid (A := QReg.of (U × E)) h' (l ++ [(m,r)]) t' q (s-1) τ →
        k t' r τ ^ (2⁻¹ : ℝ) ≤ book.bound (A := QReg.of (U × E)) h' 0 (s-1) τ) →
      issue R v sg G m E e t ρ k ^ (2⁻¹ : ℝ) ≤ book.bound h 0 s ρ

/-- The scalar request rule gives the rule at room `0`. -/
theorem IssueRule.issueAt_zero (hr : IssueRule R v sg G book) : IssueAt R v sg G book 0 :=
  fun m E e h l t s ρ hs hv k hk hc ↦ hr m E e h l t 0 s ρ hs hv k hk hc

/-- The account whose validity at argument `q` is that of `a` at room `n + q`; the bank, rate
and coefficients are unchanged. -/
def Account.atRoom {J : QReg} (a : Account J H) (n : ℕ) : Account J H :=
  { a with valid := fun h l t q s ρ ↦ a.valid h l t (n + q) s ρ }

/-- A scalar request rule of the account reindexed at room `n` is the rule at room `n`. -/
theorem IssueRule.issueAt_room {n : ℕ} (hr : IssueRule R v sg G (book.atRoom n)) :
    IssueAt R v sg G book n :=
  fun m E e h l t s ρ hs hv k hk hc ↦ hr m E e h l t 0 s ρ hs hv k hk hc

/-- The bound of a shifted account at scalar argument `0`. -/
theorem Account.shift_bound_zero {J : QReg} (a : Account J H) (x : ℝ≥0∞) (h : H) (s : ℕ)
    (ρ : SubState (A × J)) :
    (a.shift x).bound h 0 s ρ =
      reserve (a.bank h s ρ) (a.rate h s * wt ρ) (wt ρ) (a.verify + x) (a.fixed + s * a.step) := by
  change reserve _ _ _ (a.verify + x + ((0 : ℕ) : ℝ≥0∞)) _ = _
  rw [Nat.cast_zero, add_zero]
  rfl

variable (Pay : Output → SubState (U × R.D) → ℝ≥0∞)
  {I' : Type} {Rs : I' → QReg} {n : ℕ} (C : Compiler Rs (wires ports X Z) n) (N m : ℕ)
  (c : ℝ≥0∞)

/-- The rules of the compiled grouped induction. Validity is at physical room `m * k` (`k`
layers left) and a compiled layer consumes `m` of it; the bound is that of `book.shift (k * c)`
at scalar argument `0`, and a layer moves one `c` from the coefficient into the bank. -/
structure BlockRules : Prop where
  payoff : ∀ o, Payoff (Pay o)
  leaf : ∀ (o : Output) h t (k s : ℕ) (ρ : SubState (U × R.D)), book.valid h o.2 t (m * k) s ρ →
    Pay o ρ ^ (2⁻¹ : ℝ) ≤ (book.shift (k * c)).bound h 0 s ρ
  prim : ∀ {A : QReg} (o : LocalSig.instruments.{0}.Op A) h l t q s (ρ : SubState (A × R.D)),
    book.valid h l t q s ρ → let d := (LocalSig.Interp.instruments o).frame R.D
    (∀ b, book.valid (A := LocalSig.instruments.next o b) h l t q s (d.post ρ b)) ∧
    (∑' b, book.bank (A := LocalSig.instruments.next o b) h s (d.post ρ b)) ≤ book.bank h s ρ
  layer : ∀ {A : QReg} (i : Fin N → I') (E : QReg) (e : A ≃ Parallel.reg N Rs i × E)
    h l t q s (ρ : SubState (A × R.D)), book.valid h l t (q + m) s ρ →
    let σ := flow ports R (compiledMacro ports C i E e) ρ ()
    book.valid h l t q s σ ∧
      book.bank h s σ ^ (2⁻¹ : ℝ) ≤ book.bank h s ρ ^ (2⁻¹ : ℝ) + c * (book.rate h s * wt ρ) ^ (2⁻¹ : ℝ)
  request : ∀ k : ℕ, IssueAt R v sg G (book.shift (k * c)) (m * k)

variable {ports R v sg G book Pay C N m c}

/-- **Compiled grouped backward induction on the source tree.** With `k` layers and `s`
requests left and validity at room `m * k`, the award value of the compiled serial expansion is
at most `√bank + (verify + k c) √(rate wt) + (fixed + s step) √wt`. -/
theorem block_backward (rules : BlockRules ports R v sg G book Pay C N m c)
    (x : QComp (QuantumGame.spec (Parallel.reg N Rs)) A U F) {k s : ℕ}
    (hk : IFreeM.IsChargeBound x (charge direct) k)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t (m * k) s ρ) :
    award ports R v sg G Pay (logSigns logLeaf (C.translate (Parallel.expand x)) l) t ρ ^
      (2⁻¹ : ℝ) ≤ (book.shift (k * c)).bound h 0 s ρ := by
  induction x using IFreeM.inductionOn generalizing k s h l t with
  | pure A a =>
    obtain ⟨rfl,y⟩ := a
    exact rules.leaf (y,l) h t k s ρ hi
  | liftBind A cmd k' ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hk hs
    rcases cmd with ⟨o⟩ | ⟨i,E,e⟩
    · obtain ⟨keep,cost⟩ := rules.prim o h l t (m * k) s ρ hi
      refine (book.shift (k * c)).local_step (Y := LocalSig.instruments.next o) (h := h) (ρ := ρ)
        ((LocalSig.Interp.instruments o).frame R.D) cost
        (f := fun b ↦ award ports R v sg G Pay
          (logSigns logLeaf (C.translate (Parallel.expand (k' (ULift.up b)))) l) t
          (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) ?_
      intro b
      exact ih (ULift.up b) (hk.2 _) (hs.2 _) h l t _ (keep b)
    cases i with
    | direct i =>
      have hk1 : 1 ≤ k := hk.1
      obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
      have hx := translate_expand_direct ports C i E e (fun r ↦ k' (ULift.up r))
      change award ports R v sg G Pay (logSigns logLeaf (C.translate (Parallel.expand
        (QuantumComp₂.queryBind (spec := QuantumGame.spec (Parallel.reg N Rs))
          (.direct i) E e fun r ↦ k' (ULift.up r)))) l) t ρ ^ (2⁻¹ : ℝ) ≤ _
      rw [hx]
      refine (congrArg (· ^ (2⁻¹ : ℝ)) (award_flow ports R v sg G Pay rules.payoff
        (compiledMacro ports C i E e) (compiledMacro_charge_signing ports C i E e)
        (fun _ ↦ C.translate (Parallel.expand (k' (ULift.up ())))) l t ρ)).trans_le ?_
      rw [Nat.mul_succ] at hi
      obtain ⟨keep,cost⟩ := rules.layer i E e h l t (m * k₀) s ρ hi
      have hrec := ih (ULift.up ()) (k := k₀) (s := s) (hk.2 _) (hs.2 _) h l t _ keep
      refine hrec.trans ?_
      have := book.layer_step c (Nat.le_add_left 1 k₀) h s (wt_flow ports R _ ρ ()) cost
      rwa [show k₀ + 1 - 1 = k₀ from Nat.add_sub_cancel k₀ 1] at this
    | sign m' =>
      have hs' : 1 ≤ s := hs.1
      let follow (t' : Memo) (r : Resp) := award ports R v sg G Pay
        (logSigns logLeaf (C.translate (Parallel.expand (k' (ULift.up r)))) (l ++ [(m',r)])) t'
      have pay (t' : Memo) (r : Resp) : Payoff (follow t' r) :=
        award_payoff ports R v sg G Pay rules.payoff _ _
      have recStep (t' : Memo) (r : Resp) (h' : H) (τ : SubState ((U × E) × R.D))
          (hv : (book.shift (k * c)).valid (A := QReg.of (U × E)) h' (l ++ [(m',r)]) t' (m * k)
            (s-1) τ) :
          follow t' r τ ^ (2⁻¹ : ℝ) ≤
            (book.shift (k * c)).bound (A := QReg.of (U × E)) h' 0 (s-1) τ :=
        ih (ULift.up r) (hk.2 _) (hs.2 _) h' _ t' τ hv
      have step := rules.request k m' E e h l t s ρ hs' hi follow pay recStep
      unfold issue at step
      erw [award.eq_4 ports R v sg G Pay A t ρ m' E e
        (fun b ↦ logSigns logLeaf (C.translate (Parallel.expand (k' b))) (l ++ [(m',b.down)]))]
      cases ht : t m' <;> rw [ht] at step <;> exact step

/-- Squared form of `block_backward`: an initial shifted bound of at most `e * √wt` gives an award
of at most `e² * wt`. -/
theorem block_table (rules : BlockRules ports R v sg G book Pay C N m c)
    (x : QComp (QuantumGame.spec (Parallel.reg N Rs)) A U F) {k s : ℕ}
    (hk : IFreeM.IsChargeBound x (charge direct) k)
    (hs : IFreeM.IsChargeBound x (charge signing) s)
    (h : H) (l : Log) (t : Memo) (ρ : SubState (A × R.D)) (hi : book.valid h l t (m * k) s ρ)
    {e : ℝ≥0∞} (he : (book.shift (k * c)).bound h 0 s ρ ≤ e * wt ρ ^ (2⁻¹ : ℝ)) :
    award ports R v sg G Pay (logSigns logLeaf (C.translate (Parallel.expand x)) l) t ρ ≤
      e ^ 2 * wt ρ := by
  have hb := (block_backward rules x hk hs h l t ρ hi).trans he
  rw [ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_two] at hb
  exact hb

/-- **The compiled serial expansion of a bounded parallel adversary.** At `q` layers and `s`
requests, from a state valid at room `m * q`, the logged compiled program has award at most
`e² * wt` whenever the initial bound shifted by `q * c` is at most `e * √wt`. -/
theorem serial_award (rules : BlockRules ports R v sg G book Pay C N m c)
    {a : Parallel.Adversary N Rs} {q s : ℕ} (ha : Parallel.Bounded a q s) (pk : PK) (h : H)
    (t : Memo) (ρ : SubState (U × R.D)) (hi : book.valid h [] t (m * q) s ρ)
    {e : ℝ≥0∞} (he : (book.shift (q * c)).bound h 0 s ρ ≤ e * wt ρ ^ (2⁻¹ : ℝ)) :
    award ports R v sg G Pay (logged (C.compile (Parallel.serial N a) pk)) t ρ ≤ e ^ 2 * wt ρ :=
  block_table rules (a pk) (ha pk).1 (ha pk).2 h [] t ρ hi he

/-! ## The permutation simulation -/

section sim

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} {D : S → Type} {M H : Type} {good : LazyProg X Z S D → Prop}
  {R : QuantumRuntime (recHwSpec X Z S M)} {v : (s : S) → D s}
  {sg : Word → Answer (tmplSpec X Z S D M good)} {G : ∀ A : QReg, Req → Word → Set (A × R.D)}
  {book : Account R.D H} {Pay : Output → SubState (U × R.D) → ℝ≥0∞} {N : ℕ} {c : ℝ≥0∞}

/-- The compiled layer of the permutation simulation makes at most `6 N` direct calls. -/
theorem sim_macro_charge_direct (π : Equiv.Perm (X × Z)) (i : Fin N → Bool) (E : QReg)
    {A : QReg} (e : A ≃ Parallel.reg N (rpmReg (X × Z)) i × E) :
    IFreeM.IsChargeBound (compiledMacro id (Qrpm.Core.simCompiler π) i E e) (charge direct) (6 * N) :=
  compiledMacro_charge_direct id (Qrpm.Core.simCompiler π) i E e

/-- **The actual program.** The lane-major simulation `(simCompiler π).compile (serial N a)` of a
width-`N` permutation adversary with `q` layers and `s` requests: a state valid at room `6 N q`,
with initial bound shifted by `q * c` at most `e * √wt`, has award at most `e² * wt`. Each layer
consumes `6 N` units of room and one `c` of the verifier coefficient. -/
theorem sim_serial_award (π : Equiv.Perm (X × Z))
    (rules : BlockRules id R v sg G book Pay (Qrpm.Core.simCompiler π) N (6 * N) c)
    {a : Parallel.Adversary N (rpmReg (X × Z))} {q s : ℕ} (ha : Parallel.Bounded a q s)
    (pk : PK) (h : H) (t : Memo) (ρ : SubState (U × R.D))
    (hi : book.valid h [] t (6 * N * q) s ρ)
    {e : ℝ≥0∞} (he : (book.shift (q * c)).bound h 0 s ρ ≤ e * wt ρ ^ (2⁻¹ : ℝ)) :
    award id R v sg G Pay (logged ((Qrpm.Core.simCompiler π).compile (Parallel.serial N a) pk)) t ρ ≤
      e ^ 2 * wt ρ :=
  serial_award rules ha pk h t ρ hi he

end sim

end leanSphincs.QuantumGame.StaticWave.Cut
