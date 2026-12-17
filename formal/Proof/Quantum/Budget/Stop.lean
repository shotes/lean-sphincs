module

public import Proof.Quantum.Compat.Game

@[expose] public section

/-!
# Stopping programs

Two charges `c` and `d` on the commands of programs over instruments, such as the direct calls and
the signing requests of `Proof/Quantum/Compat/Game.lean`. `countFrom` (`Proof/Quantum/Compat/Game.lean`)
records along every path the totals of both charges at its leaf; `stopFrom c d q s` runs a program
until the first command whose charge would exceed the remaining budget `q` of `c` or `s` of `d`,
and fails there with no mass (`abort`), keeping every branch whose totals fit.

Against every runtime the counted run of the stopped program is the counted run of the original
restricted to the leaves within budget (`branch_run_countFrom_stopFrom`,
`evalDist₂_countBy_stopBy`). The stopped program is bounded on every path
(`isChargeBound_stopFrom_left`, `isChargeBound_stopFrom_right`), and stopping changes nothing in a
program already bounded on every path (`stopFrom_eq_self`). Charges are classical functions of the
commands, so nothing is measured to enforce a budget, and nothing requires losslessness.
-/

open IPFunctor MeasureTheory
open scoped ENNReal

namespace leanSphincs.QuantumGame

open _root_.Quantum

variable {spec : QuantumOracleSpec.{0, 0}}

/-- A charge that does not count local operations. -/
def Charge.OnQueries (c : Charge spec) : Prop :=
  ∀ (A : QReg) (o : LocalSig.instruments.{0}.Op A), c A (.prim o) = 0

/-- The program that fails at once: a local operation with no outcome. -/
noncomputable def abort {X : QReg → Type} {A : QReg} : IFreeM (Cmds spec) X A :=
  .liftBind (.prim ⟨PEmpty, fun _ ↦ A, DSubInstrument.fail⟩) fun b ↦ b.down.elim

/-- Run until the first command whose charges exceed the remaining budgets `q` of `c` and `s` of
`d`, and fail there. -/
noncomputable def stopFrom (c d : Charge spec) {X : QReg → Type} :
    {A : QReg} → ℕ → ℕ → IFreeM (Cmds spec) X A → IFreeM (Cmds spec) X A
  | _, _, _, .pure x => .pure x
  | _, q, s, .liftBind a k =>
      if c _ a ≤ q ∧ d _ a ≤ s then
        .liftBind a fun b ↦ stopFrom c d (q - c _ a) (s - d _ a) (k b)
      else abort

/-- A program on a fixed final register, stopped before the first command beyond `q` of `c` or `s`
of `d`. -/
noncomputable def stopBy (c d : Charge spec) (q s : ℕ) {A B : QReg} {α : Type} (x : QComp spec A B α) :
    QComp spec A B α :=
  stopFrom c d q s x

section
variable {c d : Charge spec} {X : QReg → Type} {A : QReg} {q s : ℕ}
  {a : (Cmds spec).A A} {k : (b : (Cmds spec).B A a) → IFreeM (Cmds spec) X ((Cmds spec).src A a b)}

theorem stopFrom_liftBind_of_le (h : c _ a ≤ q ∧ d _ a ≤ s) :
    stopFrom c d q s (.liftBind a k) =
      .liftBind a fun b ↦ stopFrom c d (q - c _ a) (s - d _ a) (k b) := by
  rw [stopFrom, ite_eq_left h]

theorem stopFrom_liftBind_of_not (h : ¬ (c _ a ≤ q ∧ d _ a ≤ s)) :
    stopFrom c d q s (.liftBind a k) = abort := by
  rw [stopFrom, ite_eq_right h]

end

variable (c d : Charge spec)

/-! ## Programs -/

theorem countFrom_imap {B : QReg} {α : Type} {A : QReg}
    (x : IFreeM (Cmds spec) (QuantumComp₂.Leaf B α) A) (n : ℕ × ℕ) :
    (countFrom c d countLeaf x n).imap (fun _ p ↦ ⟨p.1, p.2.1⟩) = x := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b _)

/-- Forgetting the totals gives the program back. -/
theorem countBy_map_fst {A B : QReg} {α : Type} (x : QComp spec A B α) :
    (countBy c d x).map Prod.fst = x :=
  countFrom_imap c d x (0, 0)

/-- Stopping changes nothing in a program bounded on every path. -/
theorem stopFrom_eq_self {X : QReg → Type} {A : QReg} {x : IFreeM (Cmds spec) X A} {q s : ℕ}
    (hq : IFreeM.IsChargeBound x c q) (hs : IFreeM.IsChargeBound x d s) :
    stopFrom c d q s x = x := by
  induction x using IFreeM.inductionOn generalizing q s with
  | pure _ _ => rfl
  | liftBind _ a k ih =>
      rw [IFreeM.isChargeBound_liftBind_iff] at hq hs
      rw [stopFrom, ite_eq_left ⟨hq.1, hs.1⟩]
      exact congrArg (IFreeM.liftBind a) (funext fun b ↦ ih b (hq.2 b) (hs.2 b))

variable {c d}

theorem isChargeBound_abort {e : Charge spec} (he : e.OnQueries) {X : QReg → Type} {A : QReg}
    (n : ℕ) : IFreeM.IsChargeBound (abort (spec := spec) (X := X) (A := A)) e n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨?_, fun b ↦ b.down.elim⟩
  rw [he]
  exact Nat.zero_le n

/-- A stopped program makes at most `q` of `c` on every path. -/
theorem isChargeBound_stopFrom_left (hc : c.OnQueries) {X : QReg → Type} {A : QReg}
    (q s : ℕ) (x : IFreeM (Cmds spec) X A) :
    IFreeM.IsChargeBound (stopFrom c d q s x) c q := by
  induction x using IFreeM.inductionOn generalizing q s with
  | pure _ _ => trivial
  | liftBind _ a k ih =>
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.1, fun b ↦ ih b _ _⟩
      · exact isChargeBound_abort hc q

/-- A stopped program makes at most `s` of `d` on every path. -/
theorem isChargeBound_stopFrom_right (hd : d.OnQueries) {X : QReg → Type} {A : QReg}
    (q s : ℕ) (x : IFreeM (Cmds spec) X A) :
    IFreeM.IsChargeBound (stopFrom c d q s x) d s := by
  induction x using IFreeM.inductionOn generalizing q s with
  | pure _ _ => trivial
  | liftBind _ a k ih =>
      rw [stopFrom]
      split_ifs with h
      · exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨h.2, fun b ↦ ih b _ _⟩
      · exact isChargeBound_abort hd s

/-! ## Runs -/

variable (Rt : QuantumRuntime spec) {B : QReg} {α : Type}

section
variable {A₀ : Type*} [Fintype A₀] {ι κ : Type*} {B₀ : ι → Type*} [∀ i, Fintype (B₀ i)]
  {C : κ → Type*} [∀ c, Fintype (C c)]

theorem branch_bind_eq_zero (P : DSubInstrument A₀ ι B₀) (k : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c = 0) : (P.bind k).branch c = 0 := by
  rw [DSubInstrument.branch_bind, MatrixMap.familyBind]
  simp only [h, LinearMap.zero_comp]
  exact MatrixMap.familySum_zero

theorem branch_bind_congr (P : DSubInstrument A₀ ι B₀) (k k' : ∀ i, DSubInstrument (B₀ i) κ C)
    (c : κ) (h : ∀ i, (k i).branch c = (k' i).branch c) :
    (P.bind k).branch c = (P.bind k').branch c := by
  rw [DSubInstrument.branch_bind, DSubInstrument.branch_bind, MatrixMap.familyBind,
    MatrixMap.familyBind]
  simp only [h]

end

/-- A branch of a command followed by continuations vanishes when it vanishes after every
outcome of the command. -/
theorem branch_run_liftBind_eq_zero {X : QReg → Type} {A : QReg}
    (a : QuantumComp.Cmd LocalSig.instruments.{0} spec A)
    (k : (b : a.Resp) → IFreeM (Cmds spec) X (a.next b)) (p : Σ u, X u)
    (h : ∀ b, (Rt.run .instruments (k b)).branch p = 0) :
    (Rt.run .instruments (IFreeM.liftBind a k)).branch p = 0 := by
  cases a with
  | prim o =>
      change (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
        Rt.run .instruments (k (ULift.up b))).branch p = 0
      exact branch_bind_eq_zero _ _ p fun b ↦ h (ULift.up b)
  | query i E ℓ =>
      change (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
        Rt.run .instruments (k (ULift.up r))).branch p = 0
      exact branch_bind_eq_zero _ _ p fun r ↦ h (ULift.up r)

/-- A branch of a command followed by continuations depends only on that branch after each
outcome. -/
theorem branch_run_liftBind_congr {X : QReg → Type} {A : QReg}
    (a : QuantumComp.Cmd LocalSig.instruments.{0} spec A)
    (k k' : (b : a.Resp) → IFreeM (Cmds spec) X (a.next b)) (p : Σ u, X u)
    (h : ∀ b, (Rt.run .instruments (k b)).branch p = (Rt.run .instruments (k' b)).branch p) :
    (Rt.run .instruments (IFreeM.liftBind a k)).branch p =
      (Rt.run .instruments (IFreeM.liftBind a k')).branch p := by
  cases a with
  | prim o =>
      change (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
          Rt.run .instruments (k (ULift.up b))).branch p =
        (((LocalSig.Interp.instruments o).frame Rt.D).bind fun b ↦
          Rt.run .instruments (k' (ULift.up b))).branch p
      exact branch_bind_congr _ _ _ p fun b ↦ h (ULift.up b)
  | query i E ℓ =>
      change (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
          Rt.run .instruments (k (ULift.up r))).branch p =
        (DSubInstrument.bind (Rt.queryStep i E ℓ) fun r ↦
          Rt.run .instruments (k' (ULift.up r))).branch p
      exact branch_bind_congr _ _ _ p fun r ↦ h (ULift.up r)

/-- The failing program has no branches. -/
theorem branch_run_abort {X : QReg → Type} {A : QReg} (p : Σ u, X u) :
    (Rt.run .instruments (abort (spec := spec) (X := X) (A := A))).branch p = 0 :=
  branch_run_liftBind_eq_zero Rt _ _ p fun b ↦ b.down.elim

theorem branch_run_countFrom_abort {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u)
    {A : QReg} (n : ℕ × ℕ) (p : Σ u, Y u) :
    (Rt.run .instruments (countFrom c d leaf (abort (spec := spec) (X := X) (A := A)) n)).branch
      p = 0 :=
  branch_run_liftBind_eq_zero Rt _ _ p fun b ↦ b.down.elim

/-- The totals of `countFrom` start at `n`: a leaf below `n` has no weight. -/
theorem branch_run_countFrom_of_not_le {A : QReg}
    (x : IFreeM (Cmds spec) (QuantumComp₂.Leaf B α) A) (n : ℕ × ℕ)
    (p : Σ u, QuantumComp₂.Leaf B (α × ℕ × ℕ) u)
    (hp : ¬ (n.1 ≤ p.2.2.2.1 ∧ n.2 ≤ p.2.2.2.2)) :
    (Rt.run .instruments (countFrom c d countLeaf x n)).branch p = 0 := by
  induction x using IFreeM.inductionOn generalizing n with
  | pure _ l =>
      refine DSubInstrument.branch_ret_of_ne _ fun h ↦ hp ?_
      subst h
      exact ⟨le_rfl, le_rfl⟩
  | liftBind _ a k ih =>
      exact branch_run_liftBind_eq_zero Rt a _ p fun b ↦ ih b _ fun h ↦ hp (by
        dsimp only at h
        omega)

/-- **Stopping restricts the counted run.** After counting from `n`, the branch of the stopped
program at a leaf is that of the original program when the leaf's totals are within `n` plus the
budgets, and zero otherwise. -/
theorem branch_run_countFrom_stopFrom {A : QReg}
    (x : IFreeM (Cmds spec) (QuantumComp₂.Leaf B α) A) (n : ℕ × ℕ) (q s : ℕ)
    (p : Σ u, QuantumComp₂.Leaf B (α × ℕ × ℕ) u) :
    (Rt.run .instruments (countFrom c d countLeaf (stopFrom c d q s x) n)).branch p =
      if p.2.2.2.1 ≤ n.1 + q ∧ p.2.2.2.2 ≤ n.2 + s then
        (Rt.run .instruments (countFrom c d countLeaf x n)).branch p
      else 0 := by
  induction x using IFreeM.inductionOn generalizing n q s with
  | pure _ l =>
      split_ifs with hp
      · rfl
      · refine DSubInstrument.branch_ret_of_ne _ fun h ↦ hp ?_
        subst h
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | liftBind _ a k ih =>
      by_cases hb : c _ a ≤ q ∧ d _ a ≤ s
      · rw [stopFrom_liftBind_of_le hb]
        split_ifs with hp
        · exact branch_run_liftBind_congr Rt a _ _ p fun b ↦
            (ih b _ _ _).trans (ite_eq_left (by dsimp only; omega))
        · exact branch_run_liftBind_eq_zero Rt a _ p fun b ↦
            (ih b _ _ _).trans (ite_eq_right (by dsimp only; omega))
      · rw [stopFrom_liftBind_of_not hb, branch_run_countFrom_abort]
        split_ifs with hp
        · exact (branch_run_liftBind_eq_zero Rt a _ p fun b ↦
            branch_run_countFrom_of_not_le Rt _ _ p (by dsimp only; omega)).symm
        · rfl

/-- **Stopping restricts the counted law.** The joint law of the value and the totals of a
stopped program is the joint law of the original program restricted to the totals within budget,
against every runtime and from every substate. -/
theorem evalDist₂_countBy_stopBy {A : QReg} (x : QComp spec A B α) (q s : ℕ)
    (ρ : SubState A) :
    letI : MeasurableSpace (α × ℕ × ℕ) := ⊤
    Rt.evalDist₂ .instruments (countBy c d (stopBy c d q s x)) ρ =
      (Rt.evalDist₂ .instruments (countBy c d x) ρ).restrict {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} := by
  let : MeasurableSpace (α × ℕ × ℕ) := ⊤
  ext S hS
  rw [Measure.restrict_apply hS, QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂,
    DSubInstrument.outcomeMeasure_apply _ _ hS,
    DSubInstrument.outcomeMeasure_apply _ _ (hS.inter trivial)]
  refine tsum_congr fun o ↦ ?_
  have h := branch_run_countFrom_stopFrom Rt (c := c) (d := d) x (0, 0) q s ⟨B, rfl, o⟩
  simp only [zero_add] at h
  rw [QuantumRuntime.branch_run₂, QuantumRuntime.branch_run₂, countBy, countBy, stopBy, h]
  by_cases ho : o.2.1 ≤ q ∧ o.2.2 ≤ s
  · rw [ite_eq_left ho]
    by_cases hoS : o ∈ S
    · rw [Set.indicator_of_mem hoS, Set.indicator_of_mem (Set.mem_inter hoS ho)]
    · rw [Set.indicator_of_notMem hoS, Set.indicator_of_notMem
        (show o ∉ S ∩ {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} from fun hm ↦ hoS hm.1)]
  · rw [ite_eq_right ho, Set.indicator_of_notMem
      (show o ∉ S ∩ {o | o.2.1 ≤ q ∧ o.2.2 ≤ s} from fun hm ↦ ho hm.2)]
    simp

end leanSphincs.QuantumGame

end
