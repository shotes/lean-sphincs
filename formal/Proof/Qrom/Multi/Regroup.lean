module

public import Proof.Qrom.Parallel.Template
public import Proof.Quantum.Multi.Serial

@[expose] public section

/-!
# Regrouping a multi-user parallel adversary

The multi-user analogue of the regrouping of `Qrom/Parallel/Template`: after each direct layer
of a multi-user parallel adversary on the `h` wires, `regroupT` inserts the move of the wire
register `Fin P → Z × X` to the batch register `(Fin P → Z) × (Fin P → X)` and back
(`Qrom.Parallel.move`, `Qrom.Parallel.toBatch`, reused unchanged). Tagged signing requests and
local instruments are kept.

* `logSigns_regroupT`, `logged_regroupT`: regrouping commutes with the tagged signing log.
* **The inserted moves are invisible** (`run₂_regroupT`, `lawOf_regroup`,
  `winOf_regroup`, `sampledWin_regroup`): against every runtime and every signer vector they
  compose to the identity.
* **Budgets** (`charge_regroupT`, `targetBound_regroupT`, `bounded_regroup`): the moves make
  no call, preserving all charges and the signing cap on the selected user at each leaf.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Shared

open _root_.Quantum
open leanSphincs.QuantumGame.Qrom.Parallel (move run₂_move run₂_move_symm toBatch)
open leanSphincs.QuantumGame.Parallel (reg wiresOf)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n P : ℕ}

/-- The multi-user parallel game of width `P` on the `h` wires. -/
abbrev wspec (n : ℕ) (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (P : ℕ) :=
  Multi.spec n P (wiresOf Z X)

section regroup

variable {B : QReg} {α : Type}

/-- The recursion of `regroupT`. -/
noncomputable def regroupAux :
    {A : QReg} → IFreeM (SignTree (wspec n X Z P)) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (wspec n X Z P)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ regroupAux (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.direct i) E e) fun r ↦
      move (toBatch X Z P i E) (move (toBatch X Z P i E).symm (regroupAux (k r)))
  | _, .liftBind (.query (.sign u m) E e) k =>
    .liftBind (.query (.sign u m) E e) fun r ↦ regroupAux (k r)

/-- After each direct layer, move the wire register to the batch register and back. -/
noncomputable def regroupT {A : QReg} (x : QComp (wspec n X Z P) A B α) :
    QComp (wspec n X Z P) A B α :=
  regroupAux x

/-- The regrouped multi-user adversary. -/
noncomputable def regroup (b : Multi.Adversary n P (wiresOf Z X)) :
    Multi.Adversary n P (wiresOf Z X) :=
  fun pk ↦ regroupT (b pk)

section unfold

variable {A : QReg}

theorem regroupT_pure (a : α) :
    regroupT (QuantumComp₂.pure a : QComp (wspec n X Z P) B B α) = QuantumComp₂.pure a :=
  rfl

theorem regroupT_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (wspec n X Z P) (LocalSig.instruments.{0}.next o c) B α) :
    regroupT (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ regroupT (k c) :=
  rfl

theorem regroupT_queryBind_direct (i : Fin P → Unit) (E : QReg)
    (e : A ≃ reg P (wiresOf Z X) i × E)
    (k : Unit → QComp (wspec n X Z P) (QReg.of (reg P (wiresOf Z X) i × E)) B α) :
    regroupT (QuantumComp₂.queryBind (spec := wspec n X Z P) (.direct i) E e k) =
      QuantumComp₂.queryBind (spec := wspec n X Z P) (.direct i) E e fun r ↦
        move (toBatch X Z P i E) (move (toBatch X Z P i E).symm (regroupT (k r))) :=
  rfl

theorem regroupT_queryBind_sign (u : Fin n) (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (wspec n X Z P) (QReg.of (U × E)) B α) :
    regroupT (QuantumComp₂.queryBind (spec := wspec n X Z P) (.sign u m) E e k) =
      QuantumComp₂.queryBind (spec := wspec n X Z P) (.sign u m) E e fun r ↦ regroupT (k r) :=
  rfl

end unfold

/-- Regrouping commutes with logging the tagged signing requests. -/
theorem logSigns_regroupT {A : QReg} {β : Type}
    (leaf : ∀ u, QuantumComp₂.Leaf B α u → Log n → QuantumComp₂.Leaf B β u)
    (x : QComp (wspec n X Z P) A B α) (log : Log n) :
    logSigns leaf (regroupT x) log = regroupT (logSigns leaf x log) := by
  induction x using QuantumComp₂.inductionOn generalizing log with
  | pure _ _ => rfl
  | primBind _ _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _ _)
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      exact congrArg (IFreeM.liftBind _) (funext fun r ↦ congrArg (IFreeM.liftBind _)
        (funext fun _ ↦ congrArg (IFreeM.liftBind _) (funext fun _ ↦ ih r.down _ _)))
    | sign u m => exact congrArg (IFreeM.liftBind _) (funext fun r ↦ ih r.down _ _)

theorem logged_regroupT {A : QReg} (x : QComp (wspec n X Z P) A B α) :
    logged (regroupT x) = regroupT (logged x) :=
  logSigns_regroupT _ x []

/-- **The inserted moves are invisible**: against every runtime the regrouped program runs as the
program. -/
theorem run₂_regroupT (Rt : QuantumRuntime (wspec n X Z P)) {A : QReg}
    (x : QComp (wspec n X Z P) A B α) :
    Rt.run₂ .instruments (regroupT x) = Rt.run₂ .instruments x := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ _ => rfl
  | primBind _ _ o k ih =>
    rw [regroupT_primBind, QuantumRuntime.run₂_primBind, QuantumRuntime.run₂_primBind]
    simp only [ih]
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      rw [regroupT_queryBind_direct, QuantumRuntime.run₂_queryBind,
        QuantumRuntime.run₂_queryBind]
      exact congrArg _ (funext fun r ↦ (run₂_move_symm Rt _ _).trans (ih r))
    | sign u m =>
      rw [regroupT_queryBind_sign, QuantumRuntime.run₂_queryBind,
        QuantumRuntime.run₂_queryBind]
      simp only [ih]

/-- The regrouped program has every charge of the program. -/
theorem charge_regroupT {cost : Multi.Port n P Unit → ℕ} {A : QReg}
    {x : QComp (wspec n X Z P) A B α} {N : ℕ} (h : IFreeM.IsChargeBound x (charge cost) N) :
    IFreeM.IsChargeBound (regroupT x) (charge cost) N := by
  induction x using QuantumComp₂.inductionOn generalizing N with
  | pure _ _ => trivial
  | primBind _ _ o k ih => exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩
  | queryBind _ _ i E e k ih =>
    cases i with
    | direct i =>
      exact ⟨h.1, fun r ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ih r.down (h.2 r)⟩⟩⟩
    | sign u m => exact ⟨h.1, fun r ↦ ih r.down (h.2 r)⟩

/-- The inserted moves do not change the selected user or any signing counts. -/
theorem targetBound_regroupT {A : QReg} {s : ℕ} {used : Fin n → ℕ}
    {x : QComp (wspec n X Z P) A U (Forgery n)} (h : TargetBound s used x) :
    TargetBound s used (regroupT x) := by
  induction x using QuantumComp.inductionOn generalizing used with
  | pure _ _ => exact h
  | primBind _ o k ih => exact fun r ↦ ih r.down (h r)
  | queryBind _ i E e k ih =>
    cases i with
    | direct i => exact fun r _ _ ↦ ih r.down (h r)
    | sign u m => exact fun r ↦ ih r.down (h r)

variable (O : QuantumRuntime (directSpec (reg P (wiresOf Z X)))) (h : Honest n)
  (b : Multi.Adversary n P (wiresOf Z X))

/-- **The regrouped adversary has the law of the adversary**, against every oracle and every
honest key vector. -/
theorem lawOf_regroup : lawOf O h (regroup b) = lawOf O h b := by
  unfold lawOf
  rw [regroup, logged_regroupT, QuantumRuntime.evalDist₂, QuantumRuntime.evalDist₂,
    run₂_regroupT]

theorem winOf_regroup : winOf O h (regroup b) = winOf O h b := by
  rw [winOf, winOf, lawOf_regroup]

theorem sampledWin_regroup {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P (wiresOf Z X)))) (h : Ω → Honest n) :
    sampledWin μ O h (regroup b) = sampledWin μ O h b :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_regroup (O w) (h w) b)

/-- Regrouping keeps the depth and the total and target signing caps. -/
theorem bounded_regroup {q B s : ℕ} (hb : Bounded b q B s) : Bounded (regroup b) q B s :=
  fun pk ↦ ⟨charge_regroupT (hb pk).1, charge_regroupT (hb pk).2.1,
    targetBound_regroupT (hb pk).2.2⟩

end regroup

end leanSphincs.QuantumGame.Multi.Shared
