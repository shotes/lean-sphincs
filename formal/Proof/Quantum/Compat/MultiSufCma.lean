module

public import Proof.Quantum.Compat.Game

/-!
# User-indexed programs, transcripts and budgets

This file belongs to the proof-internal reformulation of `Model/Quantum/SufCma.lean`.
`ModelBridge` proves equivalence for the coherent permutation experiment. These definitions
are not part of the security model.
-/

@[expose] public section

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum

abbrev World (n : ℕ) (Ω : Type) := Ω × (Fin n → Seed)
abbrev Honest (n : ℕ) := Fin n → QuantumGame.Honest
abbrev Forgery (n : ℕ) := Fin n × QuantumGame.Forgery
abbrev Log (n : ℕ) := List (Fin n × Req × Resp)
abbrev Output (n : ℕ) := Forgery n × Log n

inductive TaggedPort (n : ℕ) (J : Type) where
  | direct (b : J)
  | sign (u : Fin n) (m : Req)

variable {J I Ω : Type} {n P : ℕ} {T : J → QReg} {R : I → QReg}

@[reducible] def taggedSpec (n : ℕ) (T : J → QReg) : QuantumOracleSpec.{0,0} where
  Port := TaggedPort n J
  In | .direct b => T b | .sign .. => U
  Out | .direct b => T b | .sign .. => U
  Result | .direct _ => Unit | .sign .. => Resp

abbrev TaggedAdversary (n : ℕ) (T : J → QReg) :=
  (Fin n → PK) → QComp (taggedSpec n T) U U (Forgery n)

abbrev Port (n P : ℕ) (I : Type) := TaggedPort n (Fin P → I)
abbrev spec (n P : ℕ) (R : I → QReg) := taggedSpec n (Parallel.reg P R)
abbrev Adversary (n P : ℕ) (R : I → QReg) := TaggedAdversary n (Parallel.reg P R)

def direct : TaggedPort n J → ℕ | .direct _ => 1 | .sign .. => 0
def signing : TaggedPort n J → ℕ | .direct _ => 0 | .sign .. => 1
def atUser (u : Fin n) : TaggedPort n J → ℕ
  | .direct _ => 0
  | .sign v _ => if v = u then 1 else 0

def charge (cost : TaggedPort n J → ℕ) (A : QReg) :
    QuantumComp.Cmd .instruments (taggedSpec n T) A → ℕ
  | .prim _ => 0
  | .query i _ _ => cost i

/-- Only the user selected at a returning leaf must respect the individual signing cap.
Requests to any other user may continue even after that user becomes ineligible. -/
def TargetBound (s : ℕ) : {A : QReg} → (Fin n → ℕ) →
    IFreeM (QuantumComp.toIPFunctor .instruments (taggedSpec n T))
      (QuantumComp₂.Leaf U (Forgery n)) A → Prop
  | _, used, IFreeM.pure x => used x.2.1 ≤ s
  | _, used, IFreeM.liftBind c k => ∀ b, TargetBound s
      (fun u ↦ used u + charge (atUser u) _ c) (k b)

/-- Depth and total requests are path budgets. Target eligibility is tested only at leaves. -/
def Bounded (a : Adversary n P R) (q B s : ℕ) : Prop := ∀ pk,
  IFreeM.IsChargeBound (a pk) (charge direct) q ∧
  IFreeM.IsChargeBound (a pk) (charge signing) B ∧
  TargetBound s 0 (a pk)

def logAfter {A : QReg} : (c : QuantumComp.Cmd .instruments (taggedSpec n T) A) →
    c.Resp → Log n → Log n
  | .query (.sign u m) _ _, b, log => log ++ [(u,m,b.down)]
  | _, _, log => log

def logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u) :
    {A : QReg} → IFreeM (QuantumComp.toIPFunctor .instruments (taggedSpec n T)) X A → Log n →
    IFreeM (QuantumComp.toIPFunctor .instruments (taggedSpec n T)) Y A
  | _, .pure x, log => .pure (leaf _ x log)
  | _, .liftBind c k, log => .liftBind c fun b ↦ logSigns leaf (k b) (logAfter c b log)

def logged {A B : QReg} {α : Type} (x : QComp (taggedSpec n T) A B α) :
    QComp (taggedSpec n T) A B (α × Log n) :=
  logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x []

/-- Only a successful answer to this user and message with the exact forged bytes is a replay. -/
def wins (h : Honest n) (o : Output n) : Prop :=
  (h o.1.1).verify o.1.2 = true ∧ (o.1.1, o.1.2.1, some o.1.2.2) ∉ o.2

noncomputable def runtimeOf (O : QuantumRuntime (directSpec T)) (sign : Fin n → Req → Resp) :
    QuantumRuntime (taggedSpec n T) where
  D := O.D
  init := O.init
  step
    | .direct b => O.step b
    | .sign u m => (SubInstrument.pure (sign u m) : SubInstrument Unit Unit Resp).frame O.D

noncomputable def lawOf (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) : @MeasureTheory.Measure (Output n) ⊤ :=
  letI : MeasurableSpace (Output n) := ⊤
  (runtimeOf O (fun u => (h u).sign)).evalDist₂ .instruments
    (logged (a (fun u => (h u).pk))) (SubState.basis ())

noncomputable def winOf (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) : ℝ≥0∞ := lawOf O h a {o | wins h o}

/-- The output, number of direct calls and number of signing attempts on the same path. -/
abbrev GameResult (n : ℕ) := Output n × ℕ × ℕ

def resultOutput (z : GameResult n) : Output n := z.1
def directCount (z : GameResult n) : ℕ := z.2.1
def signCount (z : GameResult n) : ℕ := z.2.2

/-- Every request to this user contributes one log entry, including failures and repeats. -/
def userCount (u : Fin n) (z : GameResult n) : ℕ :=
  (z.1.2.filter fun e => decide (e.1 = u)).length

def counted {A B : QReg} {α : Type} (x : QComp (taggedSpec n T) A B α) :
    QComp (taggedSpec n T) A B (α × ℕ × ℕ) :=
  QuantumGame.countBy (charge direct) (charge signing) x

noncomputable def countLawOf (O : QuantumRuntime (directSpec T)) (h : Honest n)
    (a : TaggedAdversary n T) : @MeasureTheory.Measure (GameResult n) ⊤ :=
  letI : MeasurableSpace (GameResult n) := ⊤
  (runtimeOf O (fun u => (h u).sign)).evalDist₂ .instruments
    (counted (logged (a (fun u => (h u).pk)))) (SubState.basis ())

/-- A fresh valid forgery within all three budgets, including requests to other users. -/
def winsWithin (h : Honest n) (q B s : ℕ) (z : GameResult n) : Prop :=
  wins h (resultOutput z) ∧ directCount z ≤ q ∧ signCount z ≤ B ∧ userCount z.1.1.1 z ≤ s

noncomputable def winWithin (O : QuantumRuntime (directSpec T)) (h : Honest n) (q B s : ℕ)
    (a : TaggedAdversary n T) : ℝ≥0∞ :=
  countLawOf O h a {z | winsWithin h q B s z}

noncomputable def sampledWin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → Honest n) (a : Adversary n P R) : ℝ≥0∞ :=
  ∑' w, μ.val w * winOf (O w) (h w) a

/-- Sample one world for the entire run; do not condition on staying within budget. -/
noncomputable def sampledWinWithin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → Honest n) (q B s : ℕ) (a : Adversary n P R) : ℝ≥0∞ :=
  ∑' w, μ.val w * winWithin (O w) (h w) q B s a

/-- At most `q` rounds of `P` slots, `B` signing requests overall and `s` to the forged user on the
winning run. The bound applies to every adversary, including ones with over-budget paths. -/
def Secure (n P : ℕ) (R : I → QReg) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R)))
    (h : Ω → Honest n) (B s : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (a : Adversary n P R), sampledWinWithin μ O h q B s a ≤ bound q

end leanSphincs.QuantumGame.Multi
