module

public import Scheme.Spec
public import VCVio.Quantum.Oracle.Model

/-!
# Programs and exact path counters

This file belongs to the proof-internal reformulation of `Model/Quantum/SufCma.lean`.
`ModelBridge` proves equivalence for the coherent permutation experiment. These definitions
are not part of the security model.
-/

@[expose] public section

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame

open Spec _root_.Quantum

/-!
## Counting the commands of a quantum program

Two charges `c` and `d` on the commands of programs over instruments, such as the direct calls and
the signing requests. `countFrom` records both totals at the leaf of each path. `countBy` counts
from `(0, 0)` on a program with a fixed final register. Counting changes only the leaves: the
commands, their registers and the responses passed to each continuation are unchanged.
-/

section

variable {spec : QuantumOracleSpec.{0, 0}}

/-- The command functor of programs over instruments. -/
abbrev Cmds (spec : QuantumOracleSpec.{0, 0}) :=
  QuantumComp.toIPFunctor LocalSig.instruments.{0} spec

/-- A charge on the commands of programs over instruments. -/
abbrev Charge (spec : QuantumOracleSpec.{0, 0}) :=
  (A : QReg) → (Cmds spec).A A → ℕ

/-- Count both charges from `n` along every path, and pass the totals to the leaf. -/
def countFrom (c d : Charge spec) {X Y : QReg → Type} (leaf : ∀ u, X u → ℕ × ℕ → Y u) :
    {A : QReg} → IFreeM (Cmds spec) X A → ℕ × ℕ → IFreeM (Cmds spec) Y A
  | _, .pure x, n => .pure (leaf _ x n)
  | _, .liftBind a k, n =>
      .liftBind a fun b ↦ countFrom c d leaf (k b) (n.1 + c _ a, n.2 + d _ a)

/-- The leaf of a counted program on a fixed final register. -/
abbrev countLeaf {B : QReg} {α : Type} (u : QReg) (l : QuantumComp₂.Leaf B α u) (n : ℕ × ℕ) :
    QuantumComp₂.Leaf B (α × ℕ × ℕ) u :=
  ⟨l.1, (l.2, n)⟩

/-- A program on a fixed final register that also returns the totals of `c` and `d` on its path. -/
def countBy (c d : Charge spec) {A B : QReg} {α : Type} (x : QComp spec A B α) :
    QComp spec A B (α × ℕ × ℕ) :=
  countFrom c d countLeaf x (0, 0)

end

/-! ## The signing transcript and the winning event -/

abbrev Seed := Vector UInt8 32
abbrev PK := Bytes
abbrev Req := Vector UInt8 MSG_LEN
abbrev Resp := Option Bytes
/-- A message and the exact signature bytes offered for verification. -/
abbrev Forgery := Req × Bytes
/-- One entry per signing attempt, including repeated requests and failures. -/
abbrev Log := List (Req × Resp)
abbrev Output := Forgery × Log
/-- A register with one basis state, carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

abbrev F := Forgery
abbrev U := UnitRegister

/-- A direct quantum call of port `i` or a classical request to sign `m`. -/
inductive Port (I : Type) where
  | direct (i : I)
  | sign (m : Req)

variable {I : Type} (R : I → QReg)

/-- The direct interface, before adding the classical signing port. -/
@[reducible] def directSpec : QuantumOracleSpec.{0,0} where
  Port := I
  In := R
  Out := R
  Result _ := Unit

@[reducible] def spec : QuantumOracleSpec.{0,0} where
  Port := Port I
  In | .direct i => R i | .sign _ => UnitRegister
  Out | .direct i => R i | .sign _ => UnitRegister
  Result | .direct _ => Unit | .sign _ => Resp

/-- Given the public key, use local operations and oracle calls to produce a forgery. -/
abbrev Adversary := PK → QComp (spec R) UnitRegister UnitRegister Forgery
abbrev Action := ∀ i, Equiv.Perm (R i)

variable {R}

def direct : Port I → ℕ | .direct _ => 1 | .sign _ => 0
def signing : Port I → ℕ | .direct _ => 0 | .sign _ => 1

def charge (cost : Port I → ℕ) (A : QReg) : QuantumComp.Cmd .instruments (spec R) A → ℕ
  | .prim _ => 0
  | .query i _ _ => cost i

/-- Syntactic budgets on every path of the program tree, an invariant used by reductions. The
security notion `Secure` tests the counts on each run instead. -/
def Bounded (a : Adversary R) (q s : ℕ) : Prop :=
  ∀ pk, IFreeM.IsChargeBound (a pk) (charge direct) q ∧
    IFreeM.IsChargeBound (a pk) (charge signing) s

def logAfter {A : QReg} : (c : QuantumComp.Cmd .instruments (spec R) A) → c.Resp → Log → Log
  | .query (.sign m) _ _, b, log => log ++ [(m,b.down)]
  | _, _, log => log

def logSigns {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u) :
    {A : QReg} → IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) X A → Log →
    IFreeM (QuantumComp.toIPFunctor .instruments (spec R)) Y A
  | _, .pure x, log => .pure (leaf _ x log)
  | _, .liftBind c k, log => .liftBind c fun b ↦ logSigns leaf (k b) (logAfter c b log)

def logged {A B : QReg} {α : Type} (x : QComp (spec R) A B α) : QComp (spec R) A B (α × Log) :=
  logSigns (fun _ l log ↦ ⟨l.1, (l.2, log)⟩) x []

/-- The program that also returns its numbers of direct calls and signing requests. -/
def counted {A B : QReg} {α : Type} (x : QComp (spec R) A B α) :
    QComp (spec R) A B (α × ℕ × ℕ) :=
  countBy (charge direct) (charge signing) x

/-- The honest algorithms at one fixed key and oracle, shared by all calls of the run. -/
structure Honest where
  pk : PK
  sign : Req → Resp
  verify : Forgery → Bool

/-- Only an identical successful signing response on the same message blocks the forgery. -/
def fresh (o : Output) : Prop :=
  let message := o.1.1
  let signature := o.1.2
  let transcript := o.2
  (message, some signature) ∉ transcript

def wins (h : Honest) (o : Output) : Prop :=
  let forgery := o.1
  h.verify forgery = true ∧ fresh o

/-- The same private oracle register survives every command, including failed signatures. -/
noncomputable def runtimeOf (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) :
    QuantumRuntime (spec R) where
  D := O.D
  init := O.init
  step
    | .direct i => O.step i
    | .sign m => (SubInstrument.pure (sign m) : SubInstrument Unit Unit Resp).frame O.D

noncomputable def lawOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) :
    @MeasureTheory.Measure Output ⊤ :=
  letI : MeasurableSpace Output := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (logged (a h.pk)) (SubState.basis ())

noncomputable def winOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) : ℝ≥0∞ :=
  lawOf O h a {o | wins h o}

/-- An output with the numbers of direct calls and signing requests on its path. -/
abbrev GameResult := Output × ℕ × ℕ
abbrev CountedOutput := GameResult

def resultOutput (result : GameResult) : Output := result.1
/-- Direct oracle calls, or rounds for a parallel adversary. -/
def directCount (result : GameResult) : ℕ := result.2.1
/-- Signing requests, whether or not the signer returned a signature. -/
def signCount (result : GameResult) : ℕ := result.2.2

/-- The joint law of the output and the numbers of direct calls and signing requests on its path,
from the same run as `lawOf`. -/
noncomputable def countLawOf (O : QuantumRuntime (directSpec R)) (h : Honest) (a : Adversary R) :
    @MeasureTheory.Measure GameResult ⊤ :=
  letI : MeasurableSpace GameResult := ⊤
  (runtimeOf O h.sign).evalDist₂ .instruments (counted (logged (a h.pk))) (SubState.basis ())

/-- A fresh verifying forgery after at most `q` direct calls and `s` signing requests. -/
def winsWithin (h : Honest) (q s : ℕ) (result : GameResult) : Prop :=
  wins h (resultOutput result) ∧ directCount result ≤ q ∧ signCount result ≤ s

/-- The unconditional mass of the paths that win within the budgets. -/
noncomputable def winWithin (O : QuantumRuntime (directSpec R)) (h : Honest) (q s : ℕ)
    (a : Adversary R) : ℝ≥0∞ :=
  countLawOf O h a {o | winsWithin h q s o}

/-- Sample once. Indexing the distribution by a latent world lets the honest algorithms
use the very same primitive without giving that index to the adversary. -/
abbrev Distribution (Ω : Type) := {w : Ω → ℝ≥0∞ // ∑' ω, w ω = 1}

noncomputable def sampledWin {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) (a : Adversary R) : ℝ≥0∞ :=
  ∑' ω, μ.val ω * winOf (O ω) (h ω) a

noncomputable def sampledWinWithin {Ω : Type} (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest) (q s : ℕ) (a : Adversary R) :
    ℝ≥0∞ :=
  ∑' ω, μ.val ω * winWithin (O ω) (h ω) q s a

/-- For every budget `q` of direct calls and every adversary, the mass of its winning paths with at
most `q` direct calls and at most `limit` signing requests is at most `bound q`. -/
def Secure {Ω : Type} (μ : Distribution Ω) (O : Ω → QuantumRuntime (directSpec R))
    (h : Ω → Honest) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (q : ℕ) (a : Adversary R), sampledWinWithin μ O h q limit a ≤ bound q

noncomputable def unitaryOracle (act : Action R) : QuantumRuntime (directSpec R) where
  D := UnitRegister
  init := SubState.basis ()
  step i := (SubInstrument.relabel (act i)).frame Unit

noncomputable def runtime (act : Action R) := runtimeOf (unitaryOracle act)
noncomputable def law (act : Action R) := lawOf (unitaryOracle act)
noncomputable def win (act : Action R) := winOf (unitaryOracle act)
noncomputable def countLaw (act : Action R) := countLawOf (unitaryOracle act)

noncomputable def avg {T : Type} [Fintype T] (f : T → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card T : ℝ≥0∞)⁻¹ * ∑ t, f t

end leanSphincs.QuantumGame

/-! ## Parallel layers -/

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum

variable {I Ω : Type}

abbrev Port (P : ℕ) (I : Type) := QuantumGame.Port (Fin P → I)

/-- One register for the whole layer. The caller retains a joint workspace, but has
no continuation between the slots. An empty layer has the singleton register. -/
abbrev reg (P : ℕ) (R : I → QReg) (b : Fin P → I) : QReg :=
  QReg.of ((j : Fin P) → R (b j))

abbrev spec (P : ℕ) (R : I → QReg) := QuantumGame.spec (reg P R)
abbrev Adversary (P : ℕ) (R : I → QReg) := QuantumGame.Adversary (reg P R)
abbrev Honest := QuantumGame.Honest

variable {P : ℕ} {R : I → QReg}

/-- Each direct command costs one layer; signing retains its separate scalar charge. -/
abbrev Bounded (a : Adversary P R) (q s : ℕ) : Prop := QuantumGame.Bounded a q s

def act (P : ℕ) (A : QuantumGame.Action R) : QuantumGame.Action (reg P R) :=
  fun b => Equiv.piCongrRight fun j => A (b j)

noncomputable def oracle (P : ℕ) (A : QuantumGame.Action R) :
    QuantumRuntime (directSpec (reg P R)) := unitaryOracle (act P A)

noncomputable def sampledWin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (a : Adversary P R) : ℝ≥0∞ :=
  QuantumGame.sampledWin μ O h a

/-- The winning mass within `q` direct layers and `s` signing requests. -/
noncomputable def sampledWinWithin (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (q s : ℕ) (a : Adversary P R) : ℝ≥0∞ :=
  QuantumGame.sampledWinWithin μ O h q s a

def Secure (P : ℕ) (R : I → QReg) (μ : Distribution Ω)
    (O : Ω → QuantumRuntime (directSpec (reg P R)))
    (h : Ω → Honest) (s : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  QuantumGame.Secure μ O h s bound

end leanSphincs.QuantumGame.Parallel
