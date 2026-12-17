module

public import Proof.Qrpm.Assembly.CoreProg
public import Proof.Quantum.Stopped.PortRead

@[expose] public section

/-! # Classical programs as read-port programs

`compile call x` runs a `Prog Q A` program over runtime 1's ports (`hwReadSpec X Z M`) beside a
workspace `B`, answering each classical call `q` by the read-port program `call q`. If every
`call q` returns `φ q` with certainty on the block `((), W, m)` and keeps it
(`Stopped.ReadsFrom`), so does the whole program, with the value `x.eval φ`
(`readsFrom_compile`). With `CoreProg.Gen.lifts_*` this runs the hash-parametric algorithms
through read ports, with their `Id` values. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open _root_.Quantum _root_.Quantum.Sponge Stopped IPFunctor

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M] {B : QReg} {Q A α : Type}

/-- Answer each classical call by a read-port program. -/
noncomputable def compile (call : Q → QComp (hwReadSpec X Z M) B B A) :
    Prog Q A α → QComp (hwReadSpec X Z M) B B α
  | .pure a => QuantumComp₂.pure a
  | .call q k => (call q).bind fun r ↦ compile call (k r)

/-- At most `n` classical calls along every path. -/
def Within : Prog Q A α → ℕ → Prop
  | .pure _, _ => True
  | .call _ _, 0 => False
  | .call _ k, n + 1 => ∀ a, Within (k a) n

/-- The calls of a compiled program: `n` per classical call along every path. -/
theorem isChargeBound_compile (call : Q → QComp (hwReadSpec X Z M) B B A)
    (κ : (hwReadSpec X Z M).Port → ℕ) {n : ℕ}
    (hc : ∀ q, IFreeM.IsChargeBound (call q) (portCharge κ) n) :
    ∀ (x : Prog Q A α) (d : ℕ), Within x d →
      IFreeM.IsChargeBound (compile call x) (portCharge κ) (n * d)
  | .pure _, _, _ => IFreeM.isChargeBound_pure _ _
  | .call _ _, 0, h => h.elim
  | .call q k, d + 1, h =>
    IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (hc q)
      fun r ↦ isChargeBound_compile call κ hc (k r) d (h r))
      (by rw [Nat.mul_succ, Nat.add_comm])

variable [AddCommGroup X] [AddCommGroup Z]

/-- **A compiled program returns its value with certainty** when every call does, from any
workspace state beside the block `((), W, m)`, which it keeps. -/
theorem readsFrom_compile {t : (Z → X) × (X → Z) × (X → Z)} {W₀ W : Hw X Z} {m₀ m : M}
    (call : Q → QComp (hwReadSpec X Z M) B B A) (φ : Q → A)
    (hc : ∀ q, ReadsFrom t W₀ m₀ W m m (call q) (φ q)) :
    ∀ x : Prog Q A α, ReadsFrom t W₀ m₀ W m m (compile call x) (x.eval φ)
  | .pure a => readsFrom_pure m a
  | .call q k => (hc q).bind (readsFrom_compile call φ hc (k (φ q)))

end leanSphincs.QuantumGame.Qrpm.Core
