module

public import Proof.Quantum.Multi.Compile
public import Proof.Quantum.Parallel.Compiler

@[expose] public section

/-!
# The serial expansion of a multi-user parallel adversary

`serial P b` replaces each direct layer `i` of a multi-user parallel adversary by its `P` scalar
calls on the same register (`Parallel.compiler P R`, unchanged), and keeps every tagged signing
request and every local instrument. The result is a tagged adversary on the scalar direct
registers `taggedSpec n R`.

* `expand` is the replacement on any program tree, and `serial P b pk = expand (b pk)`. It unfolds
  command by command (`expand_pure`, `expand_primBind`, `expand_queryBind_sign`,
  `expand_queryBind_direct`): a direct layer becomes `callMacro`, which makes exactly the `P`
  scalar calls of the layer and no signing request (`callMacro_charge_direct`,
  `callMacro_charge_of_direct`, `logSigns_callMacro_bind`).
* `taggedBounded_serial`: `q` layers become at most `P * q` scalar direct calls, preserving the
  total signing cap `B` and the signing cap `s` on the user selected at each returning leaf.
* `lawOf_serial`: against any scalar runtime `O`, the expansion has the law of the parallel
  adversary against `(Parallel.compiler P R).oracle O`. For the unitary oracle of an action `A`,
  that is the parallel oracle of `Parallel.act P A` (`lawOf_serial_unitary`,
  `winOf_serial_unitary`, `sampledWin_serial`); hence scalar tagged security at `P * q` calls
  gives multi-user parallel security at `q` layers (`secure_of_serial`).

Width `0` is included: each layer then expands to the empty program and costs nothing.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I Ω : Type} {n P : ℕ} {R : I → QReg}

/-! ## The expansion of a program -/

/-- Replace every direct layer of a tagged program by its scalar calls. -/
noncomputable def expand {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (spec n P R) X A) :
    QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X A :=
  Compile.translate (Parallel.compiler P R) x

/-- The serial expansion of a multi-user parallel adversary: the same tagged signing requests and
local operations, with each direct layer made as `P` scalar calls. -/
noncomputable def serial (P : ℕ) (b : Adversary n P R) : TaggedAdversary n R :=
  compile (Parallel.compiler P R) b

theorem serial_apply (b : Adversary n P R) (pk : Fin n → PK) : serial P b pk = expand (b pk) :=
  rfl

/-- The scalar calls that replace the direct layer `i` on the factor `Parallel.reg P R i` of
`A`. -/
noncomputable def callMacro (i : Fin P → I) (E : QReg) {A : QReg}
    (ℓ : A ≃ Parallel.reg P R i × E) :
    QComp (taggedSpec n R) A (QReg.of (Parallel.reg P R i × E)) Unit :=
  Compile.block (Parallel.compiler P R) i E ℓ

theorem callMacro_eq (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ Parallel.reg P R i × E) :
    callMacro (n := n) i E ℓ = embed (frameBlock (Parallel.serialPrefix R i P le_rfl) E ℓ) :=
  rfl

section unfold

variable {A B : QReg} {α : Type}

theorem expand_pure (a : α) :
    expand (QuantumComp₂.pure a : QComp (spec n P R) A A α) = QuantumComp₂.pure a :=
  rfl

theorem expand_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (spec n P R) (LocalSig.instruments.{0}.next o c) B α) :
    expand (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ expand (k c) :=
  rfl

theorem expand_queryBind_sign (u : Fin n) (m : Req) (E : QReg) (ℓ : A ≃ U × E)
    (k : Resp → QComp (spec n P R) (QReg.of (U × E)) B α) :
    expand (QuantumComp₂.queryBind (spec := spec n P R) (.sign u m) E ℓ k) =
      QuantumComp₂.queryBind (spec := taggedSpec n R) (.sign u m) E ℓ fun r ↦ expand (k r) :=
  rfl

theorem expand_queryBind_direct (i : Fin P → I) (E : QReg) (ℓ : A ≃ Parallel.reg P R i × E)
    (k : Unit → QComp (spec n P R) (QReg.of (Parallel.reg P R i × E)) B α) :
    expand (QuantumComp₂.queryBind (spec := spec n P R) (.direct i) E ℓ k) =
      (callMacro i E ℓ).bind fun _ ↦ expand (k ()) :=
  (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
      obtain ⟨h, ⟨⟩⟩ := l
      subst h
      rfl))

/-- The expansion commutes with logging the tagged signing requests. -/
theorem logSigns_expand {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (x : QuantumComp LocalSig.instruments.{0} (spec n P R) X A) (log : Log n) :
    logSigns leaf (expand x) log = expand (logSigns leaf x log) :=
  Compile.logSigns_translate _ leaf x log

/-- **Exact expansion.** Against any scalar runtime and signer, the expansion runs as the program
against the runtime that makes each layer as its scalar calls. -/
theorem run_expand (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp)
    {X : QReg → Type} (x : QuantumComp LocalSig.instruments.{0} (spec n P R) X A) :
    (runtimeOf O sign).run .instruments (expand x) =
      (runtimeOf ((Parallel.compiler P R).oracle O) sign).run .instruments x :=
  Compile.run_translate _ O sign x

end unfold

section callMacro

variable (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ Parallel.reg P R i × E)

/-- A layer makes `P` scalar direct calls. -/
theorem callMacro_charge_direct :
    IFreeM.IsChargeBound (callMacro (n := n) i E ℓ) (charge direct) P :=
  isChargeBound_embed_direct (isTotalQueryBound_frameBlock ((Parallel.compiler P R).cost i) E ℓ)

/-- A layer costs nothing for a charge that ignores direct calls: no total or per-user signing
request. -/
theorem callMacro_charge_of_direct (cost : TaggedPort n I → ℕ) (hc : ∀ b, cost (.direct b) = 0) :
    IFreeM.IsChargeBound (callMacro (n := n) i E ℓ) (charge cost) 0 :=
  isChargeBound_embed_of_direct cost hc _ 0

/-- The tagged signing log passes through a layer unchanged. -/
theorem logSigns_callMacro_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log n → Y u)
    (g : ∀ u, QuantumComp₂.Leaf (QReg.of (Parallel.reg P R i × E)) Unit u →
      QuantumComp LocalSig.instruments.{0} (taggedSpec n R) X u) (log : Log n) :
    logSigns leaf (QuantumComp.bind (callMacro i E ℓ) g) log =
      QuantumComp.bind (callMacro i E ℓ) fun u z ↦ logSigns leaf (g u z) log :=
  logSigns_embed_bind leaf _ g log

/-- The channel of a layer against any scalar runtime: the serialized calls on the factor
`Parallel.reg P R i`, framed by `E`, between the relabellings of a call. -/
theorem run₂_callMacro (O : QuantumRuntime (directSpec R)) (sign : Fin n → Req → Resp) :
    (runtimeOf O sign).run₂ .instruments (callMacro i E ℓ) =
      (SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ O.D)).bind fun _ ↦
        ((O.run₂ .instruments (Parallel.serialPrefix R i P le_rfl)).frame E).bind fun r ↦
          (SubInstrument.relabel
              (QuantumRuntime.queryEquivOut (Parallel.reg P R i) O.D E)).bind fun _ ↦
            SubInstrument.pure r :=
  (run₂_embed O sign _ _).trans (run₂_frameBlock O _ E ℓ)

end callMacro

/-! ## Charges and laws -/

/-- `q` layers become at most `P * q` scalar direct calls, with the same total and target
signing caps. -/
theorem taggedBounded_serial {b : Adversary n P R} {q B s : ℕ} (h : Bounded b q B s) :
    TaggedBounded (serial P b) (P * q) B s :=
  taggedBounded_compile _ h

/-- Width `0`: the expansion makes no direct call. -/
theorem taggedBounded_serial_zero {b : Adversary n 0 R} {q B s : ℕ} (h : Bounded b q B s) :
    TaggedBounded (serial 0 b) 0 B s := by
  simpa using taggedBounded_serial h

theorem lawOf_serial (O : QuantumRuntime (directSpec R)) (h : Honest n) (b : Adversary n P R) :
    lawOf O h (serial P b) = lawOf ((Parallel.compiler P R).oracle O) h b :=
  lawOf_compile _ O h b

theorem winOf_serial (O : QuantumRuntime (directSpec R)) (h : Honest n) (b : Adversary n P R) :
    winOf O h (serial P b) = winOf ((Parallel.compiler P R).oracle O) h b :=
  winOf_compile _ O h b

/-- **Exact serialization of the law.** Against the unitary oracle of any action, the expansion
has the law of the multi-user parallel adversary against the pointwise action. -/
theorem lawOf_serial_unitary (A : Action R) (h : Honest n) (b : Adversary n P R) :
    lawOf (unitaryOracle A) h (serial P b) = lawOf (Parallel.oracle P A) h b := by
  rw [lawOf_serial, Parallel.compiler_oracle_unitary]
  rfl

theorem winOf_serial_unitary (A : Action R) (h : Honest n) (b : Adversary n P R) :
    winOf (unitaryOracle A) h (serial P b) = winOf (Parallel.oracle P A) h b := by
  rw [winOf, winOf, lawOf_serial_unitary]

theorem sampledWin_serial (μ : Distribution Ω) (A : Ω → Action R) (h : Ω → Honest n)
    (b : Adversary n P R) :
    taggedWin μ (fun w ↦ unitaryOracle (A w)) h (serial P b) =
      sampledWin μ (fun w ↦ Parallel.oracle P (A w)) h b :=
  tsum_congr fun w ↦ congrArg (μ.val w * ·) (winOf_serial_unitary (A w) (h w) b)

/-- Scalar tagged security at `P * q` direct calls gives multi-user parallel security at `q`
layers, with the same total and target signing caps. -/
theorem secure_of_serial {μ : Distribution Ω} {A : Ω → Action R} {h : Ω → Honest n}
    {B s : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : TaggedSecure n R μ (fun w ↦ unitaryOracle (A w)) h B s bound) :
    Secure n P R μ (fun w ↦ Parallel.oracle P (A w)) h B s fun q ↦ bound (P * q) :=
  Secure.of_bounded fun q b hb ↦ (sampledWin_serial μ A h b).symm.trans_le
    (hs (P * q) (serial P b) (taggedBounded_serial hb))

end leanSphincs.QuantumGame.Multi
