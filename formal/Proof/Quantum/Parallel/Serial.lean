module

public import Proof.Quantum.Parallel.Compiler

@[expose] public section

/-!
# The serial expansion of a parallel adversary

`serial P b` replaces each layer `b` of direct calls of a parallel adversary by its `P` scalar
calls on the same register (`compiler P R`), and keeps every signing request and local operation.

* `expand` is the replacement on any program tree, and `serial P b pk = expand (b pk)`. It unfolds
  command by command (`expand_pure`, `expand_primBind`, `expand_queryBind_sign`,
  `expand_queryBind_direct`): a direct layer becomes `callMacro`, which makes exactly the `P`
  scalar calls of the layer and no signing request (`callMacro_charge_direct`,
  `callMacro_charge_signing`, `logSigns_callMacro_bind`).
* `bounded_serial`: `q` layers and `s` signing requests become at most `P * q` scalar direct calls
  and the same `s` signing requests.
* `lawOf_serial`: against any scalar runtime `O`, the expansion has the law of the parallel
  adversary against the runtime `(compiler P R).oracle O` that runs each layer as its calls. For a
  unitary oracle of an action `A`, that is the parallel oracle of `act P A` (`law_serial`,
  `win_serial`, `sampledWin_serial`), hence scalar security at `P * q` calls gives parallel
  security at `q` layers (`secure_of_serial`).

Width `0` is included: each layer then expands to the empty program and costs nothing.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum _root_.Quantum.QuantumComp IPFunctor

variable {I : Type} {P : ℕ} {R : I → QReg}

/-! ## The expansion of a program -/

/-- Replace every direct layer of a program by its scalar calls. -/
noncomputable def expand {X : QReg → Type} {A : QReg}
    (x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg P R)) X A) :
    QuantumComp LocalSig.instruments.{0} (QuantumGame.spec R) X A :=
  (compiler P R).translate x

/-- The serial expansion of a parallel adversary: the same signing requests and local operations,
with each direct layer made as `P` scalar calls. -/
noncomputable def serial (P : ℕ) (b : Adversary P R) : QuantumGame.Adversary R :=
  (compiler P R).compile b

theorem serial_apply (b : Adversary P R) (pk : PK) : serial P b pk = expand (b pk) :=
  rfl

/-- The scalar calls that replace the direct layer `i` on the factor `reg P R i` of `A`. -/
noncomputable def callMacro (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E) :
    QComp (QuantumGame.spec R) A (QReg.of (reg P R i × E)) Unit :=
  (compiler P R).block i E ℓ

theorem callMacro_eq (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E) :
    callMacro i E ℓ = embed (frameBlock (serialPrefix R i P le_rfl) E ℓ) :=
  rfl

section unfold

variable {A B : QReg} {α : Type}

theorem expand_pure (a : α) :
    expand (QuantumComp₂.pure a : QComp (QuantumGame.spec (reg P R)) A A α) =
      QuantumComp₂.pure a :=
  rfl

theorem expand_primBind (o : LocalSig.instruments.{0}.Op A)
    (k : (c : LocalSig.instruments.{0}.Outcome o) →
      QComp (QuantumGame.spec (reg P R)) (LocalSig.instruments.{0}.next o c) B α) :
    expand (QuantumComp₂.primBind o k) = QuantumComp₂.primBind o fun c ↦ expand (k c) :=
  rfl

theorem expand_queryBind_sign (m : Req) (E : QReg) (ℓ : A ≃ U × E)
    (k : Resp → QComp (QuantumGame.spec (reg P R)) (QReg.of (U × E)) B α) :
    expand (QuantumComp₂.queryBind (spec := QuantumGame.spec (reg P R)) (.sign m) E ℓ k) =
      QuantumComp₂.queryBind (spec := QuantumGame.spec R) (.sign m) E ℓ fun r ↦ expand (k r) :=
  rfl

theorem expand_queryBind_direct (i : Fin P → I) (E : QReg) (ℓ : A ≃ reg P R i × E)
    (k : Unit → QComp (QuantumGame.spec (reg P R)) (QReg.of (reg P R i × E)) B α) :
    expand (QuantumComp₂.queryBind (spec := QuantumGame.spec (reg P R)) (.direct i) E ℓ k) =
      (callMacro i E ℓ).bind fun _ ↦ expand (k ()) :=
  (QuantumComp.bind_assoc _ _ _).trans
    (congrArg (QuantumComp.bind _) (funext fun _ ↦ funext fun l ↦ by
      obtain ⟨h, ⟨⟩⟩ := l
      subst h
      rfl))

/-- The expansion commutes with logging the signing requests. -/
theorem logSigns_expand {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u)
    (x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg P R)) X A) (log : Log) :
    logSigns leaf (expand x) log = expand (logSigns leaf x log) :=
  (compiler P R).logSigns_translate leaf x log

/-- **Exact expansion.** Against any scalar runtime, the expansion runs as the program against the
runtime that makes each layer as its scalar calls. -/
theorem run_expand (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) {X : QReg → Type}
    (x : QuantumComp LocalSig.instruments.{0} (QuantumGame.spec (reg P R)) X A) :
    (runtimeOf O sign).run .instruments (expand x) =
      (runtimeOf ((compiler P R).oracle O) sign).run .instruments x :=
  (compiler P R).run_translate O sign x

end unfold

section callMacro

variable (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P R i × E)

/-- A layer makes `P` scalar direct calls. -/
theorem callMacro_charge_direct :
    IFreeM.IsChargeBound (callMacro i E ℓ) (charge direct) P :=
  isChargeBound_embed_direct (isTotalQueryBound_frameBlock ((compiler P R).cost i) E ℓ)

/-- A layer makes no signing request. -/
theorem callMacro_charge_signing :
    IFreeM.IsChargeBound (callMacro i E ℓ) (charge signing) 0 :=
  isChargeBound_embed_signing _ 0

/-- The signing log passes through a layer unchanged. -/
theorem logSigns_callMacro_bind {X Y : QReg → Type} (leaf : ∀ u, X u → Log → Y u)
    (g : ∀ u, QuantumComp₂.Leaf (QReg.of (reg P R i × E)) Unit u →
      QuantumComp LocalSig.instruments.{0} (QuantumGame.spec R) X u) (log : Log) :
    logSigns leaf (QuantumComp.bind (callMacro i E ℓ) g) log =
      QuantumComp.bind (callMacro i E ℓ) fun u z ↦ logSigns leaf (g u z) log :=
  logSigns_embed_bind leaf _ g log

/-- The channel of a layer against any scalar runtime: the serialized calls on the factor
`reg P R i`, framed by `E`, between the relabellings of a call. -/
theorem run₂_callMacro (O : QuantumRuntime (directSpec R)) (sign : Req → Resp) :
    (runtimeOf O sign).run₂ .instruments (callMacro i E ℓ) =
      (SubInstrument.relabel (QuantumRuntime.liftEquiv ℓ O.D)).bind fun _ ↦
        ((O.run₂ .instruments (serialPrefix R i P le_rfl)).frame E).bind fun r ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut (reg P R i) O.D E)).bind fun _ ↦
            SubInstrument.pure r :=
  (run₂_embed O sign _ _).trans (run₂_frameBlock O _ E ℓ)

end callMacro

/-! ## Charges and laws -/

/-- `q` layers and `s` signing requests become at most `P * q` scalar direct calls and `s`
signing requests. -/
theorem bounded_serial {b : Adversary P R} {q s : ℕ} (h : Bounded b q s) :
    QuantumGame.Bounded (serial P b) (P * q) s :=
  (compiler P R).bounded h

/-- Width `0`: the expansion makes no direct call. -/
theorem bounded_serial_zero {b : Adversary 0 R} {q s : ℕ} (h : Bounded b q s) :
    QuantumGame.Bounded (serial 0 b) 0 s := by
  simpa using bounded_serial h

theorem lawOf_serial (O : QuantumRuntime (directSpec R)) (h : Honest) (b : Adversary P R) :
    lawOf O h (serial P b) = lawOf ((compiler P R).oracle O) h b :=
  (compiler P R).lawOf_compile O h b

theorem winOf_serial (O : QuantumRuntime (directSpec R)) (h : Honest) (b : Adversary P R) :
    winOf O h (serial P b) = winOf ((compiler P R).oracle O) h b :=
  (compiler P R).winOf_compile O h b

/-- **Exact serialization of the law.** Against the unitary oracle of any action, the expansion has
the law of the parallel adversary against the pointwise action. -/
theorem law_serial (A : Action R) (h : Honest) (b : Adversary P R) :
    law A h (serial P b) = law (act P A) h b := by
  change lawOf _ h _ = lawOf _ h _
  rw [lawOf_serial, compiler_oracle_unitary]

theorem win_serial (A : Action R) (h : Honest) (b : Adversary P R) :
    win A h (serial P b) = win (act P A) h b := by
  change winOf _ h _ = winOf _ h _
  rw [winOf_serial, compiler_oracle_unitary]

theorem sampledWin_serial {Ω : Type} (μ : Distribution Ω) (A : Ω → Action R)
    (h : Ω → Honest) (b : Adversary P R) :
    QuantumGame.sampledWin μ (fun ω ↦ unitaryOracle (A ω)) h (serial P b) =
      sampledWin μ (fun ω ↦ oracle P (A ω)) h b :=
  ((compiler P R).sampledWin_compile μ _ h b).trans
    (congrArg (fun O ↦ QuantumGame.sampledWin μ O h b)
      (funext fun ω ↦ compiler_oracle_unitary (A ω)))

/-- Scalar security at `P * q` direct calls gives parallel security at `q` layers, with the same
signing limit. -/
theorem secure_of_serial {Ω : Type} {μ : Distribution Ω} {A : Ω → Action R}
    {h : Ω → Honest} {limit : ℕ} {bound : ℕ → ℝ≥0∞}
    (hs : QuantumGame.Secure μ (fun ω ↦ unitaryOracle (A ω)) h limit bound) :
    Secure P R μ (fun ω ↦ oracle P (A ω)) h limit fun q ↦ bound (P * q) :=
  (compiler P R).secure_of_compile hs fun ω ↦ compiler_oracle_unitary (A ω)

end leanSphincs.QuantumGame.Parallel
