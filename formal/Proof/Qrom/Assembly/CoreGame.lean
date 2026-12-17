module

public import Proof.Qrom.Assembly.CoreSign
public import Proof.Qrpm.Assembly.CoreRead

@[expose] public section

/-! # The private interface game as one read-port program

At fixed private material `P`, `T`, `R`, the whole game of `Qrom.privateWin` runs over runtime 1's
ports (`hwReadSpec DigestResponse Address M`) as one program `gameQ` that starts on the trivial
register and returns the logged output and the verdict: the honest key generation, every signing
request and the final verification are the actual hash-parametric algorithms of `Spec.Gen`, with
each Keccak call at `x` answered by a classical read of `H` at `address x` (SHAKE from `T`, the
112-byte PRF_msg calls from `R`, as in `Private.detached`); the adversary's direct calls go to the
sponge port `h`.

Against fixed functions (`spongeFnReadRuntime t W₀ m₀`, any classical data) the returned verdict
and output have exactly the law of the private game at `H = (overwrite W₀ t).1`
(`evalDist₂_gameQ`): the winning mass of `gameQ` is `win (hAct H) (detached p (publicH H) P T R) b`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Qrom QuantumBridge IPFunctor Matrix
  Stopped Spec Private MeasureTheory
open Qrpm.Core (Prog Lifts HashLifts compile readsFrom_compile)
open scoped Kronecker

/-- The bytes of a digest answer, as `publicH` reads them. -/
def digestBytes (y : DigestResponse) : Bytes := bytesLE 32 ((bitsEquiv 256).symm y)

/-- The hashes of `Private.detached` as adaptive calls of `H` at hash inputs: Keccak by a call at
the input (PRF_msg's 112-byte inputs from `R`), SHAKE from the private table `T`. -/
def progHashes (P : Word) (T : Table) (R : Bases) : Hashes (Prog Bytes DigestResponse) where
  keccak256 x := if x.length = 112 then Pure.pure (withBases (fun _ ↦ []) R x)
    else digestBytes <$> Prog.query x
  shake256 x n := Pure.pure (expansion P zeros T x n)

/-- The call hashes evaluate to the hashes of `Private.detached` at `publicH H`. -/
theorem hashLifts (H : Digests) (P : Word) (T : Table) (R : Bases) :
    HashLifts (fun x ↦ H (address x)) (progHashes P T R)
      (hashes (withBases (publicH H) R) P zeros T) where
  keccak256 x := by
    by_cases hx : x.length = 112
    · change (if x.length = 112 then Pure.pure (withBases (fun _ ↦ []) R x)
          else digestBytes <$> Prog.query x).eval _ = withBases (publicH H) R x
      rw [ite_eq_left hx]
      change withBases (fun _ ↦ []) R x = withBases (publicH H) R x
      unfold withBases
      rw [dite_eq_left hx, dite_eq_left hx]
    · change (if x.length = 112 then Pure.pure (withBases (fun _ ↦ []) R x)
          else digestBytes <$> Prog.query x).eval _ = withBases (publicH H) R x
      rw [ite_eq_right hx]
      change digestBytes (H (address x)) = withBases (publicH H) R x
      unfold withBases
      rw [dite_eq_right hx]
      rfl
  shake256 _ _ := rfl

variable {M : Type} [Fintype M] [DecidableEq M]

/-- One classical read of `H` at the address of a hash input, keeping the memory. -/
noncomputable def hcall (B : QReg) (x : Bytes) : QComp (Rd M) B B DigestResponse :=
  (readCall (.readH (address x) (keepUpd (address x))) B).map fun r ↦ r.1.getD 0

variable (t : (Address → DigestResponse) × (DigestResponse → Address) × (DigestResponse → Address))
  (W₀ : Hw DigestResponse Address) (m₀ : M)

/-- A read returns the value of `overwrite W t` at the address and keeps the block. -/
theorem readsFrom_hcall (W : Hw DigestResponse Address) (m : M) (B : QReg) (x : Bytes) :
    ReadsFrom t W₀ m₀ W m m (hcall B x) ((overwrite W t).1 (address x)) :=
  (readsFrom_readCall (t := t) (W₀ := W₀) (m₀ := m₀) (W := W) m
    (.readH (address x) (keepUpd (address x))) B).map _

/-- **A compiled honest algorithm returns its `Id` value with certainty.** -/
theorem readsFrom_compile_lifts {α : Type} (B : QReg)
    {x : Prog Bytes DigestResponse α} {y : Id α}
    (h : Lifts (fun z ↦ (overwrite W₀ t).1 (address z)) x y) :
    ReadsFrom t W₀ m₀ W₀ m₀ m₀ (compile (hcall (M := M) B) x) (Id.run y) := by
  rw [← h]
  exact readsFrom_compile _ _ (fun q ↦ readsFrom_hcall t W₀ m₀ W₀ m₀ B q) x

/-- **The private game as one read-port program.** Honest key generation, the adversary with its
signing requests answered by the honest signer, and the final verification. -/
noncomputable def gameQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) :
    QComp (Rd M) U U (Output × Bool) :=
  QuantumComp₂.bind (compile (hcall U) (Spec.Gen.keygen (progHashes P T R) zeros.toList p.b))
    fun k ↦ QuantumComp₂.bind
      (readSigns (fun m B ↦ compile (hcall B) (Spec.Gen.sign (progHashes P T R) k.2 m.toList))
        (logged (b k.1)) : QComp (Rd M) U U Output) fun o ↦
        QuantumComp₂.map (fun v ↦ (o, v))
          (compile (hcall U) (Spec.Gen.verify (progHashes P T R) k.1 o.1.1.toList o.1.2))

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M' : Type} [Fintype M'] [DecidableEq M']

/-- The block embedding is trace preserving. -/
theorem isTP_blockAt (W : Hw X Z) (m : M') : (blockAt W m).IsTP := by
  refine MatrixMap.isTP_conj ?_
  ext ⟨⟩ ⟨⟩
  simp [blockCol, rowAt, Matrix.mul_apply, conjTranspose_apply]

/-- The block embedding sends the trivial initial state to the basis state of the block. -/
theorem blockAt_init (W : Hw X Z) (m : M') :
    blockAt W m (SubState.basis ()).matrix =
      (SubState.basis (((), W, m) : Unit × Hw X Z × M')).matrix := by
  ext a b
  simp only [blockAt, MatrixMap.conj_apply, blockCol, SubState.basis]
  by_cases ha : a = ((), W, m) <;> by_cases hb : b = ((), W, m) <;>
    simp [rowAt, Matrix.mul_apply, conjTranspose_apply, ha, hb, eq_comm]

variable {s₁ s₂ : QuantumOracleSpec.{0, 0}} {R₁ : QuantumRuntime s₁} {R₂ : QuantumRuntime s₂}
  {A B : QReg} {α : Type}

/-- **Intertwined programs have equal laws.** -/
theorem evalDist₂_eq_of_intertwines [MeasurableSpace α] (V : MatrixMap R₁.D R₂.D) (hV : V.IsTP)
    (hinit : V R₁.init.matrix = R₂.init.matrix) (x₁ : QComp s₁ A B α) (x₂ : QComp s₂ A B α)
    (h : DSubInstrument.Intertwines (V.amplifyLeft A) (fun _ ↦ V.amplifyLeft B)
      (R₁.run₂ .instruments x₁) (R₂.run₂ .instruments x₂)) (ρ : SubState A) :
    R₂.evalDist₂ .instruments x₂ ρ = R₁.evalDist₂ .instruments x₁ ρ := by
  refine DSubInstrument.outcomeMeasure_congr fun a ↦ ?_
  change ((R₂.run₂ .instruments x₂).branch a (ρ.matrix ⊗ₖ R₂.init.matrix)).trace =
    ((R₁.run₂ .instruments x₁).branch a (ρ.matrix ⊗ₖ R₁.init.matrix)).trace
  rw [← hinit, ← MatrixMap.amplifyLeft_kronecker, ← LinearMap.comp_apply, h a,
    LinearMap.comp_apply, ← MatrixMap.trace_traceRight, ← LinearMap.comp_apply,
    MatrixMap.traceRight_comp_amplifyLeft hV, MatrixMap.trace_traceRight]

end generic

section detached

variable (p : Profile) (H : Hash) (P : Word) (T : Table) (R : Bases)

theorem detached_pk : (detached p H P T R).pk =
    (Id.run (Spec.Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b)).1 := by
  simp only [detached, middle, honest]

theorem detached_sign : (detached p H P T R).sign = fun m ↦
    Id.run (Spec.Gen.sign (hashes (withBases H R) P zeros T)
      (Id.run (Spec.Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b)).2
        m.toList) := by
  simp only [detached, middle, honest]

theorem detached_verify : (detached p H P T R).verify = fun f ↦
    Id.run (Spec.Gen.verify (hashes (withBases H R) P zeros T)
      (Id.run (Spec.Gen.keygen (hashes (withBases H R) P zeros T) zeros.toList p.b)).1
        f.1.toList f.2) := by
  simp only [detached, middle, honest]

end detached

/-- **The game program intertwines with the private game against fixed functions.** The
reference program is the adversary against the oracle of `(overwrite W₀ t).1` and the honest
signer, with the honest verdict appended. -/
theorem intertwines_gameQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) :
    DSubInstrument.Intertwines ((blockAt (M := M) W₀ m₀).amplifyLeft U)
      (fun _ ↦ (blockAt (M := M) W₀ m₀).amplifyLeft U)
      ((runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1))
          (fun m ↦ Id.run (Spec.Gen.sign (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).2 m.toList))).run₂ .instruments
        (QuantumComp₂.map (fun o ↦ (o, Id.run (Spec.Gen.verify (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).1 o.1.1.toList o.1.2)))
          (logged (b (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).1))))
      ((spongeFnReadRuntime DigestResponse Address t W₀ m₀).run₂ .instruments
        (gameQ (M := M) p b P T R)) := by
  have hl := hashLifts (overwrite W₀ t).1 P T R
  have hk := ReadsFrom.intertwines t W₀ m₀ (readsFrom_compile_lifts t W₀ m₀ U
    (Qrpm.Core.Gen.lifts_keygen hl zeros.toList p.b))
  let F : Bytes × SecretKey → SubInstrument (U × Unit) (U × Unit) (Output × Bool) := fun k ↦
    ((runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1)) fun m ↦
      Id.run (Spec.Gen.sign (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) k.2 m.toList)).run₂ .instruments (logged (b k.1))).bind fun o ↦
        (SubInstrument.pure (Id.run (Spec.Gen.verify (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) k.1 o.1.1.toList o.1.2)) :
          SubInstrument (U × Unit) (U × Unit) Bool).bind fun v ↦ SubInstrument.pure (o, v)
  have hL : (runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1))
          (fun m ↦ Id.run (Spec.Gen.sign (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).2 m.toList))).run₂ .instruments
        (QuantumComp₂.map (fun o ↦ (o, Id.run (Spec.Gen.verify (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).1 o.1.1.toList o.1.2)))
          (logged (b (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)).1))) =
      (SubInstrument.pure (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T) zeros.toList p.b)) : SubInstrument (U × Unit) (U × Unit) _).bind F := by
    rw [SubInstrument.pure_bind, QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
    simp only [F, SubInstrument.pure_bind]
    rfl
  rw [hL, gameQ]
  erw [QuantumRuntime.run₂_bind]
  refine hk.bind fun k ↦ ?_
  erw [QuantumRuntime.run₂_bind]
  refine (intertwines_readSigns t W₀ m₀ _ _ (fun m B ↦ readsFrom_compile_lifts t W₀ m₀ B
    (Qrpm.Core.Gen.lifts_sign hl k.2 m.toList)) (logged (b k.1))).bind fun o ↦ ?_
  erw [QuantumRuntime.run₂_map, SubInstrument.map_eq_bind_pure]
  exact (ReadsFrom.intertwines t W₀ m₀ (readsFrom_compile_lifts t W₀ m₀ U
    (Qrpm.Core.Gen.lifts_verify hl k.1 o.1.1.toList o.1.2))).bind fun v ↦
      DSubInstrument.Intertwines.ret (fun _ ↦ (blockAt (M := M) W₀ m₀).amplifyLeft U) (o, v)

/-- **The private game is the game program against fixed functions.** Its winning mass is the
mass of the outputs with verdict `true` that are fresh. -/
theorem evalDist₂_gameQ (p : Profile) (b : Adversary OnlyH) (P : Word) (T : Table) (R : Bases) :
    letI : MeasurableSpace (Output × Bool) := ⊤
    (spongeFnReadRuntime DigestResponse Address t W₀ m₀).evalDist₂ .instruments
        (gameQ (M := M) p b P T R) (SubState.basis ()) {z | z.2 = true ∧ fresh z.1} =
      win (hAct (overwrite W₀ t).1) (detached p (publicH (overwrite W₀ t).1) P T R) b := by
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let _ : MeasurableSpace Output := ⊤
  refine (congrArg (fun μ : Measure (Output × Bool) ↦ μ {z | z.2 = true ∧ fresh z.1})
    (evalDist₂_eq_of_intertwines
      (R₁ := runtimeOf (unitaryOracle (hAct (overwrite W₀ t).1)) fun m ↦
        Id.run (Spec.Gen.sign (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T)
          (Id.run (Spec.Gen.keygen (hashes (withBases (publicH (overwrite W₀ t).1) R) P zeros T)
            zeros.toList p.b)).2 m.toList))
      (R₂ := spongeFnReadRuntime DigestResponse Address t W₀ m₀)
      (blockAt (M := M) W₀ m₀) (isTP_blockAt W₀ m₀)
      (blockAt_init W₀ m₀) _ _ (intertwines_gameQ t W₀ m₀ p b P T R) (SubState.basis ()))).trans ?_
  unfold win winOf lawOf wins
  rw [detached_sign, detached_pk, detached_verify]
  unfold QuantumRuntime.evalDist₂
  rw [QuantumRuntime.run₂_map, SubInstrument.outcomeMeasure_map_eq_map measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  rfl

end leanSphincs.QuantumGame.Qrom.Assembly
