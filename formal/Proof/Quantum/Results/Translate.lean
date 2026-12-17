module

public import Proof.Quantum.Results.Pack
import Proof.Quantum.Games.Direct
import Proof.Quantum.Width.Block

/-!
# Counted runs of the multi-user parallel permutation game

The model and the sponge proof use different coordinates for the same permutation.
Each model call uses one parallel layer in the proof. A local relabelling restores the
model's coordinates before the adversary continues. Signing calls expose the user and
message as separate port arguments. Packing the result makes the same change to each
log entry and records the length of the log as the total number of signing attempts.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open _root_.Quantum IPFunctor MeasureTheory QuantumBridge
open scoped Model.Quantum

variable {n P : ℕ}

/-- Lane-wise XOR on a full state becomes addition in the sponge proof's coordinates. -/
private theorem keccakStateEquiv_xor (x y : Model.KeccakState) :
    keccakStateEquiv (x.zipWith (· ^^^ ·) y) = keccakStateEquiv x + keccakStateEquiv y := by
  have lane (i : ℕ) (hi : i < 25) :
      Keccak.lane (x.zipWith (· ^^^ ·) y) i = Keccak.lane x i ^^^ Keccak.lane y i := by
    simp only [lane_eq_getElem _ i hi, Vector.getElem_zipWith]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  all_goals
    change laneEquiv (Keccak.lane (x.zipWith (· ^^^ ·) y) _) _ = _
    rw [lane _ (by omega), laneEquiv_xor]
    rfl

/-- Use the sponge proof's bit coordinates for both registers in each slot. -/
def layerEquiv (P : ℕ) :
    (Model.Quantum.QuantumPermutationOracles P).In () ≃ Parallel.reg P Parallel.RpmC (fun _ ↦ ()) :=
  Equiv.piCongrRight fun _ ↦
    (Equiv.refl Bool).prodCongr (keccakStateEquiv.prodCongr keccakStateEquiv)

private theorem layerEquiv_oracle (σ : Equiv.Perm Model.KeccakState)
    (s : Fin P → Model.Quantum.Slot) :
    layerEquiv P (Model.Quantum.permutationOracle P σ s) =
      Parallel.act P (Choice.choiceAct (Choice.rpmSplit _) (rpmAction σ)) (fun _ ↦ ())
        (layerEquiv P s) := by
  funext i
  rcases h : s i with ⟨_ | _, x, y⟩ <;>
    simp [layerEquiv, Model.Quantum.permutationOracle, Parallel.act, h, Choice.choiceAct,
      Choice.perm, Choice.rpmSplit, Equiv.boolProdEquivSum, rpmAction, rpmAct, oracleEquiv,
      keccakStateEquiv_xor]

/-- Expose the input layout separately so that the call itself uses the identity layout. -/
private theorem query_layout {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    (i : spec.Port) {A E : QReg} (ℓ : A ≃ spec.In i × E) :
    R.queryStep (A := A) i E ℓ = ((SubInstrument.relabel ℓ).frame R.D).bind fun _ ↦
      R.queryStep (A := QReg.of (spec.In i × E)) i E (Equiv.refl _) := by
  conv_rhs =>
    rw [QuantumRuntime.queryStep, SubInstrument.frame_relabel,
      ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel]
  rfl

/-- Restore the model's register after one parallel query, leaving the workspace alone. -/
noncomputable def decode {C D : QReg} (f : C ≃ D) (E : QReg) :
    SubInstrument (D × E) (C × E) Unit :=
  SubInstrument.relabel (f.symm.prodCongr (Equiv.refl E))

/-- A change of basis on the query register can be folded into the input layout.
Undoing it after the call restores the original output layout, including the workspace. -/
private theorem direct_step {A E C D : QReg} (e : A ≃ C × E) (f : C ≃ D)
    {σ : Equiv.Perm C} {τ : Equiv.Perm D} (comm : ∀ s, f (σ s) = τ (f s)) :
    (unitaryOracle (R := fun _ : Unit ↦ C) (fun _ ↦ σ)).queryStep (A := A) () E e =
      ((unitaryOracle (R := fun _ : Unit ↦ D) (fun _ ↦ τ)).queryStep (A := A) () E
        (e.trans (f.prodCongr (Equiv.refl E)))).bind fun _ ↦
        (decode f E).frame Unit := by
  have step {B : QReg} (ℓ : A ≃ B × E) (π : Equiv.Perm B) :
      (unitaryOracle (R := fun _ : Unit ↦ B) (fun _ ↦ π)).queryStep (A := A) () E ℓ =
        (SubInstrument.relabel (ℓ.trans (π.prodCongr (Equiv.refl E)))).frame Unit := by
    erw [query_layout, Width.queryStep_unitaryOracle, SubInstrument.frame_relabel,
      SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
    rfl
  erw [step, step, decode, ← SubInstrument.frame_bind, SubInstrument.relabel_bind_relabel]
  refine congrArg (fun z : A ≃ C × E ↦ (SubInstrument.relabel z).frame Unit) (Equiv.ext fun a ↦ ?_)
  exact Prod.ext (f.eq_symm_apply.mpr (comm (e a).1)) rfl

/-- Keep each local operation and signing call. Encode the query as part of the input
layout and decode the reply with a local operation. -/
noncomputable def translateProgram {B : QReg} {α : Type} :
    {A : QReg} → QComp (Model.Quantum.QuantumPermutationOracles P +
      Model.Quantum.SigningOracle n Req Spec.Bytes) A B α →
      QComp (Multi.spec n P Parallel.RpmC) A B α
  | _, .pure x => .pure x
  | _, .liftBind (.prim op) k => .liftBind (.prim op) fun b ↦ translateProgram (k b)
  | _, .liftBind (.query (.inl _) E e) k =>
      .liftBind (.query (.direct fun _ ↦ ()) E
        (e.trans ((layerEquiv P).prodCongr (Equiv.refl E)))) fun b ↦
          (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
            (decode (layerEquiv P) E)).bind fun _ ↦ translateProgram (k b)
  | _, .liftBind (.query (.inr m) E e) k =>
      .liftBind (.query (.sign m.1 m.2) E e) fun b ↦ translateProgram (k b)

/-- Give the adversary the same public keys, with one direct port per parallel layer. -/
noncomputable def translate (a : Model.Quantum.Adversary n P PK Req Spec.Bytes) :
    Multi.Adversary n P Parallel.RpmC :=
  fun pk ↦ translateProgram (a pk)

private noncomputable def proofRuntime (P : ℕ) (w : Multi.PermWorld n) (h : Multi.Honest n) :=
  Multi.runtimeOf (Multi.choicePermutations P w) (fun u ↦ (h u).sign)

private abbrev Program (n P : ℕ) (A : QReg) :=
  QComp (Model.Quantum.QuantumPermutationOracles P + Model.Quantum.SigningOracle n Req Spec.Bytes)
    A UnitRegister (Multi.Forgery n)

private noncomputable def record {A : QReg} (x : Program n P A) (log : RawLog n) (calls : ℕ) :
    QComp (Multi.spec n P Parallel.RpmC) A UnitRegister (Multi.GameResult n) :=
  countFrom (Multi.charge Multi.direct) (Multi.charge Multi.signing) countLeaf
    (Multi.logSigns (fun _ l t ↦ ⟨l.1, (l.2, t)⟩) (translateProgram x)
      (log.map fun e ↦ (e.1.1, e.1.2, e.2))) (calls, log.length)

private theorem bind_reply {A E : QReg} {α : Type} (e : A ≃ U × E) (answer : Resp)
    (k : Resp → SubInstrument ((U × E) × Unit) (Unit × Unit) α) :
    ((reply e answer).frame Unit).bind k =
      ((SubInstrument.relabel e).frame Unit).bind (fun _ ↦ k answer) := by
  rw [reply, SubInstrument.frame_bind, SubInstrument.bind_assoc,
    SubInstrument.frame_pure, SubInstrument.pure_bind]

variable (p : Spec.Profile) (w : Multi.PermWorld n) (h : Multi.Honest n)
  (sk : Fin n → Spec.SecretKey)
  (hs : ∀ (A : QReg) (u : Fin n) (m : Req),
    (Model.Quantum.permutationRuntime P w.1).run₂ .instruments
      (Model.Quantum.runClassical (B := A) ((Spec.scheme p).sign (sk u) m)) =
        SubInstrument.pure ((h u).sign m))

include hs in
/-- The public game computes the signer on the held register, then restores the caller's
layout. Together these implement exactly one signing port, even on an entangled input. -/
private theorem translate_record {A : QReg} (x : Program n P A) (log : RawLog n) (calls : ℕ) :
    (Model.Quantum.permutationRuntime P w.1).run₂ .instruments
        ((Model.Quantum.runAdversary.go (Spec.scheme p) sk x log calls).map pack) =
      (proofRuntime P w h).run₂ .instruments (record x log calls) := by
  induction x using IFreeM.inductionOn generalizing log calls with
  | pure _ l =>
    rcases l with ⟨rfl, f⟩
    rfl
  | liftBind A c k ih =>
    let R := Model.Quantum.permutationRuntime P w.1
    let T := proofRuntime P w h
    let next (b : _) (l : RawLog n) (d : ℕ) :=
      (Model.Quantum.runAdversary.go (Spec.scheme p) sk (k b) l d).map pack
    rcases c with op | ⟨i | m, E, e⟩
    · refine (R.run₂_primBind .instruments op (fun b ↦ next ⟨b⟩ log calls)).trans ?_
      refine Eq.trans ?_ (T.run₂_primBind .instruments op (fun b ↦ record (k ⟨b⟩) log calls)).symm
      exact congrArg (DSubInstrument.bind _) (funext fun b ↦ ih ⟨b⟩ log calls)
    · refine (R.run₂_queryBind .instruments (.inl i) E e
        (fun b ↦ next ⟨b⟩ log (calls + 1))).trans ?_
      let layout := e.trans ((layerEquiv P).prodCongr (Equiv.refl E))
      have step : R.queryStep (.inl i) E e =
          (T.queryStep (.direct fun _ ↦ ()) E layout).bind fun _ ↦
            (decode (layerEquiv P) E).frame Unit :=
        direct_step (A := A) (E := E) e (layerEquiv P) (layerEquiv_oracle w.1)
      refine Eq.trans ?_ (T.run₂_queryBind .instruments (.direct fun _ ↦ ()) E layout
        (fun b ↦ (QComp.act (B := QReg.of ((Fin P → Model.Quantum.Slot) × E))
          (decode (layerEquiv P) E)).bind fun _ ↦ record (k ⟨b⟩) log (calls + 1))).symm
      erw [step, SubInstrument.bind_assoc]
      refine congrArg (DSubInstrument.bind _) (funext fun b ↦ ?_)
      rw [QuantumRuntime.run₂_act_bind]
      exact congrArg (DSubInstrument.bind _) (funext fun _ ↦ ih ⟨b⟩ log (calls + 1))
    · let answer := (h m.1).sign m.2
      have step : T.queryStep (.sign m.1 m.2) E e = (reply e answer).frame Unit :=
        sign_step (Multi.choicePermutations P w) (h m.1).sign m.2 E e
      rw [Model.Quantum.runAdversary.go.eq_4, QuantumComp₂.map_eq_bind_pure,
        QuantumComp₂.bind_assoc, QuantumRuntime.run₂_bind, hs, SubInstrument.pure_bind,
        QuantumComp₂.bind_assoc, QuantumRuntime.run₂_act_bind]
      change _ = T.run₂ .instruments (QuantumComp₂.queryBind (.sign m.1 m.2) E e fun b ↦
        countFrom (Multi.charge Multi.direct) (Multi.charge Multi.signing) countLeaf
          (Multi.logSigns (fun _ l t ↦ ⟨l.1, (l.2, t)⟩) (translateProgram (k ⟨b⟩))
            ((log.map fun t ↦ (t.1.1, t.1.2, t.2)) ++ [(m.1, m.2, b)]))
          (calls, log.length + 1))
      erw [T.run₂_queryBind .instruments (.sign m.1 m.2) E e, step, bind_reply]
      refine congrArg (DSubInstrument.bind _) (funext fun _ ↦ ?_)
      have tail := ih ⟨answer⟩ (log ++ [(m, answer)]) calls
      rw [QuantumComp₂.map_eq_bind_pure] at tail
      refine tail.trans ?_
      simp only [record, List.map_append, List.length_append, List.length_singleton]
      rfl

include hs in
/-- The joint laws agree on every event at each fixed permutation and vector of keys. -/
theorem run_eq (a : Model.Quantum.Adversary n P PK Req Spec.Bytes)
    (E : Set (Multi.GameResult n)) :
    letI : MeasurableSpace (Run n) := ⊤
    (Model.Quantum.permutationRuntime P w.1).evalDist₂ .instruments
        (Model.Quantum.runAdversary (Spec.scheme p) sk (a (fun u ↦ (h u).pk)))
        (SubState.basis ()) (pack ⁻¹' E) =
      Multi.countLawOf (Multi.choicePermutations P w) h (translate a) E := by
  let : MeasurableSpace (Run n) := ⊤
  let : MeasurableSpace (Multi.GameResult n) := ⊤
  let x := a (fun u ↦ (h u).pk)
  have eq := translate_record p w h sk hs x [] 0
  rw [QuantumRuntime.run₂_map] at eq
  have laws := congrArg (fun z : SubInstrument (Unit × Unit) (Unit × Unit) (Multi.GameResult n) ↦
    z.outcomeMeasure ((SubState.basis ()).prod (SubState.basis ())) E) eq
  dsimp only at laws
  erw [SubInstrument.outcomeMeasure_map_eq_map (f := pack) measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top] at laws
  exact laws

end leanSphincs.QuantumGame.ModelBridge
