module

public import Proof.Quantum.Results.Pack
import Proof.Spec.LiftSpec
import QuantumFoundations.SubInstrument.Relabel

/-! # Honest calls at a fixed permutation

A classical permutation call returns its answer without changing the held register. If
answering all permutation queries leaves a pure classical computation, its quantum execution
therefore returns that same value, even when the held register is entangled.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

open _root_.Quantum OracleComp Model.Quantum

private def answer (σ : Equiv.Perm Model.KeccakState) :
    Model.PermutationQuery Model.KeccakState → Model.KeccakState
  | .forward x => σ x
  | .inverse y => σ.symm y

private theorem run_call (P : ℕ) (σ : Equiv.Perm Model.KeccakState)
    (q : Model.PermutationQuery Model.KeccakState) {B : QReg} :
    (permutationRuntime P σ).run₂ .instruments (callClassical (B := B) q) =
      SubInstrument.pure (answer σ q) := by
  have step : (permutationRuntime P σ).step (.inr q) =
      (SubInstrument.pure (answer σ q) : SubInstrument Unit Unit Model.KeccakState).frame Unit := by
    cases q <;> rfl
  have call : (permutationRuntime P σ).queryStep (A := B) (.inr q) B (Equiv.punitProd B).symm =
      ((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
        SubInstrument.pure (answer σ q) := by
    erw [QuantumRuntime.queryStep, step]
    change (SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.punitProd B).symm Unit)).bind
      (fun _ ↦ (((SubInstrument.pure (answer σ q) :
        SubInstrument Unit Unit Model.KeccakState).frame Unit).frame B).bind fun a ↦
          (SubInstrument.relabel (QuantumRuntime.queryEquivOut Unit Unit B)).bind fun _ ↦
            SubInstrument.pure a) = _
    rw [SubInstrument.frame_pure, SubInstrument.frame_pure, SubInstrument.pure_bind,
      ← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel, SubInstrument.frame_relabel]
    rfl
  have cancel : (((SubInstrument.relabel (Equiv.punitProd B).symm).frame Unit).bind fun _ ↦
      (SubInstrument.relabel (Equiv.punitProd B)).frame Unit) = SubInstrument.pure () := by
    rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel, SubInstrument.relabel_bind_relabel]
    exact SubInstrument.relabel_refl
  erw [callClassical, QuantumRuntime.run₂_query_bind, call, SubInstrument.bind_assoc,
    SubInstrument.pure_bind (answer σ q), QuantumRuntime.run₂_act_bind,
    ← SubInstrument.bind_assoc, cancel, SubInstrument.pure_bind, QuantumRuntime.run₂_pure]

private theorem run_deterministic (P : ℕ) (σ : Equiv.Perm Model.KeccakState) {α : Type}
    (x : OracleComp Model.RandomPermutationOracles α) {y : α}
    (h : simulateQ (Model.permutationImpl σ) x = pure y) {B : QReg} :
    (permutationRuntime P σ).run₂ .instruments (runClassical (B := B) x) =
      SubInstrument.pure (deterministic σ x) := by
  rw [deterministic, h, evalWithAnswerFn_pure]
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [simulateQ_pure, pure_inj] at h
    subst y
    exact QuantumRuntime.run₂_pure _ _ a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query] at h
    cases t with
    | inl n => cases h
    | inr q =>
      have ha : Model.permutationImpl σ (.inr q) = pure (answer σ q) := by cases q <;> rfl
      rw [ha, pure_bind] at h
      rw [runClassical, simulateQ_bind, simulateQ_spec_query]
      change (permutationRuntime P σ).run₂ .instruments
        ((callClassical (B := B) q).bind fun a ↦ runClassical (k a)) = _
      rw [QuantumRuntime.run₂_bind, run_call, SubInstrument.pure_bind]
      exact ih _ h

theorem run_generate (P : ℕ) (σ : Equiv.Perm Model.KeccakState) (p : Spec.Profile) (s : Seed)
    {B : QReg} :
    (permutationRuntime P σ).run₂ .instruments
        (runClassical (B := B) ((Spec.scheme p).generateKeys s)) =
      SubInstrument.pure (deterministic σ ((Spec.scheme p).generateKeys s)) :=
  run_deterministic P σ _ (Spec.simulateQ_keygen σ s.toList p.b)

theorem run_sign (P : ℕ) (σ : Equiv.Perm Model.KeccakState) (p : Spec.Profile)
    (sk : Spec.SecretKey) (m : Req) {B : QReg} :
    (permutationRuntime P σ).run₂ .instruments (runClassical (B := B) ((Spec.scheme p).sign sk m)) =
      SubInstrument.pure (deterministic σ ((Spec.scheme p).sign sk m)) :=
  run_deterministic P σ _ (Spec.simulateQ_sign σ sk m.toList)

theorem run_verify (P : ℕ) (σ : Equiv.Perm Model.KeccakState) (p : Spec.Profile)
    (pk : PK) (m : Req) (sig : Spec.Bytes) {B : QReg} :
    (permutationRuntime P σ).run₂ .instruments
        (runClassical (B := B) ((Spec.scheme p).verify pk m sig)) =
      SubInstrument.pure (deterministic σ ((Spec.scheme p).verify pk m sig)) :=
  run_deterministic P σ _ (Spec.simulateQ_verify σ pk m.toList sig)

end leanSphincs.QuantumGame.ModelBridge
