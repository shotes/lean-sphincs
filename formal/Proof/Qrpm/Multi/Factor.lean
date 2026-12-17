module

public import Proof.Qrpm.Multi.Program
public import Proof.Qrpm.Multi.Judge

@[expose] public section

/-!
# Factorization of the joint program into setup, templated signers and the judge

The multi-user analogue of `Staged.Pruning.factor`/`law_factor`. At a fixed global world `w`
the joint program `programmedₙ` realizes as the users' realized scalar setups in order
(`setupPrefix`), then the realized tagged template of the logged six-call simulation of `b` with
the public keys of the actual roots (`userAt`), whose request of user `i` at message `m` runs
user `i`'s staged signer at the private word `R i m` (`issueAt`), then the selected user's judge
`judgeₙ`.

* `issueAt_eq`, `verdict_judge`, `factorₙ`: the realized program is the setup prefix followed by
  the eager tagged game.
* `law_factorₙ`: the winning mass of the realized program on the template runtime `oracleₙ` is
  the outcome of `Keyed.play` at the private words `Function.uncurry R`, started from the state
  after the setup (`entryAt`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.leanSphincs.Security.GraphView
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private Stopped
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n P : ℕ}
  (A : Fin n → Word) (w : @World p.params n)

/-- **User `i`'s signer at the private word `z`**, on its actual table, in its lane. -/
noncomputable def issueAt (us : Req → Mark M) (z : Word) (i : Fin n) :
    Answer (@Kitₙ p.params M n) :=
  letI := p.params
  fun m B ↦ liftₙ i (publishSign π p (A i) (table w i) (fun _ ↦ z) us m B)

/-- The logged six-call simulation of the serial expansion against the actual public keys. -/
noncomputable def userAt (b : Adversary n P Parallel.Rpm) :
    QComp (taggedSpec n (spongeIn X Z)) U U (Output n) :=
  letI := p.params
  logged (simSerial π b fun i ↦
    (A i).toList ++ rootBytes p (ys w i) ++ (Surrogates.nodes p (table w i)).flatten)

/-- The template runtime of the joint machine, from the empty record and inner memories `m₀`. -/
noncomputable def oracleₙ (m₀ : Fin n → M) : QuantumRuntime (@Machineₙ p.params M n) :=
  letI := p.params
  runtimeR (∅, m₀)

/-- The state after the users' setups. -/
noncomputable def entryAt (m₀ : Fin n → M) : SubState (U × @Storeₙ p.params M n) :=
  letI := p.params
  Cut.after (oracleₙ p m₀) (setupPrefix π p A w) ((SubState.basis ()).prod (oracleₙ p m₀).init)

/-- The signer of the fetched data is the signer at the private words. -/
theorem issueAt_eq (R : Fin n → Bases) (us : Req → Mark M) :
    issueₙ π p A (dataₙ p A w) R us = fun i m ↦ issueAt π p A w us (R i m) i m := by
  let _ := p.params
  funext i m B
  unfold issueₙ issueAt
  rw [publishSign_congr π p (A i) (R i) us (dataₙ_slot p A w i)]
  rfl

/-- **The realized verdict is the judge**: it does not depend on the fetched table or on the
private bases. -/
theorem verdict_judge (o : Output n) :
    realizeT w (verdictₙ (M := M) π p A (dataₙ p A w) o) = judgeₙ π p A w o := by
  let _ := p.params
  unfold verdictₙ judgeₙ
  rw [vkₙ_dataₙ, verifyProg_congr]
  rfl

/-- **The factorization**: setup prefix, realized tagged template at the private words, judge. -/
theorem factorₙ (R : Fin n → Bases) (us : Req → Mark M) (b : Adversary n P Parallel.Rpm) :
    realizeT w (programmedₙ π p A R us b) =
      (setupPrefix π p A w).bind fun _ ↦
        QuantumComp₂.bind (realizeT w (Keyed.template id
          (fun i m ↦ issueAt π p A w us (R i m) i m) (userAt π p A w b))) (judgeₙ π p A w) := by
  let _ := p.params
  unfold programmedₙ
  erw [realizeT_bind₂, setup_return, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [QuantumComp₂.pure_bind, keyₙ_dataₙ, issueAt_eq, realizeT_bind₂]
  exact congrArg (QuantumComp₂.bind _) (funext (verdict_judge π p A w))

/-- **The law factors** through the state after the setup: the private words are those of the
eager tagged game, the setup runs once before the adversary and the judge once after the
forgery. -/
theorem law_factorₙ (R : Fin n → Bases) (us : Req → Mark M) (b : Adversary n P Parallel.Rpm)
    (m₀ : Fin n → M) :
    letI := p.params
    letI : MeasurableSpace (Output n × Bool) := ⊤
    (oracleₙ p m₀).evalDist₂ .instruments (realizeT w (programmedₙ π p A R us b))
        (SubState.basis ()) Multi.Shared.Won =
      (Keyed.play id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w)
        (Function.uncurry R) (userAt π p A w b)).outcomeMeasure (entryAt π p A w m₀)
          Multi.Shared.Won := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  rw [factorₙ]
  exact congrArg (fun μ ↦ μ Multi.Shared.Won) (Cut.with_setup (oracleₙ p m₀) (setupPrefix π p A w)
    (QuantumComp₂.bind (realizeT w (Keyed.template id
      (fun i m ↦ issueAt π p A w us (R i m) i m) (userAt π p A w b))) (judgeₙ π p A w))
    ((SubState.basis ()).prod (oracleₙ p m₀).init))

end leanSphincs.QuantumGame.Multi.Qrpm
