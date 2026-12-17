module

public import Proof.Qrpm.Multi.Install
public import Proof.Qrpm.Multi.GraphRuntime
public import Proof.Qrpm.Assembly.Programmed
public import Proof.Qrpm.Assembly.JudgeWindow

@[expose] public section

/-!
# The joint staged program of all users

`programmedₙ π p A R us b` is the multi-user analogue of `Staged.programmed`: the joint setup
(`setupₙ`: boundary, installation of all initial rows and root of every user, in order, in one
machine with one record set and one hardwired memory), then **one** tagged template of the logged
six-call simulation of the serial expansion of `b` (`simSerial π b`), in which a request of user `i`
runs user `i`'s staged signer `publishSign` in its lane (`issueₙ`), then one read-only verifier call
of the selected user (`verdictₙ`). The adversary sees `keyₙ`: each user's public field, root and
boundary nodes. The structural key functions are shared; only rounds and words are tagged.

* `issueₙ_legal`, `verdictₙ_legal`, `programmedₙ_legal`: reveals before programs, labels kept.
* `issueₙ_erases`, `verdictₙ_erases`, `programmedₙ_erases`: on every hardwiring holding all users'
  frozen rows (`HoldsAll`), with injective capacities per user (`CapsInj`), the program erases to
  the read target `graphRead` of the actual tables, rounds and private bases.
* `programmedₙ_law`: the law of the realized program on the template runtime is that of
  `graphRead` on the hardwired read runtime.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.leanSphincs.Security.GraphView
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private
open Stopped
open GraphSigner (Legal legal_pure Legal.bind nodes_congr)
open scoped Classical

section resolved

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop}
  {α β : Type} {L : Hw X Z} {v : (s : S) → D s}

/-- **A resolved setup erases its continuation at its result.** The continuation need only erase
at the value the setup returns, not for arbitrary inconsistent public data. -/
theorem Erases.resolved {x : QComp (tmplSpec X Z S D M good) U U α} {a : α}
    {pre : QComp (recHwSpec X Z S M) U U Unit} {k : α → QComp (tmplSpec X Z S D M good) U U β}
    {y : QComp (hwReadSpec X Z Unit) U U β} (h : Erases L v x (QuantumComp₂.pure a))
    (hr : realizeT v x = pre.bind fun _ ↦ QuantumComp₂.pure a) (hk : Erases L v (k a) y) :
    Erases L v (x.bind k) y := by
  have he : realizeT v (x.bind k) = realizeT v (x.bind fun _ ↦ k a) := by
    erw [realizeT_bind₂, realizeT_bind₂, hr, QuantumComp₂.bind_assoc, QuantumComp₂.bind_assoc]
    rfl
  unfold Erases
  rw [he]
  exact h.bind (k := fun _ ↦ k a) (k' := fun _ ↦ y) fun _ ↦ hk

end resolved

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n P : ℕ}

/-! ## One user's signer on a fetched table -/

theorem publishSign_congr (a : Word) (R : Bases) (us : Req → Mark M) {T T' : Table}
    (h : T' Surrogates.slot = T Surrogates.slot) :
    publishSign π p a T' R us = publishSign π p a T R us := by
  let _ := p.params
  have hp : (material p a T').P = (material p a T).P := GraphSigner.par_congr p a T T'
  funext m B
  simp only [publishSign, hp, schedule_congr p a h, install_congr (M := M) π p a T _ h]

/-- The verifier program does not read the private table. -/
theorem verifyProg_congr (a : Word) (T T' : Table) (pk : Bytes) (g : F) :
    verifyProg a T' pk g = verifyProg a T pk g :=
  GraphSigner.verify_eq_of_hash (H := hashesP zeroBases a T') (H' := hashesP zeroBases a T) rfl
    _ _ _

/-! ## The joint program -/

variable (A : Fin n → Word)

/-- The public key shown to the adversary: field, root and boundary nodes of each user. -/
noncomputable def keyₙ (data : Fin n → Table × @PublicData p.params) : Fin n → PK :=
  letI := p.params
  fun i ↦ (A i).toList ++ bytesLE hashBytes (data i).2.root ++
    (Surrogates.nodes p (data i).1).flatten

/-- The verifying key of each user: field and root. -/
noncomputable def vkₙ (data : Fin n → Table × @PublicData p.params) : Fin n → Bytes :=
  letI := p.params
  fun i ↦ (A i).toList ++ bytesLE hashBytes (data i).2.root

/-- **The requests of all users**: user `i` runs its staged signer on its fetched table, in its
lane. -/
noncomputable def issueₙ (data : Fin n → Table × @PublicData p.params) (R : Fin n → Bases)
    (us : Req → Mark M) : Fin n → Answer (@Kitₙ p.params M n) :=
  letI := p.params
  fun i m B ↦ liftₙ i (publishSign π p (A i) (data i).1 (R i) us m B)

/-- **The verdict**: one read-only verifier call for the selected user's forgery, on the joint
memory; its reads keep the memory. -/
noncomputable def verdictₙ (data : Fin n → Table × @PublicData p.params) (o : Output n) :
    QComp (@Kitₙ p.params M n) U U (Output n × Bool) :=
  letI := p.params
  QuantumComp₂.map (fun r ↦ (o, r)) (Core.tag π U Pruning.keepMark
    (verifyProg (A o.1.1) (data o.1.1).1 (vkₙ p A data o.1.1) o.1.2))

/-- **The joint staged program.** -/
noncomputable def programmedₙ (R : Fin n → Bases) (us : Req → Mark M)
    (b : Adversary n P Parallel.Rpm) : QComp (@Kitₙ p.params M n) U U (Output n × Bool) :=
  letI := p.params
  (setupₙ π p A).bind fun data ↦
    QuantumComp₂.bind
      (Keyed.template id (issueₙ π p A data R us) (logged (simSerial π b (keyₙ p A data))))
      fun o ↦ verdictₙ π p A data o

/-! ## Legality -/

theorem issueₙ_legal (data : Fin n → Table × @PublicData p.params) (R : Fin n → Bases)
    (us : Req → Mark M) (i : Fin n) (m : Req) (B : QReg) :
    Legal (issueₙ π p A data R us i m B) := by
  let _ := p.params
  exact liftₙ_legal i (publishSign_legal π p (A i) _ (R i) us m B)

theorem verdictₙ_legal (data : Fin n → Table × @PublicData p.params) (o : Output n) :
    Legal (verdictₙ (M := M) π p A data o) := by
  let _ := p.params
  unfold verdictₙ
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

/-- **The joint program reveals before it programs and keeps the label.** -/
theorem programmedₙ_legal (R : Fin n → Bases) (us : Req → Mark M)
    (b : Adversary n P Parallel.Rpm) : Legal (programmedₙ π p A R us b) := by
  let _ := p.params
  exact (setupₙ_legal π p A).bind fun data ↦
    (Multi.legal_template _ (issueₙ_legal π p A data R us) _).bind fun o ↦
      verdictₙ_legal π p A data o

/-! ## Erasure on a shared hardwiring -/

/-- The fetched root is the root of the actual labels. -/
theorem root_dataₙ (w : @World p.params n) (i : Fin n) :
    letI := p.params
    bytesLE hashBytes (dataₙ p A w i).2.root = rootBytes p (ys w i) := by
  let _ := p.params
  change bytesLE hashBytes ((schedule p (A i) (table w i)).initial.get (restrict w i)).root = _
  rw [restrict_eq, (correct p (A i) (table w i) (ys w i) (fs w)).root, root_from_labels]

/-- **The public keys of the fetched data** are the users' fields, actual roots and nodes. -/
theorem keyₙ_dataₙ (w : @World p.params n) :
    letI := p.params
    keyₙ p A (dataₙ p A w) =
      fun i ↦ (A i).toList ++ rootBytes p (ys w i) ++ (Surrogates.nodes p (table w i)).flatten := by
  let _ := p.params
  funext i
  unfold keyₙ
  rw [root_dataₙ, nodes_congr p (table w i) (dataₙ_slot p A w i)]

theorem vkₙ_dataₙ (w : @World p.params n) (i : Fin n) :
    letI := p.params
    vkₙ p A (dataₙ p A w) i = (A i).toList ++ rootBytes p (ys w i) := by
  let _ := p.params
  unfold vkₙ
  rw [root_dataₙ]

variable {w : @World p.params n} {L : Hw X Z} (hL : HoldsAll π p A w L) (hi : CapsInj π p A w)
include hL hi

/-- **A request erases on the shared hardwiring** to the graph signer of its user on its actual
table, labels and private bases. -/
theorem issueₙ_erases (R : Fin n → Bases) (us : Req → Mark M) (i : Fin n) (m : Req) (B : QReg) :
    letI := p.params
    Erases L w (issueₙ π p A (dataₙ p A w) R us i m B)
      (Core.compile (blockRead π B) (GraphSigner.request p (A i) (table w i) (R i)
        (lab (material p (A i) (table w i)) (ys w i)) m)) := by
  let _ := p.params
  refine liftₙ_erases i ?_
  rw [publishSign_congr π p (A i) (R i) us (dataₙ_slot p A w i), restrict_eq]
  exact Erases.mono (hL i)
    (publishSign_erases π p (A i) (table w i) (R i) us (ys w i) (fs w) (hi i) m B)

/-- **The verdict erases** to the plain verifier of the selected user with its actual key. -/
theorem verdictₙ_erases (o : Output n) :
    letI := p.params
    Erases L w (verdictₙ (M := M) π p A (dataₙ p A w) o)
      (QuantumComp₂.map (fun r ↦ (o, r)) (Core.compile (keccakRead π U)
        (verifyProg (A o.1.1) (table w o.1.1) ((A o.1.1).toList ++ rootBytes p (ys w o.1.1))
          o.1.2))) := by
  let _ := p.params
  unfold verdictₙ
  rw [vkₙ_dataₙ, verifyProg_congr]
  exact (Core.tag_erases L w π U _ _).map _

/-- **The joint program erases on the shared hardwiring** to the read target of the actual
tables, rounds and private bases. -/
theorem programmedₙ_erases (R : Fin n → Bases) (us : Req → Mark M)
    (b : Adversary n P Parallel.Rpm) :
    letI := p.params
    Erases L w (programmedₙ π p A R us b) (graphRead p π A (table w) (ys w) b R) := by
  let _ := p.params
  unfold programmedₙ graphRead
  refine Erases.resolved (setupₙ_erases π p A hL hi) (setup_return π p A w) ?_
  rw [keyₙ_dataₙ]
  exact (Multi.erases_template id (fun i m B ↦ issueₙ_erases π p A hL hi R us i m B) _).bind
    fun o ↦ verdictₙ_erases π p A hL hi o

/-- **The law of the joint program** on the template runtime is the law of the read target on
the hardwired read runtime, from any initial memory. -/
theorem programmedₙ_law (R : Fin n → Bases) (us : Req → Mark M) (b : Adversary n P Parallel.Rpm)
    (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (ρ : SubState U) :
    letI := p.params
    letI : MeasurableSpace (Output n × Bool) := ⊤
    (runtime1R X Z L m₀).evalDist₂ .instruments (realizeT w (programmedₙ π p A R us b)) ρ =
      (spongeHardwiredReadRuntime X Z L ()).evalDist₂ .instruments
        (graphRead p π A (table w) (ys w) b R) ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  exact (programmedₙ_erases π p A hL hi R us b).law m₀ ρ

/-- **The read game of the actual tables is the averaged joint program** on any hardwiring
holding every user's frozen rows. No normalization or conditioning: the average is over the
private bases of all users. -/
theorem graphRun_eq_programmedₙ (us : Req → Mark M) (b : Adversary n P Parallel.Rpm)
    (m₀ : Finset (@Coord p.params n) × (Fin n → M)) :
    letI := p.params
    letI : MeasurableSpace (Output n × Bool) := ⊤
    graphRun p π L A (table w) (ys w) b =
      avg fun R : Fin n → Bases ↦ (runtime1R X Z L m₀).evalDist₂ .instruments
        (realizeT w (programmedₙ π p A R us b)) (SubState.basis ()) (graphWon n) := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  unfold graphRun
  exact avg_congr fun R ↦
    (congrArg (· (graphWon n)) (programmedₙ_law π p A hL hi R us b m₀ (SubState.basis ()))).symm

end leanSphincs.QuantumGame.Multi.Qrpm
