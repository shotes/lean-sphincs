module

public import Proof.Qrpm.Assembly.DeployTrialRead
public import Proof.Qrpm.Assembly.DeployPaths
public import Proof.Qrpm.Assembly.TrialFirst
public import Proof.Qrpm.Assembly.FixedTrialCommit
public import Proof.Qrom.Assembly.CommitReadDet

@[expose] public section

/-!
# The QRPM signer's tail on a fixed triple sector: one response, exact stamp

The continuation `Trial.contR` of a request after its digest scan: nothing on exhaustion; on a
landed digest the key messages, the WOTS trials, and on success the installation of the batch and
the opening. Each trial is one call `GraphRuntime.Staged.ask`: three actual reads, `k` at the
trial rate, `k'` at the intermediate rate, `h` at the capacity.

Fix a table `t = (h, k, k')` and the registry `trialReg` of the `h`, `k`, `k'` cells of all honest
trials at `t`. On the invariant `Inv3 (trialReg) t` (fixed by the triple sector of `t` on the
registry, no registry cell hardwired; `offW_store` from `W ⊆ F` and `F` off the registry):

* every call is deterministic: it has the single outcome `ansAt t x`, the Keccak-256 of the actual
  permutation `spongePerm t π` (`ask_branch_eq`, `ask_branch_eq_zero`); its reads are exactly the
  reads at the cells of `t` (`askAt`);
* hence `contR` on every branch is the deterministic tail `detCont` (`contR_branch_eq`), whose only
  outcome is `responseR` (`returns_detContR`, `contR_branch_eq_zero`);
* the deterministic tail moves the erased label (the databases erased on the registry, the
  hardwired cells) by the exact stamp of the installed batch (`runsB_detCont`), so the actual tail
  does at its outcome (`contR_mass_eq`);
* the response is `none` or an assembled signature (`answer_cases`), and for a committed table the
  assembled signature of the stopped selections (`answer_committed`).
-/

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Matrix IPFunctor Paths Core GraphLabels Spec Private StaticWave StaticWave.Triple
  StaticWave.GraphSigner QuantumBridge Security Security.Graph Security.GraphView Concrete
  Completeness _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy GraphRuntime.Staged
open _root_.Quantum.Sponge hiding dw
open Stopped
open Qrom.Assembly.CommitRead (Returns returns_pure Returns.bind_all Returns.bind
  bind_branch_congr branch_bind_single runStageAt AllCalls allCalls_sequenceFin ReturnsT
  returnsT_pure ReturnsT.bind_all ReturnsT.next run_next landed_ix)
open scoped ENNReal Kronecker Classical ComplexOrder
open GraphRuntime.Staged.Pruning.Deploy (stampOf runs_install_stamp)

/-! ## Calls answered by the table -/

section ask

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (t : (Z → X) × (X → Z) × (X → Z))

/-- The digest of a Keccak state. -/
noncomputable def ansOf (st : X × Z) : HashOutput := readState (keccakStateEquiv.symm st)

/-- The absorbed state of an input. -/
abbrev sOf (x : Input) : X × Z := keccakStateEquiv (absorbOne x.val)

/-- The state after `k` and `π`: its rate is the `k'` cell. -/
abbrev mOf (x : Input) : X × Z := π ((sOf x).1, (sOf x).2 + t.2.1 (sOf x).1)

/-- The `h` cell of a call. -/
abbrev cOf (x : Input) : Z := (mOf π t x).2 + t.2.2 (mOf π t x).1

/-- The answer of a call against the table. -/
noncomputable abbrev ansAt (x : Input) : HashOutput :=
  ansOf ((mOf π t x).1 + t.1 (cOf π t x), cOf π t x)

/-- The three cells of a call lie in the registry. -/
def InReg (B : Registry X Z) (x : Input) : Prop :=
  cOf π t x ∈ B.1 ∧ (sOf x).1 ∈ B.2.1 ∧ (mOf π t x).1 ∈ B.2.2

variable {A : QReg} (u' : X × Z → M → Option X → M)

/-- The read of `h` of a call, from the state `m` after `π` and the `k'` value `b`. -/
noncomputable def kont3 (m : X × Z) (b : Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readH (m.2 + b) (u' (m.1, m.2 + b))) A).bind fun h ↦
    QuantumComp₂.pure (ansOf (m.1 + h.1.getD 0, m.2 + b))

/-- The same read, answered by the table. -/
noncomputable def kont3At (m : X × Z) (b : Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readH (m.2 + b) (u' (m.1, m.2 + b))) A).bind fun _ ↦
    QuantumComp₂.pure (ansOf (m.1 + t.1 (m.2 + b), m.2 + b))

/-- The reads of `k'` and `h` of a call. -/
noncomputable def kont2 (m : X × Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readK' m.1 keepR) A).bind fun b ↦ kont3 u' m (b.1.getD 0)

noncomputable def kont2At (m : X × Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readK' m.1 keepR) A).bind fun _ ↦ kont3At t u' m (t.2.2 m.1)

/-- The three reads of a call from the absorbed state `s`. -/
noncomputable def chain (s : X × Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readK s.1 keepR) A).bind fun a ↦ kont2 u' (π (s.1, s.2 + a.1.getD 0))

noncomputable def chainAt (s : X × Z) : QComp (hwReadSpec X Z M) A A HashOutput :=
  (readCall (.readK s.1 keepR) A).bind fun _ ↦ kont2At t u' (π (s.1, s.2 + t.2.1 s.1))

/-- **The call at the cells of the table**: the same three reads, answered by the table. -/
noncomputable def askAt (u : Mark M) (A : QReg) (x : Input) :
    QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A HashOutput :=
  readLiftQ _ (chainAt π t (A := A) (u x) (sOf x))

/-- The actual call as the chain of its three reads. -/
theorem ask_eq (u : Mark M) (x : Input) :
    ask (D := D) π u A x = readLiftQ _ (chain π (A := A) (u x) (sOf x)) := by
  unfold ask taggedPerm chain kont2 kont3 ansOf
  simp only [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]
  erw [QuantumComp₂.map_eq_bind_pure]
  simp only [QuantumComp₂.bind_assoc, QuantumComp₂.pure_bind]

variable (v : (s : S) → D s) (m₀ : Finset S × M) (B : Registry X Z)

local notation "Rt" => runtimeR (X := X) (Z := Z) m₀

/-- The realized run of a lifted read program. -/
noncomputable abbrev runL {α : Type} (x : QComp (hwReadSpec X Z M) A A α) :=
  (Rt).run₂ .instruments (realizeT v (readLiftQ (S := S) (D := D) (fun _ ↦ True) x))

theorem run_rl_bind {α β : Type} (x : QComp (hwReadSpec X Z M) A A α)
    (k : α → QComp (hwReadSpec X Z M) A A β) :
    runL v m₀ (x.bind k) = (runL v m₀ x).bind fun a ↦ runL v m₀ (k a) := by
  unfold runL
  rw [readLift_bind₂, realizeT_bind₂]
  erw [run₂_bind]

theorem run_rl_pure {α : Type} (a : α) :
    runL (S := S) (D := D) v m₀ (QuantumComp₂.pure a : QComp (hwReadSpec X Z M) A A α) =
      SubInstrument.pure a := by
  unfold runL
  erw [run₂_pure]

/-! ### The chain at the table -/

theorem returns_chainAt (s : X × Z) :
    Returns (ansOf (let m := π (s.1, s.2 + t.2.1 s.1);
      (m.1 + t.1 (m.2 + t.2.2 m.1), m.2 + t.2.2 m.1)))
      (runL (S := S) (D := D) v m₀ (chainAt π t (A := A) u' s)) := by
  unfold chainAt kont2At kont3At
  rw [run_rl_bind]
  refine Returns.bind_all fun _ ↦ ?_
  rw [run_rl_bind]
  refine Returns.bind_all fun _ ↦ ?_
  rw [run_rl_bind]
  refine Returns.bind_all fun _ ↦ ?_
  rw [run_rl_pure]
  exact returns_pure _

theorem keeps3_chainAt (s : X × Z) :
    Keeps3 B t (runL (S := S) (D := D) v m₀ (chainAt π t (A := A) u' s)) := by
  unfold chainAt kont2At kont3At
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_pure]
  exact keeps3_pure _

theorem keeps3_chain (s : X × Z) :
    Keeps3 B t (runL (S := S) (D := D) v m₀ (chain π (A := A) u' s)) := by
  unfold chain kont2 kont3
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_bind]
  refine (keeps3_run_read v m₀ B t _).bind fun _ ↦ ?_
  rw [run_rl_pure]
  exact keeps3_pure _

/-! ### The actual chain on the invariant -/

variable {π t}

theorem kont3_branch_eq {m : X × Z} {b : Z} (hc : m.2 + b ∈ B.1)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (y : HashOutput) :
    (runL (S := S) (D := D) v m₀ (kont3 (A := A) u' m b)).branch y ρ =
      (runL (S := S) (D := D) v m₀ (kont3At t (A := A) u' m b)).branch y ρ := by
  unfold kont3 kont3At
  rw [run_rl_bind, run_rl_bind]
  refine bind_branch_held v m₀ B t (A := A) (C := A)
    (HwRead.readH (m.2 + b) (u' (m.1, m.2 + b)) : HwRead X Z M) hc (fun h hh σ _ y ↦ ?_) ρ hρ y
  have eh : h.1.getD 0 = t.1 (m.2 + b) := by
    change h.1 = _ at hh
    rw [hh]
    rfl
  simp only [eh]

theorem kont2_branch_eq {m : X × Z} (h₂ : m.1 ∈ B.2.2) (h₃ : m.2 + t.2.2 m.1 ∈ B.1)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (y : HashOutput) :
    (runL (S := S) (D := D) v m₀ (kont2 (A := A) u' m)).branch y ρ =
      (runL (S := S) (D := D) v m₀ (kont2At t (A := A) u' m)).branch y ρ := by
  unfold kont2 kont2At
  rw [run_rl_bind, run_rl_bind]
  refine bind_branch_held v m₀ B t (A := A) (C := A) (HwRead.readK' m.1 keepR : HwRead X Z M) h₂
    (fun b hb σ hσ y ↦ ?_) ρ hρ y
  have eb : b.1.getD 0 = t.2.2 m.1 := by
    change b.1 = _ at hb
    rw [hb]
    rfl
  simp only [eb]
  exact kont3_branch_eq u' v m₀ B h₃ σ hσ y

theorem chain_branch_eq {s : X × Z} (h₁ : s.1 ∈ B.2.1)
    (h₂ : (π (s.1, s.2 + t.2.1 s.1)).1 ∈ B.2.2)
    (h₃ : (π (s.1, s.2 + t.2.1 s.1)).2 + t.2.2 (π (s.1, s.2 + t.2.1 s.1)).1 ∈ B.1)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (y : HashOutput) :
    (runL (S := S) (D := D) v m₀ (chain π (A := A) u' s)).branch y ρ =
      (runL (S := S) (D := D) v m₀ (chainAt π t (A := A) u' s)).branch y ρ := by
  unfold chain chainAt
  rw [run_rl_bind, run_rl_bind]
  refine bind_branch_held v m₀ B t (A := A) (C := A) (HwRead.readK s.1 keepR : HwRead X Z M) h₁
    (fun a ha σ hσ y ↦ ?_) ρ hρ y
  have ea : a.1.getD 0 = t.2.1 s.1 := by
    change a.1 = _ at ha
    rw [ha]
    rfl
  simp only [ea]
  exact kont2_branch_eq u' v m₀ B h₂ h₃ σ hσ y

variable (π t)

/-! ### Calls -/

/-- **The call at the cells of the table has the single outcome `ansAt`**, on every input. -/
theorem returns_askAt (u : Mark M) (x : Input) :
    Returns (ansAt π t x) ((Rt).run₂ .instruments (realizeT v (askAt (D := D) π t u A x))) :=
  returns_chainAt π t (u x) v m₀ (sOf x)

/-- **The call at the cells of the table keeps the erased label.** -/
theorem runsB_askAt (u : Mark M) {x : Input} (hx : InReg π t B x) :
    RunsB v m₀ B (askAt (D := D) π t u A x) id := by
  unfold askAt chainAt kont2At kont3At
  rw [readLift_bind₂]
  refine RunsB.bind v m₀ B (g := id) (g' := id)
    (runsB_read v m₀ B (HwRead.readK (sOf x).1 keepR : HwRead X Z M) hx.2.1) fun _ ↦ ?_
  rw [readLift_bind₂]
  refine RunsB.bind v m₀ B (g := id) (g' := id)
    (runsB_read v m₀ B (HwRead.readK' (mOf π t x).1 keepR : HwRead X Z M) hx.2.2) fun _ ↦ ?_
  rw [readLift_bind₂]
  exact RunsB.bind v m₀ B (g := id) (g' := id) (runsB_read v m₀ B
    (HwRead.readH (cOf π t x) (u x ((mOf π t x).1, cOf π t x)) : HwRead X Z M) hx.1)
    fun _ ↦ runsB_pure v m₀ B _

/-- **The actual call keeps the invariant.** -/
theorem keeps3_ask (u : Mark M) (x : Input) :
    Keeps3 B t ((Rt).run₂ .instruments (realizeT v (ask (D := D) π u A x))) := by
  rw [ask_eq]
  exact keeps3_chain π t (u x) v m₀ B (sOf x)

/-- **The call at the cells of the table keeps the invariant.** -/
theorem keeps3_askAt (u : Mark M) (x : Input) :
    Keeps3 B t ((Rt).run₂ .instruments (realizeT v (askAt (D := D) π t u A x))) :=
  keeps3_chainAt π t (u x) v m₀ B (sOf x)

/-- **On the invariant, the actual call is the call at the cells of the table**, on every
branch: its three reads are deterministic. -/
theorem ask_branch_eq (u : Mark M) {x : Input} (hx : InReg π t B x)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (y : HashOutput) :
    ((Rt).run₂ .instruments (realizeT v (ask (D := D) π u A x))).branch y ρ =
      ((Rt).run₂ .instruments (realizeT v (askAt (D := D) π t u A x))).branch y ρ := by
  rw [ask_eq]
  exact chain_branch_eq (u x) v m₀ B hx.2.1 hx.2.2 hx.1 ρ hρ y

/-- **On the invariant, the actual call has the single outcome `ansAt`.** -/
theorem ask_branch_eq_zero (u : Mark M) {x : Input} (hx : InReg π t B x)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) {y : HashOutput} (hy : y ≠ ansAt π t x) :
    ((Rt).run₂ .instruments (realizeT v (ask (D := D) π u A x))).branch y ρ = 0 := by
  rw [ask_branch_eq π t v m₀ B u hx ρ hρ y]
  exact (LinearMap.congr_fun (returns_askAt π t v m₀ u x y hy) ρ).trans (LinearMap.zero_apply _)

/-! ### Programs of calls -/

variable {α β : Type}

/-- **The signer's calls on the invariant are exactly the calls at the cells of the table**,
continued at the answers of the table. -/
theorem runStage_branch_eq (u : Mark M)
    {k : α → QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A β} (b : β) :
    ∀ (q : Calls α), AllCalls (InReg π t B) q →
    ∀ (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ),
      Inv3 B t ρ →
      ((Rt).run₂ .instruments (realizeT v (runStage (ask π u A) k q))).branch b ρ =
        ((Rt).run₂ .instruments
          (realizeT v (runStageAt (ansAt π t) (askAt π t u A) k q))).branch b ρ
  | .pure _, _, _, _ => rfl
  | .call q r, hq, ρ, hρ => by
    have e1 : (Rt).run₂ .instruments (realizeT v (runStage (ask π u A) k (.call q r))) =
        ((Rt).run₂ .instruments (realizeT v (ask (D := D) π u A q))).bind fun y ↦
          (Rt).run₂ .instruments (realizeT v (runStage (ask π u A) k (r y))) := by
      change (Rt).run₂ .instruments
        (realizeT v ((ask π u A q).bind fun y ↦ runStage (ask π u A) k (r y))) = _
      rw [realizeT_bind₂]
      erw [run₂_bind]
    have e2 : (Rt).run₂ .instruments
        (realizeT v (runStageAt (ansAt π t) (askAt π t u A) k (.call q r))) =
        ((Rt).run₂ .instruments (realizeT v (askAt (D := D) π t u A q))).bind fun _ ↦
          (Rt).run₂ .instruments (realizeT v (runStageAt (ansAt π t) (askAt π t u A) k
            (r (ansAt π t q)))) := by
      change (Rt).run₂ .instruments (realizeT v ((askAt π t u A q).bind fun _ ↦
        runStageAt (ansAt π t) (askAt π t u A) k (r (ansAt π t q)))) = _
      rw [realizeT_bind₂]
      erw [run₂_bind]
    have hz : ∀ y, y ≠ ansAt π t q →
        ((Rt).run₂ .instruments (realizeT v (ask (D := D) π u A q))).branch y ρ = 0 :=
      fun y hy ↦ ask_branch_eq_zero π t v m₀ B u hq.1 ρ hρ hy
    have hz' : ∀ y, y ≠ ansAt π t q →
        ((Rt).run₂ .instruments (realizeT v (askAt (D := D) π t u A q))).branch y ρ = 0 :=
      fun y hy ↦ (LinearMap.congr_fun (returns_askAt π t v m₀ u q y hy) ρ).trans
        (LinearMap.zero_apply _)
    rw [e1, e2]
    refine (branch_bind_single _ _ _ ρ hz b).trans
      (Eq.trans ?_ (branch_bind_single _ _ _ ρ hz' b).symm)
    exact (congrArg (((Rt).run₂ .instruments
      (realizeT v (runStage (ask π u A) k (r (ansAt π t q))))).branch b)
        (ask_branch_eq π t v m₀ B u hq.1 ρ hρ (ansAt π t q))).trans
      (runStage_branch_eq u b (r (ansAt π t q)) (hq.2 _) _
        (keeps3_askAt π t v m₀ B u q _ ρ hρ))

/-- The calls at the cells of the table keep the erased label as their continuation does. -/
theorem runsB_runStageAt (u : Mark M) {k : α → QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A β}
    {g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z} :
    ∀ (q : Calls α), AllCalls (InReg π t B) q →
      RunsB v m₀ B (k (q.eval (ansAt π t))) g →
      RunsB v m₀ B (runStageAt (ansAt π t) (askAt π t u A) k q) g
  | .pure _, _, hk => hk
  | .call q r, hq, hk =>
    RunsB.bind v m₀ B (runsB_askAt π t v m₀ B u hq.1) fun _ ↦
      runsB_runStageAt u (r (ansAt π t q)) (hq.2 _) hk

theorem returnsT_runStageAt (u : Mark M) {k : α → QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A β}
    {c : β} : ∀ (q : Calls α), ReturnsT v m₀ c (k (q.eval (ansAt π t))) →
      ReturnsT v m₀ c (runStageAt (ansAt π t) (askAt π t u A) k q)
  | .pure _, hk => hk
  | .call q r, hk => ReturnsT.bind_all v m₀ fun _ ↦ returnsT_runStageAt u (r (ansAt π t q)) hk

end ask

/-! ## The tail of the publishing signer -/

section tail

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (t : (Z → X) × (X → Z) × (X → Z))
  (v : (s : S) → D s) (m₀ : Finset S × M) (B : Registry X Z)
  (plan : Plan D) (par : PublicParameter) (u : Mark M) {β : Type}
  (send : Option Signature → β) {A : QReg}
  (release : Cell → Found → QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A Unit) (wc : ℕ)

local notation "Rt" => runtimeR (X := X) (Z := Z) m₀

/-- **The deterministic tail**: `Trial.pubCont` with every call read at the cells of the table and
continued at the answers of the table. -/
noncomputable def detCont (tr : List (Base × HashOutput)) :
    QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => (plan.messages (ix a)).next fun d' ↦
      runStageAt (ansAt π t) (askAt π t u A) (fun answers ↦
        match allSome answers with
        | none => QuantumComp₂.pure (send none)
        | some f => (release a f).bind fun _ ↦
          (plan.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))) (trials par d' a wc)

/-- The selections of the trials at the table, for the messages disclosed at `v`. -/
noncomputable def foundAt (a : Cell) : Option Found :=
  allSome ((trials par ((plan.messages (ix a)).get v) a wc).eval (ansAt π t))

/-- **The single response.** -/
noncomputable def response (tr : List (Base × HashOutput)) : β :=
  match accepted digestLands tr with
  | none => send none
  | some a => send ((foundAt π t v plan par wc a).map fun f ↦ (plan.opening a f).get v)

/-- The move of the erased label: that of the installation of the selection, if any. -/
noncomputable def move (G : Cell → Found → DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (tr : List (Base × HashOutput)) : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z :=
  match accepted digestLands tr with
  | none => id
  | some a => match foundAt π t v plan par wc a with
    | none => id
    | some f => G a f

/-- A disclosure keeps the equality of continuations on the invariant. -/
theorem next_branch_eq {γ : Type} (f : Fetch D γ)
    {K K' : γ → QComp (tmplSpec X Z S D M (fun _ ↦ True)) A A β}
    (hK : ∀ σ, Inv3 B t σ → ∀ c,
      ((Rt).run₂ .instruments (realizeT v (K (f.get v)))).branch c σ =
        ((Rt).run₂ .instruments (realizeT v (K' (f.get v)))).branch c σ)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (c : β) :
    ((Rt).run₂ .instruments (realizeT v (f.next K))).branch c ρ =
      ((Rt).run₂ .instruments (realizeT v (f.next K'))).branch c ρ := by
  rw [run_next, run_next]
  refine bind_branch_congr _ ρ c fun m ↦ bind_branch_congr _ _ c fun w ↦ hK _ ?_ c
  exact keeps3_frame _ w _ (keeps3_record m₀ B t f.need _ m ρ hρ)

/-- **The tail on the invariant is the deterministic tail**, on every branch, whenever the trials
of every landed digest have their cells in the registry. -/
theorem pubCont_branch_eq (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (InReg π t B) (trials par ((plan.messages (ix a)).get v) a wc))
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ)
    (hρ : Inv3 B t ρ) (c : β) :
    ((Rt).run₂ .instruments (realizeT v
      (Trial.pubCont plan par (ask π u A) send release wc tr))).branch c ρ =
      ((Rt).run₂ .instruments (realizeT v (detCont π t plan par u send release wc tr))).branch c ρ := by
  unfold Trial.pubCont detCont
  cases h : accepted digestLands tr with
  | none => rfl
  | some a =>
    exact next_branch_eq t v m₀ B _ (fun σ hσ c ↦
      runStage_branch_eq π t v m₀ B u c _ (hall a h) σ hσ) ρ hρ c

/-- **The deterministic tail has the single outcome `response`.** -/
theorem returnsT_detCont (tr : List (Base × HashOutput)) :
    ReturnsT v m₀ (response π t v plan par send wc tr) (detCont π t plan par u send release wc tr) := by
  unfold detCont response
  cases h : accepted digestLands tr with
  | none => exact returnsT_pure v m₀ _
  | some a =>
    dsimp only
    refine ReturnsT.next v m₀ _ (returnsT_runStageAt π t v m₀ u _ ?_)
    unfold foundAt
    cases hf : allSome ((trials par ((plan.messages (ix a)).get v) a wc).eval (ansAt π t)) with
    | none => exact returnsT_pure v m₀ _
    | some f => exact ReturnsT.bind_all v m₀ fun _ ↦ ReturnsT.next v m₀ _ (returnsT_pure v m₀ _)

/-- **The deterministic tail moves the erased label as the installation of the selection.** -/
theorem runsB_detCont (G : Cell → Found → DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (hrel : ∀ a f, RunsB v m₀ B (release a f) (G a f)) (tr : List (Base × HashOutput))
    (hall : ∀ a, accepted digestLands tr = some a →
      AllCalls (InReg π t B) (trials par ((plan.messages (ix a)).get v) a wc)) :
    RunsB v m₀ B (detCont π t plan par u send release wc tr) (move π t v plan par wc G tr) := by
  unfold detCont move
  cases h : accepted digestLands tr with
  | none => exact runsB_pure v m₀ B _
  | some a =>
    dsimp only
    refine RunsB.next v m₀ B _ (runsB_runStageAt π t v m₀ B u _ (hall a h) ?_)
    unfold foundAt
    cases hf : allSome ((trials par ((plan.messages (ix a)).get v) a wc).eval (ansAt π t)) with
    | none => exact runsB_pure v m₀ B _
    | some f =>
      exact RunsB.bind v m₀ B (g := G a f) (g' := id) (hrel a f) fun _ ↦
        RunsB.next v m₀ B _ (runsB_pure v m₀ B _)

end tail

/-! ## The honest trials -/

section trials

variable [Params] (P : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z))
  (t : (Z → X) × (X → Z) × (X → Z))

/-- **The registry of the honest trials at `t`**: the `h` cells (capacities), the `k` cells
(rates) and the `k'` cells (intermediate rates) of every active key below the cutoff. -/
noncomputable def trialReg : Registry X Z :=
  ((leanSphincs.Quantum.Selection.activeKeys ×ˢ Finset.range leanSphincs.Quantum.Selection.selectionCutoff).image
      fun kc ↦ FixedTrial.trialCap P data π t.2.1 t.2.2 kc.1 kc.2,
    (leanSphincs.Quantum.Selection.activeKeys ×ˢ Finset.range leanSphincs.Quantum.Selection.selectionCutoff).image
      fun kc ↦ FixedTrial.trialRate P data kc.1 kc.2,
    (leanSphincs.Quantum.Selection.activeKeys ×ˢ Finset.range leanSphincs.Quantum.Selection.selectionCutoff).image
      fun kc ↦ FixedTrial.trialXi P data π t.2.1 kc.1 kc.2)

theorem sOf_trialInput (i : Index) (l : Layer) (c : ℕ) :
    sOf (trialInput P data i l c) = (FixedTrial.trialRate P data (keyAt i l) c, 0) := by
  have hl : (trialInput P data i l c).val.length < 136 := by
    rw [show (trialInput P data i l c).val = Qrom.Assembly.Commit.keyTrial P data (keyAt i l) c
      from rfl, FixedTrial.keyTrial_length66]
    norm_num
  rw [sOf, absorbOne_eq hl, Equiv.apply_symm_apply]
  rfl

theorem mOf_trialInput (i : Index) (l : Layer) (c : ℕ) :
    (mOf π t (trialInput P data i l c)).1 = FixedTrial.trialXi P data π t.2.1 (keyAt i l) c := by
  rw [mOf, sOf_trialInput, FixedTrial.trialXi_eq, zero_add]

theorem cOf_trialInput (i : Index) (l : Layer) (c : ℕ) :
    cOf π t (trialInput P data i l c) = FixedTrial.trialCap P data π t.2.1 t.2.2 (keyAt i l) c := by
  rw [cOf, mOf_trialInput, FixedTrial.trialCap_eq, mOf, sOf_trialInput, zero_add]

theorem inReg_trialInput {i : Index} (hi : Landed i) (l : Layer) {c : ℕ}
    (hc : c < leanSphincs.Quantum.Selection.selectionCutoff) :
    InReg π t (trialReg P data π t) (trialInput P data i l c) := by
  have hm : (keyAt i l, c) ∈ leanSphincs.Quantum.Selection.activeKeys ×ˢ
      Finset.range leanSphincs.Quantum.Selection.selectionCutoff :=
    Finset.mem_product.mpr ⟨leanSphincs.Quantum.Selection.keyAt_mem_activeKeys hi l,
      Finset.mem_range.mpr hc⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cOf_trialInput]
    exact Finset.mem_image.mpr ⟨_, hm, rfl⟩
  · rw [sOf_trialInput]
    exact Finset.mem_image.mpr ⟨_, hm, rfl⟩
  · rw [mOf_trialInput]
    exact Finset.mem_image.mpr ⟨_, hm, rfl⟩

/-- **The answer of the table on a trial is the actual Keccak-256** of `spongePerm t π`. -/
theorem ansAt_trialInput (i : Index) (l : Layer) (c : ℕ) :
    ansAt π t (trialInput P data i l c) =
      FixedTrial.keccakAt π t.2.1 t.2.2 t.1 (trialInput P data i l c).val := by
  show readState (keccakStateEquiv.symm _) = _
  rw [readState, Equiv.apply_symm_apply,
    show (trialInput P data i l c).val = Qrom.Assembly.Commit.keyTrial P data (keyAt i l) c
      from rfl, FixedTrial.keccakAt_keyTrial, ← mOf_trialInput, ← cOf_trialInput]

/-- Every call of the trial reads of a valid index satisfies `p`, if every trial input does. -/
theorem allCalls_tryWord (p : Input → Prop) {i : Index} (l : Layer)
    (hp : ∀ c, c < leanSphincs.Quantum.Selection.selectionCutoff → p (trialInput P data i l c)) :
    ∀ (n c : ℕ), c + n ≤ leanSphincs.Quantum.Selection.selectionCutoff →
      AllCalls p (tryWord P data i l n c)
  | 0, _, _ => trivial
  | n + 1, c, hc => by
    refine ⟨hp c (by omega), fun y ↦ ?_⟩
    beta_reduce
    split
    · trivial
    · exact allCalls_tryWord p l hp n (c + 1) (by omega)

theorem allCalls_trials (p : Input → Prop) (a : Cell)
    (hp : ∀ l c, c < leanSphincs.Quantum.Selection.selectionCutoff →
      p (trialInput P data (ix a) l c)) :
    AllCalls p (trials P data a leanSphincs.Quantum.Selection.selectionCutoff) :=
  allCalls_sequenceFin _ fun l ↦ allCalls_tryWord P data p l (hp l) _ 0 (by omega)

/-- Answers agreeing on the calls give the same evaluation. -/
theorem eval_congr {α : Type} {p : Input → Prop} {ans ans' : Input → HashOutput}
    (h : ∀ q, p q → ans q = ans' q) : ∀ x : Calls α, AllCalls p x → x.eval ans = x.eval ans'
  | .pure _, _ => rfl
  | .call q r, hx => by
    change (r (ans q)).eval ans = (r (ans' q)).eval ans'
    rw [h q hx.1]
    exact eval_congr h (r _) (hx.2 _)

/-- **The answers of the trials at the table are the selections of its Keccak-256.** -/
theorem eval_trials (a : Cell) :
    (trials P data a leanSphincs.Quantum.Selection.selectionCutoff).eval (ansAt π t) =
      fun l ↦ Qrom.Assembly.Commit.selection P data (FixedTrial.keccakAt π t.2.1 t.2.2 t.1)
        (ix a) l := by
  rw [eval_congr (p := fun x ↦ ansAt π t x =
      GraphSigner.answer (FixedTrial.keccakAt π t.2.1 t.2.2 t.1) x)
    (fun _ h ↦ h) _ (allCalls_trials P data _ a fun l c _ ↦ ansAt_trialInput P data π t _ l c)]
  unfold trials
  rw [eval_sequence]
  funext l
  exact eval_tryWord P data _ (ix a) l _ 0

end trials

/-! ## The QRPM signer tail -/

section sign

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (us : Req → Mark M) (m₀ : M) (m : Req)
  {A : QReg} (t : (Z → X) × (X → Z) × (X → Z))

local notation "Co" => @Paths.Joint.Coord p.params
local notation "Rt" => runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)

/-- The public data of the world. -/
noncomputable abbrev wdata : @PublicData p.params :=
  letI := p.params
  publicData (lab (material p P T) y)

/-- The registry of the honest trials of the world at `t`. -/
noncomputable abbrev reg : Registry X Z :=
  letI := p.params
  trialReg (material p P T).P (wdata p P T y) π t

/-- The deterministic tail of the actual signer. -/
noncomputable def detContR (tr : List (Base × HashOutput)) :
    QComp (Kit (@Values p.params) M) A A Resp :=
  letI := p.params
  detCont π t (schedule p P T) (material p P T).P (us m) (Option.map encSignature)
    (fun a g ↦ install π p P T A (some (a, g))) (2^19) tr

/-- **The single response of the actual signer's tail.** -/
noncomputable def responseR (tr : List (Base × HashOutput)) : Resp :=
  letI := p.params
  response π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (Option.map encSignature)
    (2^19) tr

/-- The exact move of the erased label: the stamp of the installed batch, if any. -/
noncomputable def moveR (tr : List (Base × HashOutput)) : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z :=
  letI := p.params
  move π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19)
    (fun a g ↦ stampOf π p P T y f (some (a, g))) tr

theorem allCalls_world (tr : List (Base × HashOutput)) :
    letI := p.params
    ∀ a, accepted digestLands tr = some a →
      AllCalls (InReg π t (reg π p P T y t))
        (trials (material p P T).P (((schedule p P T).messages (ix a)).get (Pruning.world p T y f))
          a (2^19)) := by
  let _ := p.params
  intro a h
  erw [(correct p P T y f).words]
  exact allCalls_trials _ _ _ a fun l c hc ↦ inReg_trialInput _ _ π t (landed_ix h) l hc

/-- **On the invariant, the actual tail is the deterministic tail**, on every branch. -/
theorem contR_branch_eq (tr : List (Base × HashOutput))
    (ρ : Matrix (A × (Rt).D) (A × (Rt).D) ℂ) (hρ : Inv3 (reg π p P T y t) t ρ) (r : Resp) :
    ((Rt).run₂ .instruments (realizeT (Pruning.world p T y f) (Trial.contR π p P T us m tr))).branch
      r ρ =
    ((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
      (detContR π p P T us m (A := A) t tr))).branch r ρ := by
  let _ := p.params
  exact pubCont_branch_eq π t _ _ (reg π p P T y t) _ _ _ _ _ _ tr
    (allCalls_world π p P T y f t tr) ρ hρ r

/-- **The deterministic tail has the single response `responseR`.** -/
theorem returns_detContR (tr : List (Base × HashOutput)) :
    Returns (responseR π p P T y f t tr) ((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
      (detContR π p P T us m (A := A) t tr))) := by
  let _ := p.params
  exact returnsT_detCont π t _ _ _ _ _ _ _ _ tr

/-- **On the invariant, the actual tail has the single response `responseR`.** -/
theorem contR_branch_eq_zero (tr : List (Base × HashOutput))
    (ρ : Matrix (A × (Rt).D) (A × (Rt).D) ℂ) (hρ : Inv3 (reg π p P T y t) t ρ) {r : Resp}
    (hr : r ≠ responseR π p P T y f t tr) :
    ((Rt).run₂ .instruments (realizeT (Pruning.world p T y f) (Trial.contR π p P T us m tr))).branch
      r ρ = 0 := by
  rw [contR_branch_eq π p P T y f us m₀ m t tr ρ hρ r,
    returns_detContR π p P T y f us m₀ m t tr r hr, LinearMap.zero_apply]

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))
include hi

/-- **The deterministic tail moves the erased label by the exact stamp of the installed batch.** -/
theorem runsB_detContR (tr : List (Base × HashOutput)) :
    RunsB (Pruning.world p T y f) ((∅ : Finset Co), m₀) (reg π p P T y t)
      (detContR π p P T us m (A := A) t tr) (moveR π p P T y f t tr) := by
  let _ := p.params
  refine runsB_detCont π t _ _ _ _ _ _ _ _ _ _ (fun a g ↦ ?_) tr (allCalls_world π p P T y f t tr)
  exact runsB_of_runs _ _ _ (runs_install_stamp π p P T y f _ A hi (some (a, g)))
    fun c ↦ eraseB_stamp3 _ _ _ c

/-- **The erased label after the actual tail, at its response, is the exact stamp of the
installed batch**: for every event `C` of the erased label and every state of the invariant. -/
theorem contR_mass_eq (tr : List (Base × HashOutput)) (ρ : Matrix (A × (Rt).D) (A × (Rt).D) ℂ)
    (hρ0 : ρ.PosSemidef) (hρ : Inv3 (reg π p P T y t) t ρ)
    (C : Set (DbReg X Z × Hw X Z)) :
    diagMass {q | eraseB (reg π p P T y t) (dw q.2) ∈ C}
      (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).branch (responseR π p P T y f t tr) ρ) =
    diagMass {q | moveR π p P T y f t tr (eraseB (reg π p P T y t) (dw q.2)) ∈ C} ρ := by
  have h := runsB_detContR π p P T y f us m₀ m t hi tr (A := A) ρ hρ0 C
  rw [tsum_eq_single (responseR π p P T y f t tr) fun r hr ↦ by
    rw [returns_detContR π p P T y f us m₀ m t tr r hr]
    erw [LinearMap.zero_apply]
    exact diagMass_zero _] at h
  rw [contR_branch_eq π p P T y f us m₀ m t tr ρ hρ]
  exact h

omit hi

/-! ### The response -/

/-- **The response is `none` or an assembled signature.** -/
theorem answer_cases (tr : List (Base × HashOutput)) :
    letI := p.params
    responseR π p P T y f t tr = none ∨
      ∃ a found, accepted digestLands tr = some a ∧
        responseR π p P T y f t tr = some (encSignature (assemble (wdata p P T y)
          (HiddenGraph.coordinates (material p P T).ots (material p P T).fts
            (lab (material p P T) y)) a found)) := by
  let _ := p.params
  unfold responseR response
  cases h : accepted digestLands tr with
  | none => exact .inl rfl
  | some a =>
    cases hf : foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19) a with
    | none => exact .inl (by simp only [hf, Option.map_none])
    | some found =>
      refine .inr ⟨a, found, rfl, ?_⟩
      simp only [hf, Option.map_some]
      erw [(correct p P T y f).signature]

/-- **On a committed table, the response is the assembled signature of the stopped
selections.** -/
theorem answer_committed {tr : List (Base × HashOutput)} {a : Cell}
    (h : letI := p.params; accepted digestLands tr = some a)
    (hc : letI := p.params; Qrom.Assembly.Commit.Committed (material p P T).P (wdata p P T y)
      (FixedTrial.keccakAt π t.2.1 t.2.2 t.1)) :
    letI := p.params
    ∃ found : Found,
      encodingsWith (2^19) (FixedTrial.keccakAt π t.2.1 t.2.2 t.1) (material p P T).P
        (wdata p P T y) (ix a) = some found ∧
      (∀ l, Qrom.Assembly.Commit.selection (material p P T).P (wdata p P T y)
        (FixedTrial.keccakAt π t.2.1 t.2.2 t.1) (ix a) l = some (found l)) ∧
      responseR π p P T y f t tr = some (encSignature (assemble (wdata p P T y)
        (HiddenGraph.coordinates (material p P T).ots (material p P T).fts
          (lab (material p P T) y)) a found)) := by
  let _ := p.params
  obtain ⟨found, hf, hs⟩ := Qrom.Assembly.Commit.Committed.encodingsWith_spec hc (landed_ix h)
  refine ⟨found, hf, hs, ?_⟩
  have ht : foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19) a =
      some found := by
    unfold foundAt
    erw [(correct p P T y f).words]
    rw [show (2 : ℕ) ^ 19 = leanSphincs.Quantum.Selection.selectionCutoff from rfl,
      eval_trials _ _ π t a]
    exact hf
  unfold responseR response
  rw [h]
  simp only [ht, Option.map_some]
  erw [(correct p P T y f).signature]

/-- The invariant's support condition from the frozen register: hardwired cells inside a register
off the registry are off the registry. -/
theorem offW_store {W F : Hw X Z} (hW : Within W F) (hF : OffW (reg π p P T y t) F) :
    OffW (reg π p P T y t) W :=
  offW_of_within hW hF

end sign

end leanSphincs.QuantumGame.Qrpm.DeployTrial
