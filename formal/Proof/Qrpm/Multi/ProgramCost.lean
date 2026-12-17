module

public import Proof.Qrpm.Multi.Program
public import Proof.Qrpm.Assembly.GraphCostVerify
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-!
# The charges of the joint program

Every ledger of the joint machine with free record and program ports, at most `r` per read and
at most `d` per sponge port, bounds the realized joint program on every path:

* `publishSign_charge`: one user's staged signer makes at most `3 (L + numLayers 2^19)` reads.
* `issueₙ_cost`: the same for a request of user `i` in its lane, read in the global ledger.
* `verdictₙ_cost`: the verdict makes at most `3 · 920` reads and no sponge call.
* `programmedₙ_charge`: `d (6 (P q)) + 3 r (L + numLayers 2^19) B + 3 r 920` for a multi-user
  adversary with `q` layers of width `P` and `B` signing requests in total: the setup is free,
  each layer is `6 P` sponge calls of the simulation, each request one signer.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.leanSphincs.Security.GraphView
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private Stopped
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)

/-- **One user's staged signer**: three reads per staged query, installation free. -/
theorem publishSign_charge (P : Word) (T : Table) (R : Bases) (us : Req → Mark M)
    (κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ) {r : ℕ}
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r)
    (v : (s : @Joint.Coord p.params) → @Values p.params s) (m : Req) (B : QReg) :
    IFreeM.IsChargeBound (realizeT v (publishSign π p P T R us m B)) (portCharge κ)
      (3 * r * (scanCutoff p + @numLayers p.params * 2 ^ 19)) := by
  let _ := p.params
  exact GraphSigner.publishing_cost κ _ _ _ _ _ _ _ hz
    (fun x ↦ ask_charge v κ hr π (us m) B x) (fun _ _ ↦ install_charge π p P T B v κ hz hp _)

variable {n P : ℕ} (A : Fin n → Word)
  (κ : (@Machineₙ p.params M n).Port → ℕ) {d r : ℕ}
  (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0)
  (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r)
include hz hp hr

/-- **The charge of a request**, in the global ledger. -/
theorem issueₙ_cost (data : Fin n → Table × @PublicData p.params) (R : Fin n → Bases)
    (us : Req → Mark M) (w : @World p.params n) (i : Fin n) (m : Req) (B : QReg) :
    IFreeM.IsChargeBound (realizeT w (issueₙ π p A data R us i m B)) (portCharge κ)
      (3 * r * (scanCutoff p + @numLayers p.params * 2 ^ 19)) := by
  let _ := p.params
  exact liftₙ_cost i κ w (publishSign_charge π p (A i) _ (R i) us _
    (fun _ ↦ hz _) (fun _ ↦ hp _) (fun _ ↦ hr _) _ m B)

omit hz hp in
/-- **The verdict makes at most `3 · 920` reads.** -/
theorem verdictₙ_cost (data : Fin n → Table × @PublicData p.params) (w : @World p.params n)
    (o : Output n) :
    IFreeM.IsChargeBound (realizeT w (verdictₙ (M := M) π p A data o)) (portCharge κ)
      (3 * r * 920) := by
  let _ := p.params
  unfold verdictₙ
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (tag_charge w κ hr π U _ _
    (GraphCost.within_verifyProg _ _ _ _)) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono
      (Nat.add_zero _).le

/-- **The joint program on every path**: the free setup, `6 P` sponge calls per layer, one signer
per request, one verdict. -/
theorem programmedₙ_charge (hd : ∀ i, κ (.inl (.inl (.inl i))) ≤ d) {q B s : ℕ}
    {b : Adversary n P Parallel.Rpm} (hb : Bounded b q B s) (R : Fin n → Bases)
    (us : Req → Mark M) (w : @World p.params n) :
    IFreeM.IsChargeBound (realizeT w (programmedₙ π p A R us b)) (portCharge κ)
      (d * (6 * (P * q)) + 3 * r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * B +
        3 * r * 920) := by
  let _ := p.params
  have ht := taggedBounded_simSerial π hb
  unfold programmedₙ
  rw [realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (setupₙ_cost π p A κ hz hp w) fun data ↦ ?_).mono
    (Nat.zero_add _).le
  erw [realizeT_bind₂]
  exact FreeM₂.isChargeBound_bind
    (Keyed.cost_template id (issueₙ π p A data R us) w κ hd
      (fun i m B ↦ issueₙ_cost π p A κ hz hp hr data R us w i m B) _
      (Multi.charge_logSigns _ [] (ht _).1) (Multi.charge_logSigns _ [] (ht _).2.1))
    fun o ↦ verdictₙ_cost π p A κ hr data w o

end leanSphincs.QuantumGame.Multi.Qrpm
