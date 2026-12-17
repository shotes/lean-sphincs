module

public import Proof.Qrom.Assembly.Adaptive
public import Proof.Quantum.StaticWave.StageCost
public import Proof.Qrpm.Assembly.GraphCostVerify
public import Proof.Qrom.Assembly.MassSources

@[expose] public section

/-!
# The calls of the realized adaptive template on every path

`Staged.adaptive p P R b` realized at any hidden values makes, along **every** path:

* `adaptive_sponge`: at most `q` sponge-port calls for an adversary with `q` direct calls;
  the signer and the verifier make none;
* `adaptive_reads`: at most `s (scanCutoff p + numLayers 2^19) + 920` read-port calls for `s`
  signing requests (`GraphSigner.staged_cost`, one read per selector query, and the `920` calls of
  the verifier on every path, `GraphCost.pathCost_verify`), and at most `2^60` at `s = p.limit`
  (`adaptive_reads_limit`).

Record ports cost nothing in both ledgers. The general statement is `adaptive_charge`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Security.GraphView Security.PrunedGraph Concrete _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid IPFunctor
open Qrpm.Core (Prog compile Within isChargeBound_compile)
open Qrpm.GraphCost (PathCost PathCost.pure PathCost.map PathCost.le pathCost_query pathCost_verify)
open leanSphincs.Quantum.Truncation (scanCutoff)

/-- The call hashes: `1` call on every path, none on `112`-byte inputs. -/
theorem pathCost_progHashes (P : Word) (T : Table) (R : Bases) (x : Bytes) :
    PathCost ((progHashes P T R).keccak256 x) (x.length / 136 + 1) fun _ ↦ True := by
  unfold progHashes
  dsimp only
  split
  · exact PathCost.pure trivial
  · exact PathCost.map _ ((pathCost_query x).le (Nat.le_add_left _ _)) fun _ _ ↦ trivial

/-- **The verifier over the call hashes makes at most `920` calls on every path.** -/
theorem within_verify (P : Word) (T : Table) (R : Bases) (pk m σ : Bytes) :
    Within (Gen.verify (progHashes P T R) pk m σ) 920 :=
  (pathCost_verify _ (pathCost_progHashes P T R) pk m σ).within

theorem charge_map {M : Type} [Fintype M] [DecidableEq M] {B C : QReg} {α β : Type}
    {κ : (hwReadSpec DigestResponse Address M).Port → ℕ} {n : ℕ}
    {x : QComp (hwReadSpec DigestResponse Address M) B C α} (f : α → β)
    (h : IFreeM.IsChargeBound x (portCharge κ) n) :
    IFreeM.IsChargeBound (x.map f) (portCharge κ) n := by
  rw [QuantumComp₂.map_eq_bind_pure]
  exact (FreeM₂.isChargeBound_bind h fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono
    (Nat.add_zero n).le

section charge

variable {S : Type} [DecidableEq S] {D : S → Type} (p : Profile)
  (κ : (recHwSpec DigestResponse Address S (@Selector.Memory p.params)).Port → ℕ) {r : ℕ}
  (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r)

include hr

theorem readCharge_le (c : HwRead DigestResponse Address (@Selector.Memory p.params)) :
    readCharge κ (.inr c) ≤ r :=
  hr _

/-- A selector query is one read. -/
theorem ask_charge (v : (s : S) → D s) (A : @PublicParameter p.params) (B : QReg)
    (x : Input) :
    IFreeM.IsChargeBound (realizeT v (letI := p.params; ask A B x)) (portCharge κ) r := by
  let _ := p.params
  refine charge_readLift v κ ?_
  unfold Selector.query
  exact charge_map _ ((isChargeBound_readCall _ _ B).mono (readCharge_le p κ hr _))

/-- One classical read per verifier call. -/
theorem hcall_charge (B : QReg) (x : Bytes) :
    IFreeM.IsChargeBound (hcall (M := @Selector.Memory p.params) B x) (portCharge (readCharge κ)) r := by
  unfold hcall
  exact charge_map _ ((isChargeBound_readCall _ _ B).mono (readCharge_le p κ hr _))

variable (hz : ∀ T, κ (.inr T) = 0)
include hz

/-- **A signing request**: one read per trial of the staged signer. -/
theorem sign_charge (R : Bases) (v : (s : S) → D s) (plan : @Plan p.params S D)
    (A : @PublicParameter p.params) (m : Req) (B : QReg) :
    IFreeM.IsChargeBound (realizeT v (sign p R plan A m B)) (portCharge κ)
      (r * (scanCutoff p + @numLayers p.params * 2 ^ 19)) := by
  let _ := p.params
  exact staged_cost v κ hz (fun x ↦ ask_charge p κ hr v A B x) plan A _ _ _ _ _

variable {d : ℕ} (hd : κ (.inl (.inl (.inl .h))) ≤ d) {b : Adversary OnlyH} {q s : ℕ}
  (hb : Bounded b q s)
include hd hb

theorem play_charge (P : Word) (T : Table) (R : Bases) (v : (s : S) → D s)
    (plan : @Plan p.params S D) (A : @PublicParameter p.params) (nodes pk : Bytes) :
    IFreeM.IsChargeBound (realizeT v (play p P T R plan b A nodes pk)) (portCharge κ)
      (d * q + r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * s + r * 920) := by
  let _ := p.params
  unfold play
  erw [realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (cost_logged hPort (sign p R plan A) v κ (fun _ ↦ hd)
    (fun m B ↦ sign_charge p κ hr hz R v plan A m B) hb _) fun o ↦ ?_)
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift v κ
    (isChargeBound_compile _ _ (hcall_charge p κ hr U) _ _
      (within_verify P T R _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono ?_
  exact (Nat.add_zero _).le

theorem run_charge (P : Word) (T : Table) (R : Bases) (v : (s : S) → D s)
    (plan : @Plan p.params S D) (A : @PublicParameter p.params) (nodes : Bytes) :
    IFreeM.IsChargeBound (realizeT v (run p P T R plan b A nodes)) (portCharge κ)
      (d * q + r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * s + r * 920) := by
  let _ := p.params
  exact Fetch.cost v κ hz _ fun _ ↦ play_charge p κ hr hz hd hb P T R v plan A nodes _

end charge

variable (p : Profile) (P : Word) (R : Bases) {b : Adversary OnlyH} {q s : ℕ}
  (κ : (recHwSpec DigestResponse Address (@Graph.Act p.params ⊕ Chunks.Loc)
    (@Selector.Memory p.params)).Port → ℕ)

/-- **The realized adaptive template on every path**, for any ledger with free record ports:
`d` per direct call, `r` per read. -/
theorem adaptive_charge {d r : ℕ} (hz : ∀ T, κ (.inr T) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (hd : κ (.inl (.inl (.inl .h))) ≤ d)
    (hb : Bounded b q s) (w : (j : @Graph.Act p.params ⊕ Chunks.Loc) → @Values p.params j) :
    IFreeM.IsChargeBound (realizeT w (adaptive p P R b)) (portCharge κ)
      (d * q + r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * s + r * 920) := by
  let _ := p.params
  exact Fetch.cost w κ hz _ fun _ ↦ run_charge p κ hr hz hd hb P _ R w _ _ _

/-- **At most `q` sponge calls** on every path. -/
theorem adaptive_sponge (hb : Bounded b q s) (T : Table) (v : @Graph.Act p.params → DigestResponse) :
    IFreeM.IsChargeBound (realizeT (letI := p.params; assign v T) (adaptive p P R b))
      (portCharge fun i ↦ if extCls DigestResponse Address
        (Finset (@Graph.Act p.params ⊕ Chunks.Loc) × @Selector.Memory p.params)
        (recSpec (@Graph.Act p.params ⊕ Chunks.Loc) (@Selector.Memory p.params)) i then 0 else 1) q :=
  (adaptive_charge p P R _ (d := 1) (r := 0) (fun _ ↦ rfl) (fun _ ↦ le_rfl) le_rfl hb _).mono
    (by simp)

/-- **At most `s (scanCutoff p + numLayers 2^19) + 920` read-port calls** on every path. -/
theorem adaptive_reads (hb : Bounded b q s) (T : Table) (v : @Graph.Act p.params → DigestResponse) :
    IFreeM.IsChargeBound (realizeT (letI := p.params; assign v T) (adaptive p P R b))
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Graph.Act p.params ⊕ Chunks.Loc) (M' := @Selector.Memory p.params) i = true then 1 else 0)
      (s * (scanCutoff p + @numLayers p.params * 2 ^ 19) + 920) :=
  (adaptive_charge p P R _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ le_rfl) (Nat.zero_le _) hb
    _).mono (by rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul, Nat.mul_comm])

/-- The read budget at the signing limit. -/
theorem reads_limit_le (p : Profile) :
    p.limit * (scanCutoff p + @numLayers p.params * 2 ^ 19) + 920 ≤ 2 ^ 60 := by
  cases p <;> decide

/-- **At most `2^60` read-port calls** on every path at the signing limit. -/
theorem adaptive_reads_limit (hb : Bounded b q p.limit) (T : Table)
    (v : @Graph.Act p.params → DigestResponse) :
    IFreeM.IsChargeBound (realizeT (letI := p.params; assign v T) (adaptive p P R b))
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Graph.Act p.params ⊕ Chunks.Loc) (M' := @Selector.Memory p.params) i = true then 1 else 0)
      (2 ^ 60) :=
  (adaptive_reads p P R hb T v).mono (reads_limit_le p)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
