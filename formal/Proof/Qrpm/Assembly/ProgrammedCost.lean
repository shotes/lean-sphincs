module

public import Proof.Qrpm.Assembly.Programmed
public import Proof.Qrpm.Assembly.InstallCost
public import Proof.Qrom.Assembly.MassSources

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open IPFunctor Paths Core GraphCost Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Concrete _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  {b : Adversary Ports} {q s : ℕ}
  (κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ)

theorem programmed_charge {d r : ℕ} (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ w, κ (.inl (.inr w)) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (hd : ∀ i, κ (.inl (.inl (.inl i))) ≤ d)
    (hb : Bounded b q s) (w : (j : @Joint.Coord p.params) → @Values p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed π p P R us uv b)) (portCharge κ)
      (d * (6 * q) + (3*r) * (scanCutoff p + @numLayers p.params * 2^19) * s + (3*r) * 920) := by
  let _ := p.params
  refine Fetch.cost w κ hz _ fun t ↦ ?_
  unfold start
  rw [realizeT_bind₂]
  refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (install_charge π p P t U w κ hz hp none)
    fun _ ↦ Fetch.cost w κ hz _ fun d' ↦ ?_) (Nat.zero_add _).le
  have hs (m : Req) (B : QReg) :
      IFreeM.IsChargeBound (realizeT w (publishSign π p P t R us m B)) (portCharge κ)
        ((3*r) * (scanCutoff p + numLayers * 2^19)) :=
    publishing_cost κ _ _ _ _ _ _ _ hz (fun x ↦ ask_charge w κ hr π (us m) B x)
      (fun _ _ ↦ install_charge π p P t B w κ hz hp _)
  dsimp only [recorded]
  erw [realizeT_bind₂]
  refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (n₁ := 0)
    (IFreeM.isChargeBound_pure _ _) fun _ ↦ ?_) (Nat.zero_add _).le
  erw [realizeT_bind₂]
  refine FreeM₂.isChargeBound_bind (cost_logged id _ w κ hd hs (bounded_simulate π hb) _) fun o ↦ ?_
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (tag_verify_charge w κ hr π uv P t _ _)
    fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (Nat.add_zero _).le

theorem programmed_sponge (hb : Bounded b q s) (w : (j : @Joint.Coord p.params) → @Values p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed π p P R us uv b))
      (portCharge fun i ↦ if extCls X Z (Finset (@Joint.Coord p.params) × M)
        (recSpec (@Joint.Coord p.params) M) i then 0 else 1) (6*q) :=
  (programmed_charge π p P R us uv _ (d := 1) (r := 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hb w).mono (by simp)

theorem programmed_reads (hb : Bounded b q p.limit) (w : (j : @Joint.Coord p.params) → @Values p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed π p P R us uv b))
      (portCharge fun i ↦ if Qrom.Mass.readPort (X := X) (Z := Z) (S := @Joint.Coord p.params)
        (M' := M) i then 1 else 0) (graphReads p) := by
  refine (programmed_charge π p P R us uv _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ Nat.zero_le _) hb w).mono ?_
  have h : scanCutoff p = limit p := by cases p <;> rfl
  rw [h, graphReads]
  exact le_of_eq (by ring)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
