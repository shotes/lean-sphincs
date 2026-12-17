module

public import Proof.Qrom.Assembly.Install
public import Proof.Qrom.Assembly.AdaptiveCost
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Security.GraphView Security.PrunedGraph Concrete _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (compile isChargeBound_compile)
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped ENNReal

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (b : Adversary OnlyH)
  (v : @Graph.Act p.params → DigestResponse)

noncomputable def publishSign : Answer (@Circuit _ (@Values p.params) p.params) :=
  letI := p.params
  fun m B ↦ publishing (schedule p P T) (par p P T) (ask (par p P T) B) (Option.map encSignature)
    (fun a f ↦ install p P T B (some (a,f))) (2^19) (scanCutoff p) (base (R m)) (decMessage m)

/-- The only argument of `start` made from SHAKE is a completion of the public slot.
The adversary receives the root and public nodes, never the completion. -/
noncomputable def start : QComp (@Circuit _ (@Values p.params) p.params) U U (Output × Bool) :=
  letI := p.params
  (install p P T U none).bind fun _ ↦ (schedule p P T).initial.next fun d ↦
    let pk := P.toList ++ bytesLE hashBytes d.root
    QuantumComp₂.bind (template hPort (publishSign p P T R)
      (logged (b (pk ++ (Surrogates.nodes p T).flatten)))) fun o ↦
      QuantumComp₂.map (fun r ↦ (o,r)) (readLiftQ _ (compile (hcall (M := Selector.Memory) U)
        (Gen.verify (progHashes P T R) pk o.1.1.toList o.1.2)))

noncomputable def programmed : QComp (@Circuit _ (@Values p.params) p.params) U U (Output × Bool) :=
  letI := p.params
  (boundary (fun _ : Graph.Act ↦ DigestResponse)).next fun t ↦ start p P t R b

theorem publishSign_legal (m : Req) (B : QReg) : Legal (publishSign p P T R m B) := by
  let _ := p.params
  exact publishing_legal _ _ _ _ _ _ _ (port := ask (par p P T) B)
    (fun _ ↦ ⟨disc_readLift _ _, keepsLab_readLift _⟩) (fun _ _ ↦ install_legal ..)

theorem programmed_legal : Legal (programmed p P R b) := by
  let _ := p.params
  refine Fetch.legal _ fun t ↦ (install_legal p P t U none).bind fun _ ↦ Fetch.legal _ fun d ↦ ?_
  refine Legal.bind ⟨disc_template hPort (fun m B ↦ (publishSign_legal p P t R m B).disc) _,
    keeps_template hPort (fun m B ↦ (publishSign_legal p P t R m B).keeps) _⟩ fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

theorem start_congr {t : Table} (h : t Surrogates.slot = T Surrogates.slot) :
    start p P t R b = start p P T R b := by
  let _ := p.params
  have hp : par p P t = par p P T := par_congr p P T t
  have hs : schedule p P t = schedule p P T := by
    unfold schedule
    rw [surrogate_congr p P T h]
  have he (pk m σ : Bytes) : Gen.verify (progHashes P t R) pk m σ =
      Gen.verify (progHashes P T R) pk m σ := verify_eq_of_hash rfl _ _ _
  have hsign : publishSign p P t R = publishSign p P T R := by
    funext m B
    simp only [publishSign, hp, hs, install_congr p P T _ h]
  simp only [start, hsign, he, hs, nodes_congr p T h, install_congr p P T _ h]

noncomputable def Y : @CanonicalGraphLabels p.params :=
  letI := p.params
  Graph.labels (Graph.surT (Wots.shakeTable P T) Wots.privSeed) v

theorem correct :
    letI := p.params
    Implements (schedule p P T) (par p P T) (assign v T) (publicData (Y p P T v))
      (coords p P T (Y p P T v)) := by
  let _ := p.params
  exact implements_secret (Chunks.shakeBytes_profile p) _ P T v _ (label_get _ v T)

theorem publishSign_erases (m : Req) (B : QReg) :
    letI := p.params
    Erases ((Graph.Tg p P T).toLazy.hwOf v) (assign v T) (publishSign p P T R m B)
      (compile (gcall B) (request p P T R (Y p P T v) m)) := by
  let _ := p.params
  exact publishing_erases _ _ _ _ _ _ _ (correct p P T v)
    (fun x ↦ (ask_faithful _ _ _ B x).erase) (fun _ _ ↦ install_erases_rows ..)

theorem programmed_erases :
    letI := p.params
    Erases ((Graph.Tg p P T).toLazy.hwOf v) (assign v T) (programmed p P R b)
      (graphQ p b P T R (P.toList ++ Graph.rootV p v) (Y p P T v)) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [start_congr p P T R b (boundary_get T v)]
  refine install_erases (install_erases_rows p P T U v none) (Fetch.erases _ ?_)
  have hr : bytesLE hashBytes (publicData (Y p P T v)).root = Graph.rootV p v := by
    rw [Graph.rootV, Graph.take_bytesLE]
    exact congrArg (fun o ↦ bytesLE hashBytes (truncateHash o))
      (Graph.labels_active _ v Graph.rootAct)
  rw [(correct p P T v).root, hr]
  have h := erases_template hPort (publishSign_erases p P T R v)
    (logged (b (P.toList ++ Graph.rootV p v ++ (Surrogates.nodes p T).flatten)))
  rw [erased_eq] at h
  let keep : Update Selector.Memory := fun x ↦ keepUpd (address x)
  exact h.bind fun o ↦ (Erases.read (compileH_erases (assign v T) U keep _)).map _

noncomputable def programmedWin (m : @Selector.Memory p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R DigestResponse Address ((Graph.Tg p P T).toLazy.hwOf v) (∅, m)).evalDist₂
    .instruments (realizeT (assign v T) (programmed p P R b)) (SubState.basis ()) Won

theorem rankedWin_le_programmed (m : @Selector.Memory p.params) :
    Graph.rankedWin p b ≤
    letI := p.params
    avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v ↦ programmedWin p P T R b v m := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine (rankedWin_le_runtime1 () p b).trans (le_of_eq ?_)
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ avg_congr fun v ↦ ?_
  exact congrArg (· Won) ((programmed_erases p P T R b v).law (∅, m) (SubState.basis ())).symm

variable (κ : (recHwSpec DigestResponse Address (@Graph.Act p.params ⊕ Chunks.Loc)
    (@Selector.Memory p.params)).Port → ℕ) {b : Adversary OnlyH} {q s : ℕ}

theorem programmed_charge {d r : ℕ} (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ w, κ (.inl (.inr w)) = 0)
    (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ r) (hd : κ (.inl (.inl (.inl .h))) ≤ d)
    (hb : Bounded b q s) (w : (j : @Graph.Act p.params ⊕ Chunks.Loc) → @Values p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed p P R b)) (portCharge κ)
      (d * q + r * (scanCutoff p + @numLayers p.params * 2 ^ 19) * s + r * 920) := by
  let _ := p.params
  have hi (t : Table) (B : QReg) (g : Batch) :
      IFreeM.IsChargeBound (realizeT w (install p P t B g)) (portCharge κ) 0 :=
    batch_zero κ fun i _ ↦ emit_cost B _ _ i w κ hz hp
  refine Fetch.cost w κ hz _ fun t ↦ ?_
  unfold start
  rw [realizeT_bind₂]
  refine IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (hi t U none) fun _ ↦
    Fetch.cost w κ hz _ fun d' ↦ ?_) (Nat.zero_add _).le
  have hs (m : Req) (B : QReg) :
      IFreeM.IsChargeBound (realizeT w (publishSign p P t R m B)) (portCharge κ)
        (r * (scanCutoff p + numLayers * 2^19)) :=
    publishing_cost κ _ _ _ _ _ _ _ hz (fun x ↦ ask_charge p κ hr w (par p P t) B x)
      (fun _ _ ↦ hi t B _)
  erw [realizeT_bind₂]
  refine FreeM₂.isChargeBound_bind (cost_logged hPort _ w κ (fun _ ↦ hd) hs hb _) fun o ↦ ?_
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift w κ
    (isChargeBound_compile _ _ (hcall_charge p κ hr U) _ _
      (within_verify P t R _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono (Nat.add_zero _).le

theorem programmed_sponge (hb : Bounded b q s) (w : (j : @Coordinates.Coord p.params) →
    @Coordinates.Val p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed p P R b))
      (portCharge fun i ↦ if extCls DigestResponse Address
        (Finset (@Coordinates.Coord p.params) × @Selector.Memory p.params)
        (recSpec (@Coordinates.Coord p.params) (@Selector.Memory p.params)) i then 0 else 1) q :=
  (programmed_charge p P R _ (d := 1) (r := 0) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) le_rfl hb w).mono (by simp)

theorem programmed_reads (hb : Bounded b q p.limit) (w : (j : @Coordinates.Coord p.params) →
    @Coordinates.Val p.params j) :
    IFreeM.IsChargeBound (realizeT w (programmed p P R b))
      (portCharge fun i ↦ if Mass.readPort (X := DigestResponse) (Z := Address)
        (S := @Coordinates.Coord p.params) (M' := @Selector.Memory p.params) i then 1 else 0) (2^60) :=
  (programmed_charge p P R _ (d := 0) (r := 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ le_rfl) (Nat.zero_le _) hb w).mono (by
      rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.one_mul, Nat.mul_comm]
      exact reads_limit_le p)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
