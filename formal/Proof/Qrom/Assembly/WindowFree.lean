module

public import Proof.Qrom.Assembly.CommitTrials
public import Proof.Qrom.Assembly.PrunedBound

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (isChargeBound_compile)
open scoped Classical

section domain

variable [Params] (A : PublicParameter) (d : PublicData)

theorem trial_length {z : Address} (hz : z ∈ Commit.trialAddrs A d) : z.1 = 66 := by
  obtain ⟨i,_,l,c,_,rfl⟩ := (Commit.mem_trialCells A d address).1 hz
  rw [Commit.trialInput_val]
  change ((Commit.keyTrial A d _ c).length : ZMod 843) = _
  rw [Commit.keyTrial_length, leanSphincs.Quantum.Selection.encLength_eq]
  decide

theorem window_outside_trials (m : Req) (w : Word) (L : ℕ) {z : Address}
    (hz : z ∈ window (location A d m) (base w) L) : z ∉ Commit.trialAddrs A d := by
  obtain ⟨i,_,rfl⟩ := Diagonal.mem_window.mp hz
  intro ht
  have hl := trial_length A d ht
  change ((digestInput A d _ _).val.length : ZMod 843) = 66 at hl
  rw [location_len] at hl
  exact (by decide : (120 : ZMod 843) ≠ 66) hl

theorem clear_outside_trials (m : Req) (w : Word) (L : ℕ) (B : QReg) (x x' : B × Store)
    (h : ∀ z ∉ Commit.trialAddrs A d, x.2.1.1 z = x'.2.1.1 z) (hh : x.2.2 = x'.2.2) :
    x ∈ clear A d L B m w ↔ x' ∈ clear A d L B m w := by
  change (¬∃ z ∈ window (location A d m) (base w) L, (x.2.1.1 z).isSome ∨ (x.2.2.1.1 z).isSome) ↔ _
  unfold clear
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hh]
  exact not_congr (exists_congr fun z ↦ and_congr_right fun hz ↦ by
    rw [h z (window_outside_trials A d m w L hz)])

noncomputable def trialCharge (T : Finset Address) : Machine.Port → ℕ
  | .inl (.inr (.programH z _)) => if z ∈ T then 1 else 0
  | _ => 0

end domain

variable (p : Profile) (P : Word) (w : @World p.params)

/-- The initial fetch exposes the root only. For counter trials one needs
the complete public messages, obtained from the assigned labels. -/
noncomputable def trialData : @PublicData p.params :=
  letI := p.params
  publicData (Y p P (tab w) (rows w))

theorem implements_world :
    letI := p.params
    Implements (schedule p P (tab w)) (par p P (tab w)) w (trialData p P w)
      (coords p P (tab w) (Y p P (tab w) (rows w))) := by
  let _ := p.params
  have h := correct p P (tab w) (rows w)
  rwa [assign_rows_tab] at h

theorem root_trialData :
    letI := p.params
    (data p P w).root = (trialData p P w).root := by
  let _ := p.params
  exact (implements_world p P w).root

noncomputable def trialSet :=
  letI := p.params
  Commit.trialAddrs (par p P (tab w)) (trialData p P w)

theorem clear_trialData (m : Req) (u : Word) (L : ℕ) (B : QReg) :
    letI := p.params
    clear (par p P (tab w)) (data p P w) L B m u =
      clear (par p P (tab w)) (trialData p P w) L B m u := by
  let _ := p.params
  have hl : location (par p P (tab w)) (data p P w) m =
      location (par p P (tab w)) (trialData p P w) m := by
    funext b
    unfold location
    exact congrArg address (congrArg (fun r ↦ digestAddr (par p P (tab w)) r (decMessage m) b)
      (root_trialData p P w))
  unfold clear
  rw [hl]

theorem emit_free (B : QReg) (s : @Graph.Act p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (emit B (par p P (tab w)) (reader p P (tab w)) s))
      (portCharge (trialCharge (trialSet p P w))) 0 := by
  let _ := p.params
  refine fetch_cost_get w _ _ rfl ?_
  refine Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ put_cost p B w _ _ _ ?_
  have he := payload_eq p P (tab w) (rows w) s
  rw [assign_rows_tab] at he
  rw [he, trialCharge, ite_eq_right]
  intro ht
  have hl := trial_length (par p P (tab w)) (trialData p P w) ht
  obtain ⟨k,hk,hlen⟩ := Graph.length_input (Graph.parT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.otsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.ftsT (Graph.shakeOf P (tab w)) (decSeed zeros))
    (Graph.surT (Graph.shakeOf P (tab w)) (decSeed zeros)) s (rows w)
  have hne : ∀ n : ℕ, n = 42 + 20*k → (n : ZMod 843) ≠ 66 := by
    intro n hn heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_ofNat_of_lt (by norm_num)] at hv
    omega
  exact hne _ hlen hl

theorem install_free (B : QReg) (g : @Batch p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (install p P (tab w) B g))
      (portCharge (trialCharge (trialSet p P w))) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_free p P w B s

theorem setup_free :
    letI := p.params
    IFreeM.IsChargeBound (setup p P w) (portCharge (trialCharge (trialSet p P w))) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_free p P w U none) fun _ ↦ ?_
  all_goals exact fetch_cost_get w _ _ rfl (IFreeM.isChargeBound_pure _ _)

theorem issue_free {B : QReg} (m : Req) (E : QReg) (e : B ≃ U × E) (u : Word) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (framed (issue p P w u) m E e))
      (portCharge (trialCharge (trialSet p P w))) 0 := by
  let _ := p.params
  refine cost_framed (issue p P w u) w _ E e ?_
  refine (publishing_cost _ _ _ _ _ _ _ _ (fun _ ↦ rfl)
    (fun x ↦ ask_charge p _ (r := 0) (fun _ ↦ le_rfl) w (par p P (tab w)) B x)
    (fun _ _ ↦ install_free p P w B _)).mono ?_
  rw [Nat.zero_mul]

theorem judge_free (o : Output) :
    letI := p.params
    IFreeM.IsChargeBound (judge p P w o) (portCharge (trialCharge (trialSet p P w))) 0 := by
  let _ := p.params
  unfold judge
  dsimp only
  erw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (n₂ := 0) (charge_readLift w _
    (isChargeBound_compile _ _ (hcall_charge p _ (r := 0) (fun _ ↦ le_rfl) U) _ _
      (within_verify P (tab w) zeroBases _ _ _))) fun _ ↦ IFreeM.isChargeBound_pure _ _).mono ?_
  simp

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
