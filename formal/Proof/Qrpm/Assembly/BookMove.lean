module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.RoomRun
public import Proof.Qrpm.Assembly.ShadowWorld

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Matrix IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave GraphSigner QuantumBridge
  Security Security.Graph Concrete Completeness _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy
  GraphRuntime.Staged GraphRuntime.Staged.Pruning DeployTrial
open _root_.Quantum.Sponge hiding dw
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) (t : SpongeKeys X Z)
  (us : Req → Mark M) (m₀ : M) (m : Req) (tr : List (Base × HashOutput))
  (j : @Journal p.params) (d : Multiset (@ForsPrice.View p.params)) {A : QReg}

/-- The update changes no data outside the installed structural rows. -/
theorem move_sub (c : DbReg X Z × Hw X Z) :
    Within (moveR π p P T y f t tr c).1 c.1 := by
  let _ := p.params
  rw [moveR_eq]
  cases DeployTrial.issued π p P T y f t tr with
  | none => exact Shadow.Sub.refl c.1
  | some af => exact db_within_stamp3 _ _ _

theorem bad_sub {D D' : DbReg X Z} {W W' : Hw X Z} {a a' : Finset (@Joint.Coord p.params) × M}
    (h : Within D D') (hd : (D,W,a) ∈ bad π p P T y f t j d) :
    (D',W',a') ∈ bad π p P T y f t j d := by
  let _ := p.params
  have he := Event.extendsAll_union (SkeletonMixed.startHw (material p P T) y π f t.2.1 t.2.2 t.1)
    (D := D) (D' := D') h.1 h.2.1 h.2.2
  rcases hd with ⟨hx,hb⟩ | ⟨hx,hb⟩
  · exact .inl ⟨hx,TargetBad.mono he hb⟩
  · exact .inr ⟨hx,TargetBad.mono he hb⟩

theorem erase_bad (s : Store p M) :
    ((eraseB (reg π p P T y t) (dw s)).1, s.2.1, s.2.2) ∈ bad π p P T y f t j d ↔
      s ∈ bad π p P T y f t j d := by
  let _ := p.params
  refine mem_bad_congr_reg ?_ ?_ ?_
  · intro z hz
    exact ite_eq_right hz
  · intro x hx
    exact ite_eq_right hx
  · intro x hx
    exact ite_eq_right hx

/-- **The ledger event satisfies the laws of a bank event.** -/
theorem blind_bad : Blind (M := M) π p P T y t (bad π p P T y f t j d) where
  up h hd := bad_sub π p P T y f t j d h hd
  reg h1 h2 h3 := mem_bad_congr_reg h1 h2 h3

theorem laws_bad : Laws (M := M) π p P T y t (bad π p P T y f t) where
  blind j d := blind_bad π p P T y f t j d
  mono _ _ _ h := bad_mono h
  anti _ h := bad_anti_pages h

/-- Erasing the trial sector does not change a blind event. -/
theorem erase_mem {E : Set (Store p M)} (hE : Blind (M := M) π p P T y t E) (s : Store p M) :
    ((eraseB (reg π p P T y t) (dw s)).1, s.2.1, s.2.2) ∈ E ↔ s ∈ E := by
  let _ := p.params
  refine hE.reg ?_ ?_ ?_
  · intro z hz
    exact ite_eq_right hz
  · intro x hx
    exact ite_eq_right hx
  · intro x hx
    exact ite_eq_right hx

noncomputable abbrev afterScan (A : QReg) :=
  (oracle p m₀).run₂ .instruments (realizeT (world p T y f) (Trial.contR π p P T us m (A := A) tr))

/-- Erase the trial sector before reading the event. Both the old and new labels
have exactly the same shadow interpretation with or without that erasure. -/
theorem cont_massB {E : Set (Store p M)} (hE : Blind (M := M) π p P T y t E)
    (hp : Prepared π p P T y f t) (ρ : SubState (A × Store p M))
    (hf : Inv3 (reg π p P T y t) t ρ.matrix) :
    Cut.mass (A := A) E
      ((afterScan π p P T y f us m₀ m tr A).post ρ (responseR π p P T y f t tr)) ≤
      Cut.mass E ρ := by
  let _ := p.params
  let C : Set (DbReg X Z × Hw X Z) := {c | (c.1,c.2,∅,m₀) ∈ E}
  have he : {a : A × Store p M | a.2 ∈ E} =
      {a | eraseB (reg π p P T y t) (dw a.2) ∈ C} := by
    exact Set.ext fun a ↦ (erase_mem π p P T y t hE a.2).symm.trans hE.hw
  let B := E
  let σ := (afterScan π p P T y f us m₀ m tr A).post ρ (responseR π p P T y f t tr)
  refine (Cut.mass_diag (A := A) B σ).trans_le (le_trans ?_ (Cut.mass_diag (A := A) B ρ).symm.le)
  have h := contR_mass_eq π p P T y f us m₀ m t hp.cap tr (A := A) ρ.matrix ρ.posSemidef hf C
  refine (congrArg (fun S ↦ diagMass S σ.matrix) he).trans_le (h.trans_le (diagMass_mono ?_ _))
  intro a ha
  exact (he ▸ (show a ∈ {a : A × Store p M | eraseB (reg π p P T y t) (dw a.2) ∈ C} from
    hE.up (move_sub π p P T y f t tr _) ha) : a ∈ {a | a.2 ∈ B})

theorem cont_mass (hp : Prepared π p P T y f t) (ρ : SubState (A × Store p M))
    (hf : Inv3 (reg π p P T y t) t ρ.matrix) :
    Cut.mass (A := A) (bad π p P T y f t j d)
      ((afterScan π p P T y f us m₀ m tr A).post ρ (responseR π p P T y f t tr)) ≤
      Cut.mass (bad π p P T y f t j d) ρ :=
  cont_massB π p P T y f t us m₀ m tr (blind_bad π p P T y f t j d) hp ρ hf

theorem cont_charge (A : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (world p T y f) (Trial.contR π p P T us m (A := A) tr))
      (portCharge (Pruning.cost π (material p P T) y f M)) (3 * (numLayers * 2^19)) := by
  let _ := p.params
  let v := world p T y f
  let κ := Pruning.cost π (material p P T) y f M
  have hz := free_path π (material p P T) y f M
  unfold Trial.contR Trial.pubCont
  split
  · exact IFreeM.isChargeBound_pure _ _
  · refine Fetch.cost v κ hz.record _ fun d' ↦ ?_
    refine IFreeM.IsChargeBound.mono (run_cost v κ (fun x ↦ ask_charge v κ (fun _ ↦ le_rfl)
      π (us m) A x) (n := 0) (fun a ↦ ?_) _ _
      (within_sequence _ (fun l ↦ within_tryWord (material p P T).P d' _ l (2^19) 0))) (Nat.add_zero _).le
    split
    · exact IFreeM.isChargeBound_pure _ _
    · rw [realizeT_bind₂]
      exact FreeM₂.isChargeBound_bind (n₂ := 0) (install_path_cost π p P T A y f hz _) fun _ ↦
        Fetch.cost v κ hz.record _ fun _ ↦ IFreeM.isChargeBound_pure _ _

theorem cont_grade {n : ℕ} {ρ : SubState (A × Store p M)}
    (hg : Trial.Graded π p (material p P T) y f n ρ) (a : Resp) :
    letI := p.params
    Trial.Graded π p (material p P T) y f (n + 3 * (numLayers * 2^19))
      ((afterScan π p P T y f us m₀ m tr A).post ρ a) := by
  let _ := p.params
  exact Room.run_grade p π y f (material p P T) ((∅ : Finset Paths.Joint.Coord),m₀)
    (ρ := ρ) (cont_charge π p P T y f us m tr A) hg a

end leanSphincs.QuantumGame.Qrpm.Book
