module

public import Proof.Qrpm.Assembly.PathSafe
public import Proof.Qrpm.Assembly.InstallCost

@[expose] public section

/-!
# The charge of the realized installation on the actual path

Realized at the actual values `assign (assignment y f) T`, installation only calls the record
ports and the program ports hardwiring the three cells of a round. A ledger charging these `0`
charges installation `0`, without charging any other program port `0`.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open IPFunctor Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open leanSphincs.Quantum.Truncation (scanCutoff)
open scoped Classical

section free

variable {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ)
  {B C : QReg} {α β : Type} {n : ℕ} {T : Finset S}

/-- A reveal costs its record port; only the continuation at the realized values runs. -/
theorem revealAt_charge (hz : κ (.inr T) = 0)
    {k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B C α}
    (hk : ∀ m, IFreeM.IsChargeBound (realizeT v (k (restrictTo T v, m))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (revealThen good T k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hz.le.trans (Nat.zero_le _), fun b ↦ ?_⟩
  change IFreeM.IsChargeBound _ _ (n - κ (.inr T))
  rw [hz, Nat.sub_zero]
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk _⟩

/-- A template program port costs only the program port it realizes at `v`. -/
theorem progAt_charge (q : LazyProg X Z S D) (hq : good q) (hp : κ (.inl (.inr (q.realize v))) = 0)
    {k : QComp (tmplSpec X Z S D M good) B C α}
    (hk : IFreeM.IsChargeBound (realizeT v k) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (progThen q hq k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨hp.le.trans (Nat.zero_le _), fun _ ↦ ?_⟩
  change IFreeM.IsChargeBound _ _ (n - κ (.inl (.inr (q.realize v))))
  rw [hp, Nat.sub_zero]
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk⟩

/-- A fetch costs its record port and continues at the realized values. -/
theorem fetchAt_charge (hz : ∀ T, κ (.inr T) = 0) (f : Fetch D α)
    {k : α → Stage X Z D M good B β}
    (hk : IFreeM.IsChargeBound (realizeT v (k (f.get v))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (f.next k)) (portCharge κ) n :=
  revealAt_charge v κ (hz _) fun _ ↦ hk

end free

section path

variable [Params] {M : Type} [Fintype M] [DecidableEq M] {A B : QReg} {α : Type} {n : ℕ}

variable (M) in
/-- A ledger that is free on the record ports and on the program ports hardwiring
the three cells of every round, at any value. -/
structure ZeroOnPath (κ : (recHwSpec X Z Joint.Coord M).Port → ℕ) (π : Equiv.Perm (X × Z))
    (mat : Mat) (y : Round → X) (f : JointKey) : Prop where
  record : ∀ T, κ (.inr T) = 0
  programH : ∀ r x, κ (.inl (.inr (.programH (capAt mat π y f r) x))) = 0
  programK : ∀ r w, κ (.inl (.inr (.programK (xp mat y r) w))) = 0
  programK' : ∀ r w, κ (.inl (.inr (.programK' (midAt mat π y f r).1 w))) = 0

variable {κ : (recHwSpec X Z Joint.Coord M).Port → ℕ} {π : Equiv.Perm (X × Z)} {mat : Mat}
  {y : Round → X} {f : JointKey} (hκ : ZeroOnPath M κ π mat y f) (T : Private.Table)

include hκ

theorem peekAt_charge {v : (s : Joint.Coord) → Field Val s} (i : Paths.Slot)
    {k : Val i → QComp (Joint.Circuit M) A B α}
    (hk : IFreeM.IsChargeBound (realizeT v (k (v (.inl i)))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (Joint.peek i k)) (portCharge κ) n :=
  revealAt_charge v κ (hκ.record _) fun _ ↦ hk

/-- One realized round calls only the program ports of its own three cells. -/
theorem openRound_path_charge (r : Round) {k : X × Z → QComp (Joint.Circuit M) A B α}
    (hk : IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y r, capAt mat π y f r))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k))
      (portCharge κ) n := by
  have hK (w : Z) : κ (.inl (.inr (.programK
      (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val).1 w))) = 0 := by
    rw [entr_fst]
    exact hκ.programK r w
  refine peekAt_charge hκ _ (peekAt_charge hκ _ (peekAt_charge hκ _
    (progAt_charge _ κ _ _ ?_ (progAt_charge _ κ _ _ ?_ (progAt_charge _ κ _ _ ?_ hk)))))
  · exact hK _
  · exact hκ.programK' r _
  · exact hκ.programH r _

/-- The realized path through round `j` calls only the program ports of rounds `0, …, j`. -/
theorem openThrough_path_charge (s : Position) (j : ℕ) (hj : j < nBlk s)
    {k : X × Z → QComp (Joint.Circuit M) A B α}
    (hk : IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj)))) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openThrough π s (bl mat y s) j hj k)) (portCharge κ) n := by
  induction j generalizing k with
  | zero => exact openRound_path_charge hκ T (atBlock s 0 hj) hk
  | succ j ih =>
    rw [Joint.openThrough]
    refine ih (by omega) ?_
    have hy : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [hy]
    exact openRound_path_charge hκ T (atBlock s (j+1) hj) hk

end path

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (R : Bases) (us : Req → Mark M) (B : QReg)
  (y : @Round p.params → X) (f : JointKey)
  {κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ}
  (hκ : letI := p.params; ZeroOnPath M κ π (material p P T) y f)

include hκ

theorem emit_path_cost (s : @Position p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (emit (M := M) π p P T B s)) (portCharge κ) 0 := by
  let _ := p.params
  refine fetchAt_charge _ κ hκ.record _ ?_
  rw [payload_eq]
  exact openThrough_path_charge hκ T s _ _ (IFreeM.isChargeBound_pure _ _)

/-- **Realized installation is free** in any ledger free on the record ports and on the
program ports of the actual path. -/
theorem install_path_cost (g : @Batch p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (install (M := M) π p P T B g)) (portCharge κ) 0 := by
  let _ := p.params
  exact batch_zero κ fun s _ ↦ emit_path_cost π p P T B y f hκ s

/-- **A realized signature costs at most `3 (limit + numLayers 2^19)`** when every read port
costs at most `1`. -/
theorem publish_path_cost (hr : ∀ c, κ (.inl (.inl (.inr c))) ≤ 1) (m : Req) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (publishSign π p P T R us m B)) (portCharge κ) (3 * (limit p + numLayers * 2^19)) := by
  let _ := p.params
  have h : scanCutoff p = limit p := by cases p <;> rfl
  rw [← h]
  exact publishing_cost κ _ _ _ _ _ _ _ hκ.record
    (fun x ↦ ask_charge _ κ hr π (us m) B x)
    (fun _ _ ↦ install_path_cost π p P T B y f hκ _)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
