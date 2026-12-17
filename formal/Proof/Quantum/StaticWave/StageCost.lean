module

public import Proof.Quantum.StaticWave.StagedSigner
public import Proof.Quantum.Stopped.TranslateCost

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open IPFunctor Stopped Qrpm.Core Concrete Security GraphView _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {B : QReg} {α β : Type} {good : LazyProg X Z S D → Prop}
  (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ)

/-- Pull a charge back through both lenses. The resulting bound is independent of the
contents of the label at entry to the read. -/
def readCharge : (hwReadSpec X Z M).Port → ℕ
  | .inl i => κ (.inl (.inl (.inl i)))
  | .inr c => κ (.inl (.inl (.inr (liftRead c))))

theorem charge_readLift {x : QComp (hwReadSpec X Z M) B B α} {n : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge (readCharge κ)) n) :
    IFreeM.IsChargeBound (realizeT v (readLiftQ good x)) (portCharge κ) n := by
  refine IFreeM.IsChargeBound.mapLens (tmplLens v) (IFreeM.IsChargeBound.mapLens (readLens good) ?_)
  have he : (fun b c ↦ portCharge κ b ((tmplLens (L := LocalSig.instruments.{0}) v).toFunA b
      ((readLens good).toFunA b c))) = portCharge (readCharge κ) := by
    funext b c
    rcases c with _ | ⟨_ | _, _, _⟩ <;> rfl
  rw [he]
  exact h

variable (hz : ∀ T, κ (.inr T) = 0)
include hz in
theorem Fetch.cost (f : Fetch D α) {k : α → Stage X Z D M good B β} {n : ℕ}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge κ) n) :
    IFreeM.IsChargeBound (realizeT v (f.next k)) (portCharge κ) n := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨?_, fun b ↦ ?_⟩
  · exact (hz _).le.trans (Nat.zero_le _)
  · change IFreeM.IsChargeBound _ _ (n - κ (.inr f.need))
    rw [hz, Nat.sub_zero]
    exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk _⟩

variable {port : Input → Stage X Z D M good B HashOutput} {c : ℕ}
  (hc : ∀ x, IFreeM.IsChargeBound (realizeT v (port x)) (portCharge κ) c)
include hc in
theorem run_cost {k : α → Stage X Z D M good B β} {n : ℕ}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge κ) n)
    (x : Calls α) (m : ℕ) (hx : Within x m) :
    IFreeM.IsChargeBound (realizeT v (runStage port k x)) (portCharge κ) (c*m + n) := by
  induction x generalizing m with
  | pure a => exact (hk a).mono (Nat.le_add_left ..)
  | call q t ih =>
    cases m with
    | zero => exact hx.elim
    | succ m =>
      rw [runStage, realizeT_bind₂]
      exact IFreeM.IsChargeBound.mono (FreeM₂.isChargeBound_bind (hc q) fun a ↦ ih a m (hx a))
        (by rw [Nat.mul_succ]; omega)

variable [Params]
include hz hc in
/-- No multiplication by the number of exposed labels or by the number of earlier
randomizers. A realized template pays one port bound for each trial it can issue. -/
theorem staged_cost (p : Plan D) (P : PublicParameter) (send : Option Signature → β)
    (w n : ℕ) (b : Base) (m : Message) :
    IFreeM.IsChargeBound (realizeT v (staged p P port send w n b m)) (portCharge κ)
      (c * (n + numLayers * w)) := by
  have hs := within_search P
  rw [Nat.mul_add]
  refine Fetch.cost v κ hz _ fun d ↦ run_cost v κ hc (fun tr ↦ ?_) _ n ?_
  · unfold afterScan
    split
    · exact IFreeM.isChargeBound_pure _ _
    · refine Fetch.cost v κ hz _ fun d' ↦ ?_
      refine IFreeM.IsChargeBound.mono (run_cost v κ hc (n := 0) (fun a ↦ ?_) _ _
        (within_sequence _ (fun l ↦ within_tryWord P d' _ l w 0))) (Nat.add_zero _).le
      unfold openChosen
      split
      · exact IFreeM.isChargeBound_pure _ _
      · exact Fetch.cost v κ hz _ fun _ ↦ IFreeM.isChargeBound_pure _ _
  · simpa only [window, List.length_map, List.length_range] using hs d m (window id b n)

end leanSphincs.QuantumGame.StaticWave.GraphSigner
