module

public import Proof.Qrom.Parallel.LiveCells
public import Proof.Qrom.Assembly.PrunedBound

@[expose] public section

/-!
# The actual signer does not touch live cells

For a memo `t` under which `m` has already been requested, the actual signing block for `m`
(`Staged.issue`) has charge `0` for the live prior cost `priorCost (excl … t)`, on **every** path:
every reply of the scan, failure, every reply to a trial and every installed batch.

* The first fetch resolves to the actual public data `data p P w` (`fetch_cost_get`), so every
  digest read of the scan is a cell of the fiber of `m` itself (`asks_search`), which is not live.
* Every trial input has `66` bytes (`asks_tryWord`), whatever the fetched key messages.
* Installation programs only structural cells of `42 + 20 k` bytes (`install_live`).
* Fetches and records are free.

`setup_live`: the setup before play is free for the same cost.
-/

namespace leanSphincs.QuantumGame.Qrom.Parallel

open IPFunctor Private Stopped StaticWave StaticWave.Cut GraphSigner QuantumBridge Spec Security
  Security.Graph Security.GraphView Concrete Assembly Assembly.Staged Assembly.Coordinates
  Assembly.PriorGrade Parallel.Amortized _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Qrpm.Core (Prog)

section asks

variable {Q R α β : Type} (ok : Q → Prop)

/-- Every call of a classical program satisfies `ok`, along every path. -/
def Asks : Prog Q R α → Prop
  | .pure _ => True
  | .call q k => ok q ∧ ∀ a, Asks (k a)

variable {ok}

theorem asks_bind {x : Prog Q R α} {f : α → Prog Q R β} (h : Asks ok x)
    (hf : ∀ a, Asks ok (f a)) : Asks ok (x.bind f) := by
  induction x with
  | pure a => exact hf a
  | call q k ih => exact ⟨h.1, fun a ↦ ih a (h.2 a)⟩

theorem asks_map {x : Prog Q R α} (h : Asks ok x) (f : α → β) : Asks ok (f <$> x) :=
  asks_bind (f := fun a ↦ .pure (f a)) h fun _ ↦ trivial

theorem asks_sequence {n : ℕ} (x : Fin n → Prog Q R α) (h : ∀ i, Asks ok (x i)) :
    Asks ok (sequenceFin x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [sequenceFin]
    exact asks_bind (h _) fun _ ↦ asks_bind (ih _ fun i ↦ h i.succ) fun _ ↦ trivial

end asks

section run

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {B : QReg} {α β : Type} {good : LazyProg X Z S D → Prop}
  (v : (s : S) → D s) (κ : (recHwSpec X Z S M).Port → ℕ)

/-- A staged program whose every call is free and whose continuations are free is free. -/
theorem run_free {port : Input → Stage X Z D M good B HashOutput} (ok : Input → Prop)
    (hc : ∀ x, ok x → IFreeM.IsChargeBound (realizeT v (port x)) (portCharge κ) 0)
    {k : α → Stage X Z D M good B β}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge κ) 0)
    (x : Calls α) (hx : Asks ok x) :
    IFreeM.IsChargeBound (realizeT v (runStage port k x)) (portCharge κ) 0 := by
  induction x with
  | pure a => exact hk a
  | call q t ih =>
    rw [runStage, realizeT_bind₂]
    exact FreeM₂.isChargeBound_bind (n₂ := 0) (hc q hx.1) fun a ↦ ih a (hx.2 a)

end run

section calls

variable [Params] (A : PublicParameter) (d : PublicData)

theorem asks_search {ok : Input → Prop} {m : Message} (h : ∀ b, ok (digestInput A d m b))
    (bs : List Base) : Asks ok (search A d m bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨h b, fun y ↦ ?_⟩
    change Asks ok (if digestLands y then .pure [(b,y)] else ((b,y) :: ·) <$> search A d m bs)
    split
    · trivial
    · exact asks_map ih _

theorem asks_tryWord {ok : Input → Prop} {i : Index} {l : Layer}
    (h : ∀ c, ok (trialInput A d i l c)) (w c : ℕ) : Asks ok (tryWord A d i l w c) := by
  induction w generalizing c with
  | zero => trivial
  | succ n ih =>
    refine ⟨h c, fun y ↦ ?_⟩
    change Asks ok (match TargetSum.decodeOutput y with
      | some code => .pure (some (BitVec.ofNat counterBits c, code))
      | none => tryWord A d i l n (c+1))
    split
    · trivial
    · exact ih _

theorem trialInput_short (i : Index) (l : Layer) (c : ℕ) :
    (address (trialInput A d i l c).val).1 ≠ 120 := by
  have hl : (trialInput A d i l c).val.length = 66 :=
    (leanSphincs.Quantum.Selection.trial_length A l _ _
      (by rw [hashBytes_eq]; exact Qrom.Graph.keyMessage_length d l _ _) c).trans
      leanSphincs.Quantum.Selection.encLength_eq
  change (((trialInput A d i l c).val.length : ℕ) : ZMod 843) ≠ 120
  rw [hl]
  decide

end calls

variable (p : Profile) (P : Word) (w : @World p.params)

section cost

variable (E : Finset Address) (hE : ∀ z : Address, z.1 ≠ 120 → cellCost E z = 0)
include hE

theorem emit_live (B : QReg) (s : @Graph.Act p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (emit B (par p P (tab w)) (reader p P (tab w)) s))
      (portCharge (priorCost E)) 0 := by
  let _ := p.params
  have hx : (address (((reader p P (tab w)).payload (par p P (tab w)) s.val).get w)).1 ≠ 120 := by
    have he := payload_eq p P (tab w) (rows w) s
    rw [assign_rows_tab] at he
    rw [he]
    exact Tg_cell_ne_digest p P (tab w) s (rows w)
  refine fetch_cost_get w _ _ rfl ?_
  exact Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ put_cost p B w _ _ _ (hE _ hx)

/-- **Installation is free** for any exclusion containing every short cell. -/
theorem install_live (B : QReg) (g : @Batch p.params) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (install p P (tab w) B g)) (portCharge (priorCost E)) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_live p P w E hE B s

theorem setup_live :
    letI := p.params
    IFreeM.IsChargeBound (setup p P w) (portCharge (priorCost E)) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_live p P w E hE U none) fun _ ↦ ?_
  all_goals exact fetch_cost_get w _ _ rfl (IFreeM.isChargeBound_pure _ _)

omit hE in
theorem ask_live (B : QReg) (x : Input) (hx : cellCost E (address x.val) = 0) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (ask (par p P (tab w)) B x)) (portCharge (priorCost E)) 0 := by
  let _ := p.params
  refine charge_readLift w _ ?_
  unfold Selector.query
  exact charge_map _ ((isChargeBound_readCall _ _ B).mono hx.le)

end cost

/-- The live exclusion of the actual public data. -/
noncomputable def liveExcl (t : Memo) : Finset Address :=
  letI := p.params
  excl (location (par p P (tab w)) (data p P w)) t

theorem short_live (t : Memo) (z : Address) (hz : z.1 ≠ 120) :
    cellCost (liveExcl p P w t) z = 0 := by
  let _ := p.params
  exact cellCost_short _ _ t hz

/-- **The signing block of a requested message is free** for the live prior cost, on every path. -/
theorem publish_live (u : Word) {t : Memo} {m : Req} (hm : t m ≠ none) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (Staged.issue p P w u m B))
      (portCharge (priorCost (liveExcl p P w t))) 0 := by
  let _ := p.params
  let E := liveExcl p P w t
  have hask (x : Input) (hx : cellCost E (address x.val) = 0) :=
    ask_live p P w E B x hx
  unfold Staged.issue Staged.publishSign GraphSigner.publishing
  refine fetch_cost_get w (priorCost E) _ rfl ?_
  refine run_free w _ (fun x ↦ cellCost E (address x.val) = 0) hask (fun tr ↦ ?_) _
    (asks_search _ _ (fun b ↦ cellCost_requested _ _ hm b) _)
  split
  · exact IFreeM.isChargeBound_pure _ _
  · refine Fetch.cost w _ (fun _ ↦ rfl) _ fun d' ↦ ?_
    refine run_free w _ (fun x ↦ cellCost E (address x.val) = 0) hask (fun answers ↦ ?_) _
      (asks_sequence _ fun l ↦ asks_tryWord _ _ (fun c ↦ short_live p P w t _
        (trialInput_short _ _ _ _ _)) _ _)
    split
    · exact IFreeM.isChargeBound_pure _ _
    · rw [realizeT_bind₂]
      exact FreeM₂.isChargeBound_bind (n₂ := 0) (install_live p P w E (short_live p P w t) B _)
        fun _ ↦ Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ IFreeM.isChargeBound_pure _ _

end leanSphincs.QuantumGame.Qrom.Parallel
