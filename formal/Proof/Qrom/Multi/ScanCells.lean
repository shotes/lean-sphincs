module

public import Proof.Qrom.Multi.LiveCells
public import Proof.Qrom.Parallel.LiveSigner

@[expose] public section

/-!
# The cells a user's signing block touches

The signing block of one user (`Staged.issue`) reads the digest cells of its own message, trial
inputs of `66` bytes, and installs structural cells of `42 + 20 k` bytes. It is therefore free
for the prior cost of **any** exclusion that contains every short cell and the fiber of its own
message (`issue_free`); the setup is free for any exclusion containing every short cell
(`setup_free`). For the keyed live exclusion of all users this holds once the key `(u, m)` is
requested (`issue_live`), and always for the setup (`setup_live`). The other users' fibers, live
or not, are never touched: equal physical locations have equal users.
-/

namespace leanSphincs.QuantumGame.Multi.Scan

open IPFunctor Private Stopped StaticWave StaticWave.Cut GraphSigner QuantumBridge Spec Security
  Security.Graph Security.GraphView Concrete Qrom.Assembly Qrom.Assembly.Staged
  Qrom.Assembly.Coordinates Qrom.Assembly.PriorGrade _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key excl)
open Qrpm.Core (Prog)

variable (p : Profile) (P : Word) (w : @Staged.World p.params)

/-- **A signing block is free** for every exclusion containing all short cells and the fiber
of its message, on every path: scan, failure, trials and installation. -/
theorem issue_free (E : Finset Address) (hE : ∀ z : Address, z.1 ≠ 120 → cellCost E z = 0)
    (u : Word) {m : Req}
    (hm : ∀ b, cellCost E (letI := p.params; location (par p P (tab w)) (data p P w) m b) = 0)
    (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (Staged.issue p P w u m B)) (portCharge (priorCost E)) 0 := by
  let _ := p.params
  have hask (x : Input) (hx : cellCost E (address x.val) = 0) :=
    Qrom.Parallel.ask_live p P w E B x hx
  unfold Staged.issue Staged.publishSign GraphSigner.publishing
  refine fetch_cost_get w (priorCost E) _ rfl ?_
  refine Qrom.Parallel.run_free w _ (fun x ↦ cellCost E (address x.val) = 0) hask (fun tr ↦ ?_) _
    (Qrom.Parallel.asks_search _ _ (fun b ↦ hm b) _)
  split
  · exact IFreeM.isChargeBound_pure _ _
  · refine Fetch.cost w _ (fun _ ↦ rfl) _ fun d' ↦ ?_
    refine Qrom.Parallel.run_free w _ (fun x ↦ cellCost E (address x.val) = 0) hask
      (fun answers ↦ ?_) _ (Qrom.Parallel.asks_sequence _ fun l ↦
        Qrom.Parallel.asks_tryWord _ _
          (fun _ ↦ hE _ (Qrom.Parallel.trialInput_short _ _ _ _ _)) _ _)
    split
    · exact IFreeM.isChargeBound_pure _ _
    · rw [realizeT_bind₂]
      exact FreeM₂.isChargeBound_bind (n₂ := 0) (Qrom.Parallel.install_live p P w E hE B _)
        fun _ ↦ Fetch.cost w _ (fun _ ↦ rfl) _ fun _ ↦ IFreeM.isChargeBound_pure _ _

/-- The setup is free for every exclusion containing all short cells. -/
theorem setup_free (E : Finset Address) (hE : ∀ z : Address, z.1 ≠ 120 → cellCost E z = 0) :
    letI := p.params
    IFreeM.IsChargeBound (setup p P w) (portCharge (priorCost E)) 0 :=
  Qrom.Parallel.setup_live p P w E hE

variable {n : ℕ} (A : Fin n → Word) (ws : Fin n → @Staged.World p.params)

/-- The public parameters of the users. -/
noncomputable def pars : Fin n → @PublicParameter p.params :=
  letI := p.params
  fun u ↦ par p (A u) (tab (ws u))

/-- The public data of the users. -/
noncomputable def datas : Fin n → @PublicData p.params :=
  letI := p.params
  fun u ↦ data p (A u) (ws u)

/-- **The signing block of a requested key is free** for the keyed live prior cost of all users,
under distinct public fields. -/
theorem issue_live (hA : Function.Injective A) (u : Fin n) (word : Word) {t : Memo (Key n)}
    {m : Req} (hm : t (u, m) ≠ none) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (ws u) (Staged.issue p (A u) (ws u) word m B))
      (portCharge (priorCost (excl (loc (pars p A ws) (datas p A ws)) t))) 0 := by
  let _ := p.params
  exact issue_free p (A u) (ws u) _ (fun _ hz ↦ cellCost_short _ _ t hz) word
    (fun b ↦ cellCost_requested (pars p A ws) (datas p A ws)
      (par_injective p hA fun u ↦ tab (ws u)) (k := (u, m)) hm b) B

/-- The setup of any user is free for the keyed live prior cost of the empty memo. -/
theorem setup_live (u : Fin n) :
    letI := p.params
    IFreeM.IsChargeBound (setup p (A u) (ws u))
      (portCharge (priorCost (excl (loc (pars p A ws) (datas p A ws)) fun _ ↦ none))) 0 := by
  let _ := p.params
  exact setup_free p (A u) (ws u) _ fun _ hz ↦ cellCost_short _ _ _ hz

end leanSphincs.QuantumGame.Multi.Scan
