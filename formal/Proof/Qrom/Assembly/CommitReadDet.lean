module

public import Proof.Qrom.Assembly.CommitReadMoves
public import Proof.Qrom.Assembly.CommitTrials

@[expose] public section

/-!
# The signer's trial reads on a sector-fixed table are a deterministic run

The signer runs a classical program of reads (`runStage (Staged.ask A B) k x`). If every read of
`x` (on every branch, `AllIn T x`) is of a cell of `T`, then from an operator satisfying the
invariant `SecInv T H` (sector-fixed for `H` on `T`, no cell of `T` hardwired):

* every read is deterministic: the branch at an answer other than `Selector.value H` is zero
  (`ask_branch_eq_zero`), and the invariant is kept (`keepsI_ask`);
* hence the run is **exactly** the run `runStageAt (Selector.value H)` that performs the same reads
  but continues with the answers of `H` (`runStage_branch_eq`): only the memory changes along the
  reads, and the continuation is `k (x.eval (Selector.value H))`;
* that run keeps the erased label (`runsE_runStageAt`), so it moves it as the continuation does.

The honest WOTS trials of a valid index are reads of the honest trial addresses
(`allIn_trials`), whose answers at `H` are the selections of `Commit.selection`
(`eval_trials`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Stopped StaticWave GraphSigner Deploy Trial QuantumBridge Security
  Security.GraphView Concrete Qrpm.Core _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker

/-! ## Programs of reads at known answers -/

section prog

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} {B : QReg} {α β : Type}

/-- **The run of a classical program of reads at known answers**: every call is read, but the
continuation follows the answer `ans`. -/
noncomputable def runStageAt (ans : Input → HashOutput)
    (port : Input → Stage X Z D M good B HashOutput) (k : α → Stage X Z D M good B β) :
    Calls α → Stage X Z D M good B β
  | .pure a => k a
  | .call x r => (port x).bind fun _ ↦ runStageAt ans port k (r (ans x))

/-- Every call of the program, on every branch, satisfies `p`. -/
def AllCalls (p : Input → Prop) : Calls α → Prop
  | .pure _ => True
  | .call x r => p x ∧ ∀ y, AllCalls p (r y)

theorem allCalls_bind {p : Input → Prop} {x : Calls α} {k : α → Calls β} (hx : AllCalls p x)
    (hk : ∀ a, AllCalls p (k a)) : AllCalls p (x >>= k) := by
  induction x with
  | pure a => exact hk a
  | call q r ih => exact ⟨hx.1, fun y ↦ ih y (hx.2 y)⟩

theorem allCalls_sequenceFin {p : Input → Prop} {n : ℕ} (x : Fin n → Calls α)
    (hx : ∀ i, AllCalls p (x i)) : AllCalls p (sequenceFin x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [sequenceFin]
    exact allCalls_bind (hx 0) fun _ ↦ allCalls_bind (ih _ fun i ↦ hx i.succ) fun _ ↦ trivial

end prog

/-! ## The honest trials -/

section trials

variable [Params] (A : PublicParameter) (d : PublicData)

/-- The trial reads of a valid key below the cutoff are reads of honest trial addresses. -/
theorem allCalls_tryWord {i : Index} (hi : Landed i) (l : Layer) :
    ∀ (n c : ℕ), c + n ≤ leanSphincs.Quantum.Selection.selectionCutoff →
      AllCalls (fun x ↦ address x.val ∈ Commit.trialAddrs A d) (tryWord A d i l n c)
  | 0, _, _ => trivial
  | n + 1, c, hc => by
    refine ⟨Commit.trialInput_mem_trialCells A d address hi l (by omega), fun y ↦ ?_⟩
    beta_reduce
    split
    · trivial
    · exact allCalls_tryWord hi l n (c + 1) (by omega)

/-- **The trials of a landed digest read only honest trial addresses.** -/
theorem allCalls_trials {a : Cell} (ha : Landed (ix a)) :
    AllCalls (fun x ↦ address x.val ∈ Commit.trialAddrs A d)
      (trials A d a leanSphincs.Quantum.Selection.selectionCutoff) :=
  allCalls_sequenceFin _ fun l ↦ allCalls_tryWord A d ha l _ 0 (by omega)

/-- **The answers of the trials at `H` are the selections.** -/
theorem eval_trials (H : Qrom.Digests) (a : Cell) :
    (trials A d a leanSphincs.Quantum.Selection.selectionCutoff).eval (Selector.value H) =
      fun l ↦ Commit.selection A d (leanSphincs.Quantum.Selection.xorTable H) (ix a) l := by
  unfold trials
  rw [eval_sequence]
  funext l
  exact eval_tryWord A d (leanSphincs.Quantum.Selection.xorTable H) (ix a) l _ 0

/-- A landed accepted cell has a valid index. -/
theorem landed_ix {tr : List Cell} {a : Cell} (h : accepted digestLands tr = some a) :
    Landed (ix a) := by
  have hh := (accepted_mem_hit digestLands h).2
  unfold ix
  rw [digestIndex_truncate]
  exact of_decide_eq_true hh

end trials

/-! ## The signer's reads on the comparison runtime -/

/-- A bind whose first instrument has a single nonzero branch on `ρ`. -/
theorem branch_bind_single {P Q R : Type} [Fintype P] [Fintype Q] [Fintype R] {γ δ : Type}
    (x : SubInstrument P Q γ) (k : γ → SubInstrument Q R δ) (y₀ : γ) (ρ : Matrix P P ℂ)
    (hz : ∀ y, y ≠ y₀ → x.branch y ρ = 0) (b : δ) :
    (x.bind k).branch b ρ = (k y₀).branch b (x.branch y₀ ρ) := by
  erw [DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single y₀ fun y hy ↦ by rw [hz y hy, map_zero]]

section reads

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (A : PublicParameter) (T : Finset Address) (H : Qrom.Digests) {B : QReg}

/-- A read of the signer keeps the invariant. -/
theorem keepsI_ask (x : Input) :
    KeepsI T H ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))) :=
  keepsI_run_read m₀ T H v (address x.val) (Selector.step A x) (fun o ↦ Qrom.Graph.out (o.getD 0))

/-- **A read of an honest trial address is deterministic under the invariant.** -/
theorem ask_branch_eq_zero {x : Input} (hx : address x.val ∈ T) {y : HashOutput}
    (hy : y ≠ Selector.value H x)
    (ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ) (hρ : SecInv T H ρ) :
    ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))).branch y ρ = 0 :=
  read_branch_eq_zero m₀ T H v hx (Selector.step A x) (fun o ↦ Qrom.Graph.out (o.getD 0))
    (fun e ↦ hy e.symm) ρ hρ

/-- A read of an honest trial address keeps the erased label. -/
theorem runsE_ask {x : Input} (hx : address x.val ∈ T) :
    RunsE m₀ v T (Staged.ask (D := D) A B x) id :=
  runsE_read m₀ v T hx (Selector.step A x) (fun o ↦ Qrom.Graph.out (o.getD 0))

variable {α β : Type}

/-- **The deterministic run keeps the erased label as its continuation does.** -/
theorem runsE_runStageAt (ans : Input → HashOutput)
    {k : α → Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B β}
    {g : DbReg DigestResponse Address × Hw DigestResponse Address →
      DbReg DigestResponse Address × Hw DigestResponse Address} :
    ∀ (x : Calls α), AllCalls (fun x ↦ address x.val ∈ T) x →
      RunsE m₀ v T (k (x.eval ans)) g →
      RunsE m₀ v T (runStageAt ans (Staged.ask A B) k x) g
  | .pure _, _, hk => hk
  | .call q r, hx, hk =>
    RunsE.bind m₀ v (runsE_ask v m₀ A T hx.1) fun _ ↦
      runsE_runStageAt ans (r (ans q)) (hx.2 _) hk

/-- **The signer's reads on the invariant are exactly the deterministic run** at the answers of
`H`, on every branch. -/
theorem runStage_branch_eq
    {k : α → Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B β} (b : β) :
    ∀ (x : Calls α), AllCalls (fun x ↦ address x.val ∈ T) x →
    ∀ (ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ), SecInv T H ρ →
      ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (runStage (Staged.ask A B) k x))).branch b ρ =
        ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (runStageAt (Selector.value H) (Staged.ask A B) k x))).branch b ρ
  | .pure _, _, _, _ => rfl
  | .call q r, hx, ρ, hρ => by
    have e1 : (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (runStage (Staged.ask A B) k (.call q r))) =
        ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B q))).bind fun y ↦
          (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
            (realizeT v (runStage (Staged.ask A B) k (r y))) := by
      change (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v ((Staged.ask A B q).bind fun y ↦ runStage (Staged.ask A B) k (r y))) = _
      rw [realizeT_bind₂]
      erw [run₂_bind]
    have e2 : (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (runStageAt (Selector.value H) (Staged.ask A B) k (.call q r))) =
        ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B q))).bind fun _ ↦
          (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
            (realizeT v (runStageAt (Selector.value H) (Staged.ask A B) k
              (r (Selector.value H q)))) := by
      change (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v ((Staged.ask A B q).bind fun _ ↦
          runStageAt (Selector.value H) (Staged.ask A B) k (r (Selector.value H q)))) = _
      rw [realizeT_bind₂]
      erw [run₂_bind]
    have hz : ∀ y, y ≠ Selector.value H q →
        ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B q))).branch y ρ = 0 :=
      fun y hy ↦ ask_branch_eq_zero v m₀ A T H hx.1 hy ρ hρ
    rw [e1, e2]
    exact (branch_bind_single _ _ _ ρ hz b).trans
      ((runStage_branch_eq b (r (Selector.value H q)) (hx.2 _) _
        (keepsI_ask v m₀ A T H q _ _ hρ)).trans (branch_bind_single _
          (fun _ ↦ (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
            (realizeT v (runStageAt (Selector.value H) (Staged.ask A B) k
              (r (Selector.value H q))))) _ ρ hz b).symm)

end reads

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
