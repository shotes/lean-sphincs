module

public import Proof.Qrom.Assembly.TrialStep

@[expose] public section

/-!
# The actual randomizer scan on a fresh window is the uniform stopped prefix

The digest scan of the signer, `runStage (Staged.ask A B) pure (search A d m bs)`, realized at
any hidden values and run on the comparison runtime `runtimeR`, presented any substate (with an
arbitrary entangled workspace `B`) on whose support every cell of the window is fresh: the weight
of each transcript is exactly that of the stopped scan `grindR digestLands f bs` of a uniform
independent table `f` (`pay_scan`), including the exhausted (all rejected) transcript. Each read
keeps every unread cell fresh (`fresh_scan`): only the cells of the returned transcript are
consumed.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Trial

open Matrix IPFunctor Private Stopped StaticWave GraphSigner QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Kronecker

/-! ## Instruments keeping a cell fresh -/

section keeps

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [Fintype M] [DecidableEq M] {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}

/-- Every branch of `d` maps operators fresh at `z` to operators fresh at `z`. -/
def Keeps (z : Z) (d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α) : Prop :=
  ∀ a σ, Fresh z σ → Fresh z (d.branch a σ)

theorem Keeps.bind {z : Z} {d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α}
    {k : α → SubInstrument (B × HwReg X Z M) (C × HwReg X Z M) β} (hd : Keeps z d)
    (hk : ∀ a, Keeps z (k a)) : Keeps z (d.bind k) := fun c σ hσ ↦ by
  erw [DSubInstrument.branch_bind_apply]
  exact Fresh.tsum fun a ↦ hk a c _ (hd a σ hσ)

theorem keeps_pure (z : Z) (a : α) :
    Keeps z (SubInstrument.pure a : SubInstrument (A × HwReg X Z M) (A × HwReg X Z M) α) :=
  fun a' σ hσ ↦ by
    by_cases h : a' = a
    · subst h
      rw [SubInstrument.branch_pure_self]
      exact hσ
    · rw [SubInstrument.branch_pure_of_ne h, LinearMap.zero_apply]
      exact fresh_zero z

theorem keeps_frame (z : Z) (p : SubInstrument A B α) :
    Keeps z (p.frame (HwReg X Z M)) := fun a σ hσ ↦ by
  erw [DSubInstrument.branch_frame_apply]
  exact hσ.amplify _

theorem Keeps.map {z : Z} {d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α}
    (hd : Keeps z d) (f : α → β) : Keeps z (d.map f) := by
  rw [SubInstrument.map_eq_bind_pure]
  exact hd.bind fun a ↦ keeps_pure z (f a)

end keeps

/-! ## A realized read of runtime 1 on the comparison runtime -/

section read

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (m₀ : Finset S × M) {B : QReg} {α : Type}

/-- The workspace beside the trivial register of a read port. -/
def readIn (z : Z) (upd : Finset S × M → Option X → Finset S × M) (B : QReg) :
    B ≃ (recHwSpec X Z S M).In (readPort z upd) × B :=
  (Equiv.uniqueProd B Unit).symm

/-- The trivial register of a read port beside the workspace, as the workspace. -/
def readOut (z : Z) (upd : Finset S × M → Option X → Finset S × M) (B : QReg) :
    (recHwSpec X Z S M).Out (readPort z upd) × B ≃ B :=
  Equiv.uniqueProd B Unit

/-- The template lift of a read, realized at any values, is one call of the lifted read port. -/
theorem run_read (z : Z) (upd : M → Option X → M) (g : Option X → α) :
    (runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ g r.1))) =
    ((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z fun m o ↦ (m.1, upd m.2 o)) B
      (readIn z (fun m o ↦ (m.1, upd m.2 o)) B)).bind fun r ↦
        ((SubInstrument.relabel (readOut z (fun m o ↦ (m.1, upd m.2 o)) B)).frame _).bind fun _ ↦
          SubInstrument.pure (g r.1) := by
  have hp : realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ g r.1)) =
      (QuantumComp₂.query (L := LocalSig.instruments) (spec := recHwSpec X Z S M)
        (readPort z fun m o ↦ (m.1, upd m.2 o)) B (readIn z (fun m o ↦ (m.1, upd m.2 o)) B)).bind
          fun r ↦ (QComp.act (A := QReg.of ((recHwSpec X Z S M).Out
            (readPort z fun m o ↦ (m.1, upd m.2 o)) × B)) (B := B)
            (SubInstrument.relabel (readOut z (fun m o ↦ (m.1, upd m.2 o)) B))).bind fun _ ↦
              QuantumComp₂.pure (g r.1) := rfl
  rw [hp, run₂_query_bind]
  refine congrArg _ (funext fun r ↦ ?_)
  rw [run₂_act_bind]
  simp only [run₂_pure]

/-- **The exact law of a realized read on a fresh cell**: a uniform value. -/
theorem pay_read (z : Z) (upd : M → Option X → M) (g : Option X → α)
    (ρ : SubState (B × (runtimeR (X := X) (Z := Z) m₀).D)) (hρ : Fresh z ρ.matrix)
    (c : α → ℝ≥0∞) :
    pay ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ g r.1)))) ρ c =
      Cut.wt ρ * avg fun x ↦ c (g (some x)) := by
  rw [run_read, pay_bind]
  simp only [pay_frame_relabel_pure]
  change ∑' r : Option X × (Finset S × M), _ = _
  rw [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [wt_read_none m₀ z _ _ _ ρ hρ, zero_mul, Finset.sum_const_zero, zero_add]
  simp_rw [← Finset.sum_mul]
  simp only [sum_wt_read m₀ z _ _ _ ρ hρ]
  rw [← Finset.mul_sum, avg]
  ring

/-- A realized read keeps every other cell fresh. -/
theorem keeps_read {z z' : Z} (hz : z' ≠ z) (upd : M → Option X → M) (g : Option X → α) :
    Keeps z' ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ g r.1)))) := by
  rw [run_read]
  exact Keeps.bind (fun r σ hσ ↦ fresh_read m₀ hz _ r _ hσ) fun r ↦
    Keeps.bind (keeps_frame z' _) fun _ ↦ keeps_pure z' _

end read

/-! ## The scan of the signer -/

section scan

variable [Params] {S : Type} [Fintype S] [DecidableEq S] {D : S → Type} [∀ s, Fintype (D s)]
  [∀ s, DecidableEq (D s)] (v : (s : S) → D s) (m₀ : Finset S × Selector.Memory)
  (A : PublicParameter) (d : PublicData) (msg : Message) {B : QReg}

theorem runStage_bind {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {M : Type} [Fintype M] [DecidableEq M] {good : LazyProg X Z S D → Prop} {α β : Type}
    (port : Input → Stage X Z D M good B HashOutput) (k : α → Stage X Z D M good B β)
    (x : Calls α) : runStage port k x = (runStage port QuantumComp₂.pure x).bind k := by
  induction x with
  | pure a => exact (QuantumComp₂.pure_bind a k).symm
  | call q r ih =>
    change (port q).bind (fun y ↦ runStage port k (r y)) =
      ((port q).bind fun y ↦ runStage port QuantumComp₂.pure (r y)).bind k
    rw [QuantumComp₂.bind_assoc]
    exact congrArg _ (funext ih)

theorem runStage_map {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {M : Type} [Fintype M] [DecidableEq M] {good : LazyProg X Z S D → Prop} {α β : Type}
    (port : Input → Stage X Z D M good B HashOutput) (f : α → β) (x : Calls α) :
    runStage port QuantumComp₂.pure (f <$> x) =
      (runStage port QuantumComp₂.pure x).map f := by
  induction x with
  | pure a =>
    rw [QuantumComp₂.map_eq_bind_pure]
    change QuantumComp₂.pure (f a) =
      QuantumComp₂.bind (QuantumComp₂.pure a) fun a ↦ QuantumComp₂.pure (f a)
    rw [QuantumComp₂.pure_bind]
  | call q r ih =>
    change (port q).bind (fun y ↦ runStage port QuantumComp₂.pure (f <$> r y)) =
      ((port q).bind fun y ↦ runStage port QuantumComp₂.pure (r y)).map f
    rw [QuantumComp₂.map_eq_bind_pure, QuantumComp₂.bind_assoc]
    refine congrArg _ (funext fun y ↦ ?_)
    rw [ih, QuantumComp₂.map_eq_bind_pure]

/-- The digest scan of the signer as a stage. -/
noncomputable def scanStage (bs : List Base) :
    Stage DigestResponse Address D Selector.Memory (fun _ ↦ True) B (List (Base × HashOutput)) :=
  runStage (Staged.ask A B) QuantumComp₂.pure (search A d msg bs)

/-- The cell read for the randomizer `b`. -/
def cell (b : Base) : Address := address (digestInput A d msg b).val

/-- The run of the scan on the comparison runtime. -/
noncomputable def scanRun (bs : List Base) :=
  (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
    (realizeT v (scanStage (B := B) A d msg bs))

theorem run_ask (x : Input) :
    (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x)) =
    (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (readLiftQ (fun _ ↦ True) ((readCall (.readH (address x.val)
        (Selector.step A x)) B).map fun r ↦ (fun o ↦ Qrom.Graph.out (o.getD 0)) r.1))) := rfl

/-- One read of the signer's port on a fresh cell returns a uniform hash output. -/
theorem pay_ask (x : Input) (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : Fresh (address x.val) ρ.matrix) (c : HashOutput → ℝ≥0∞) :
    pay ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))) ρ c = Cut.wt ρ * avg c := by
  exact (pay_read (good := fun _ ↦ True) v m₀ (address x.val) (Selector.step A x)
    (fun o ↦ Qrom.Graph.out (o.getD 0)) ρ hρ c).trans
      (congrArg _ (avg_equiv (bitsEquiv 256).symm c))

theorem keeps_ask (x : Input) {z : Address} (hz : z ≠ address x.val) :
    Keeps z ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
      (realizeT v (Staged.ask (D := D) A B x))) := by
  exact keeps_read (good := fun _ ↦ True) v m₀ hz (Selector.step A x)
    (fun o ↦ Qrom.Graph.out (o.getD 0))

theorem scanRun_nil :
    scanRun v m₀ A d msg (B := B) [] = SubInstrument.pure [] :=
  (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂_pure .instruments _

theorem scanRun_cons (b : Base) (bs : List Base) :
    scanRun v m₀ A d msg (B := B) (b :: bs) =
      ((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
        (realizeT v (Staged.ask (D := D) A B (digestInput A d msg b)))).bind fun y ↦
          if digestLands y then SubInstrument.pure [(b, y)]
          else (scanRun v m₀ A d msg (B := B) bs).map ((b, y) :: ·) := by
  unfold scanRun scanStage
  change (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
    (realizeT v ((Staged.ask A B (digestInput A d msg b)).bind fun y ↦
      runStage (Staged.ask A B) QuantumComp₂.pure
        (if digestLands y then .pure [(b, y)] else ((b, y) :: ·) <$> search A d msg bs))) = _
  rw [realizeT_bind₂]
  erw [run₂_bind]
  refine congrArg _ (funext fun y ↦ ?_)
  split
  · exact (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂_pure .instruments _
  · rw [runStage_map, QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
    erw [run₂_bind]
    rw [SubInstrument.map_eq_bind_pure]
    exact congrArg _ (funext fun tr ↦
      (runtimeR (X := DigestResponse) (Z := Address) m₀).run₂_pure .instruments _)

/-- **Exact stopped-scan law of the actual signer.** On a substate fresh at every cell of the
window (distinct cells), with any entangled workspace, the transcript weights are exactly the
law `trLaw` of the stopped scan of independent uniform outputs, exhaustion included. -/
theorem pay_scan (bs : List Base) (hbs : (bs.map (cell A d msg)).Nodup)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (c : List (Base × HashOutput) → ℝ≥0∞) :
    pay (scanRun v m₀ A d msg bs) ρ c = Cut.wt ρ * trLaw digestLands bs c := by
  induction bs generalizing ρ c with
  | nil => rw [scanRun_nil, pay_pure]; rfl
  | cons b bs ih =>
    rw [List.map_cons, List.nodup_cons] at hbs
    have hb := hρ b List.mem_cons_self
    let G : HashOutput → ℝ≥0∞ := fun y ↦
      if digestLands y then c [(b, y)] else trLaw digestLands bs fun tr ↦ c ((b, y) :: tr)
    have hstep : ∀ y, pay (if digestLands y then SubInstrument.pure [(b, y)]
        else (scanRun v m₀ A d msg (B := B) bs).map ((b, y) :: ·))
        (((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B (digestInput A d msg b)))).post ρ y) c =
        Cut.wt (((runtimeR (X := DigestResponse) (Z := Address) m₀).run₂ .instruments
          (realizeT v (Staged.ask (D := D) A B (digestInput A d msg b)))).post ρ y) * G y := by
      intro y
      by_cases hy : digestLands y = true
      · rw [ite_eq_left hy, pay_pure]
        simp only [G, ite_eq_left hy]
      · rw [ite_eq_right hy, pay_map]
        simp only [G, ite_eq_right hy]
        refine ih hbs.2 _ (fun b' hb' ↦ ?_) _
        have hne : cell A d msg b' ≠ address (digestInput A d msg b).val := fun h ↦ by
          have h' : cell A d msg b = cell A d msg b' := h.symm
          exact hbs.1 (h' ▸ List.mem_map_of_mem hb')
        exact keeps_ask v m₀ A _ hne y _ (hρ b' (List.mem_cons_of_mem _ hb'))
    rw [scanRun_cons, pay_bind]
    simp only [hstep]
    exact pay_ask v m₀ A _ ρ hb G

/-- The same law against the uniform independent table. -/
theorem pay_scan_avg (bs : List Base) (hbs : (bs.map (cell A d msg)).Nodup)
    (ρ : SubState (B × (runtimeR (X := DigestResponse) (Z := Address) m₀).D))
    (hρ : ∀ b ∈ bs, Fresh (cell A d msg b) ρ.matrix) (c : List (Base × HashOutput) → ℝ≥0∞) :
    pay (scanRun v m₀ A d msg bs) ρ c =
      Cut.wt ρ * avg fun f : Base → HashOutput ↦ c (grindR digestLands f bs) := by
  rw [pay_scan v m₀ A d msg bs hbs ρ hρ, avg_grindR digestLands hbs.of_map]

/-- **Unconsumed cells stay fresh.** After the scan returns `tr`, every cell fresh before and
not read in `tr` is still fresh: in particular the unread tail of the window. -/
theorem fresh_scan (bs : List Base) (tr : List (Base × HashOutput)) {z : Address}
    (hz : ∀ p ∈ tr, cell A d msg p.1 ≠ z)
    {ρ : Matrix (B × HwReg DigestResponse Address (Finset S × Selector.Memory))
      (B × HwReg DigestResponse Address (Finset S × Selector.Memory)) ℂ} (hρ : Fresh z ρ) :
    Fresh z ((scanRun v m₀ A d msg bs).branch tr ρ) := by
  induction bs generalizing tr ρ with
  | nil =>
    rw [scanRun_nil]
    exact keeps_pure z _ tr ρ hρ
  | cons b bs ih =>
    rw [scanRun_cons]
    erw [DSubInstrument.branch_bind_apply]
    refine Fresh.tsum fun y ↦ ?_
    by_cases hy : digestLands y = true
    · simp only [ite_eq_left hy]
      by_cases ht : tr = [(b, y)]
      · subst ht
        erw [SubInstrument.branch_pure_self]
        exact keeps_ask v m₀ A _ (hz (b, y) List.mem_cons_self).symm y _ hρ
      · rw [SubInstrument.branch_pure_of_ne ht, LinearMap.zero_apply]
        exact fresh_zero z
    · simp only [ite_eq_right hy]
      rw [SubInstrument.branch_map_apply]
      refine Fresh.tsum fun t ↦ ?_
      have ht : (b, y) :: t.1 = tr := t.2
      rw [← ht] at hz
      exact ih t.1 (fun p hp ↦ hz p (List.mem_cons_of_mem _ hp))
        (keeps_ask v m₀ A _ (hz (b, y) List.mem_cons_self).symm y _ hρ)

end scan

end leanSphincs.QuantumGame.Qrom.Assembly.Trial
