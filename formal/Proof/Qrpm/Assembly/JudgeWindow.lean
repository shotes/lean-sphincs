module

public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.JudgeTag
public import Proof.Qrpm.Assembly.InstallCost
public import Proof.Qrpm.Assembly.EventVerify

@[expose] public section

/-!
# The terminal judge of the projected QRPM game

`Pruning.judge π p P T y f uv o` runs the tagged verifier on the forgery `o.1` against the key
`P ‖ rootBytes p y`. With memory-keeping verifier marks (`keepMark`) all its calls are reads that
keep the memory, `3 · 920` of them on every path.

* `judge_held`: along every path, every register whose view holds the log of the path runs the
  verifier, answered by that partial view (`heldEval`), to the value of the path. Hence, if every
  register of the invariant `Inv` on which the held verifier accepts the fresh `o` is in `B`
  (`hIncl`), the judge's leaves are held for `B`.
* `judge_le_eventWeight`: the winning mass of the judge is at most the event weight of `B` plus
  `readError 920 920 920` times the trace.
* `judge_le_qrpm`: for the QRPM event `qrpmBad`, the read bound of `EventVerify`:
  `(n √(ε tr ρ) + √(potential ρ + n keepCost ε tr ρ))² + readError · tr ρ`, `n = 3 · 920`, from the
  state before the verifier.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
open scoped Classical ENNReal Kronecker

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The verifier marks that keep the memory. -/
def keepMark : GraphKey.Mark M := fun _ _ m _ ↦ m

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)
  (f : JointKey) (m₀ : M) (o : Output)

/-- The key the judge verifies against. -/
noncomputable def judgeKey : Bytes := P.toList ++ rootBytes p y

/-- **The judge is held** for every event containing the registers of `Inv` on which the held
verifier accepts the fresh forgery. -/
theorem judge_held (B : Set (Store p M)) (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (hIncl : ∀ s : Store p M, Inv s.2 →
      heldEval π (hwView s.2.1 s.1) (verifyProg P T (judgeKey p P y) o.1) = some true →
        fresh o → s ∈ B) :
    letI := p.params
    Held (T := recSpec (@Paths.Joint.Coord p.params) M)
      (LeafGood B Inv Won 920 920 920) (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) [] := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine Held.bind ((held_tag (world p T y f) π U keepMark (fun _ _ _ _ ↦ rfl)
    (verifyProg P T (P.toList ++ rootBytes p y) o.1) _ 920 []
    (GraphCost.within_verifyProg P T _ o.1) fun _ _ ↦ rfl).mono fun L r ⟨h1, h2, h3, h4⟩ ↦ ?_)
  intro hw
  simp only [readCount, List.countP_nil, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3, fun s hs hag ↦ hIncl s hs ((h4 _ hag).trans (congrArg some hw.1)) hw.2⟩

/-- The tagged verifier with memory-keeping marks makes only reads that keep the memory. -/
theorem judge_nonKeep :
    letI := p.params
    IFreeM.IsChargeBound (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o)
      (portCharge (nonKeep X Z (Finset (@Paths.Joint.Coord p.params) × M)
        (recSpec (@Paths.Joint.Coord p.params) M))) 0 := by
  let := p.params
  have hκ : ∀ c : HwRead X Z M, KeepUpd c →
      readCharge (nonKeep X Z (Finset (@Paths.Joint.Coord p.params) × M)
        (recSpec (@Paths.Joint.Coord p.params) M)) (.inr c) = 0 := by
    intro c hc
    have hl : KeepUpd (liftRead (S := @Paths.Joint.Coord p.params) c) := by
      cases c <;> exact fun m o ↦ Prod.ext rfl (hc m.2 o)
    simp only [readCharge, nonKeep, hl, ↓reduceIte]
  have htp : ∀ (s : X × Z) (u : X × Z → M → Option X → M), (∀ t m o, u t m o = m) →
      IFreeM.IsChargeBound (taggedPerm π U s u) (portCharge (readCharge (nonKeep X Z
        (Finset (@Paths.Joint.Coord p.params) × M) (recSpec (@Paths.Joint.Coord p.params) M)))) 0 := by
    intro s u hu
    unfold taggedPerm
    refine (FreeM₂.isChargeBound_bind ((isChargeBound_readCall _ (.readK s.1 keepR) U).mono
      (hκ (.readK s.1 keepR) fun _ _ ↦ rfl).le) fun r₁ ↦ FreeM₂.isChargeBound_bind ((isChargeBound_readCall _
        (.readK' (π (s.1, s.2 + r₁.1.getD 0)).1 keepR) U).mono
          (hκ (.readK' (π (s.1, s.2 + r₁.1.getD 0)).1 keepR) fun _ _ ↦ rfl).le) fun r₂ ↦
          GraphCost.isChargeBound_map _ ((isChargeBound_readCall _
            (.readH ((π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)
              (u ((π (s.1, s.2 + r₁.1.getD 0)).1, (π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)))
              U).mono (hκ (.readH ((π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)
              (u ((π (s.1, s.2 + r₁.1.getD 0)).1, (π (s.1, s.2 + r₁.1.getD 0)).2 + r₂.1.getD 0)))
                fun m o ↦ hu _ m o).le)).mono (by omega)
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (charge_readLift _ _ (isChargeBound_compile _ _
    (fun x ↦ GraphCost.isChargeBound_map _ (htp _ _ fun _ _ _ ↦ rfl)) _ 920
      (GraphCost.within_verifyProg P T _ o.1))) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono
    (by omega)

/-- The tagged verifier makes at most `3 · 920` calls on every path. -/
theorem judge_calls :
    letI := p.params
    IFreeM.IsChargeBound (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) (portCharge fun _ ↦ 1)
      (3 * 920) := by
  let := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (tag_verify_charge (world p T y f) _ (r := 1)
    (fun _ ↦ le_rfl) π (fun _ ↦ (keepMark : GraphKey.Mark M)) P T _ o.1) fun _ ↦
      IFreeM.isChargeBound_pure _ 0).mono (by omega)

/-- **The judge's winning mass is at most the event weight of `B`** plus the read error, from a
state whose decompressed form has no empty database cell and lies in `Inv`. -/
theorem judge_le_eventWeight (B : Set (Store p M)) [DecidablePred (· ∈ B)]
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (hIncl : ∀ s : Store p M, Inv s.2 →
      heldEval π (hwView s.2.1 s.1) (verifyProg P T (judgeKey p P y) o.1) = some true →
        fresh o → s ∈ B)
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix)) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    ((oracle p m₀).run₂ .instruments (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o)).outcomeMeasure ρ
        Won ≤
      (oracle p m₀).eventWeight .instruments (hwProjector B)
          (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M)) o) ρ.matrix +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have h1 := judge_held π p P T y f o B Inv hIncl
  have h2 := outcomeMeasure_le_eventWeight (hwEmpty X Z)
    ((∅ : Finset (@Paths.Joint.Coord p.params)), m₀) recStep B Inv
    (MeasurableSpace.measurableSet_top (s := Won)) 920 920 920 _ h1 ρ hs
  exact h2

section record

variable {S M' : Type} {iS : Fintype S} {dS : DecidableEq S} {iM : Fintype M'}
  {dM : DecidableEq M'} {par : Params}

/-- A record port keeps the databases, hence no empty decompressed cell. -/
theorem stepsKeepNoBot_recStep :
    StepsKeepNoBot (X := KeccakRate) (Z := KeccakCapacity) (spec := recSpec S M') recStep :=
  stepsKeepNoBot_of_kraus _ (fun T m ↦ recKraus T m) (fun T m ↦ recStep_branch T m)
    fun _ _ m' m hK hm ↦ noBot_of_clsKraus _ _ (fun _ ↦ 1) (fun _ ↦ keepsNoBot_one) m' m hK hm

/-- **Held reads against the QRPM event on runtime 2 with record ports.** -/
theorem runtimeR_le_qrpm (π : Equiv.Perm (X × Z)) (hπ : PermGood π 18) {Nh N t n : ℕ}
    {structTgt : Hw X Z → Finset S × M' → List X → Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset S × M' → List X → Bool} {d : Multiset ForsPrice.View}
    (Inv : Hw X Z × (Finset S × M') → Prop) {α : Type} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) (m₀ : Finset S × M') {A Bq : QReg}
    (x : QComp (recHwSpec X Z S M') A Bq α)
    (hx : Held (LeafGood (Event.qrpmBad π Nh structTgt covTail d) Inv W 920 920 920) x [])
    (hcalls : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hkeep : IFreeM.IsChargeBound x (portCharge (nonKeep X Z (Finset S × M') (recSpec S M'))) 0)
    (htn : t + n ≤ N) (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ m.2)
      {s | NoBotDb s.1 ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z (Finset S × M')) ρ.matrix))
    (hg : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    ((runtimeR m₀).run₂ .instruments x).outcomeMeasure ρ W ≤
      (n * (Event.qrpmRate (Nh + (N + 1)) d * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector (Event.qrpmBad π Nh structTgt covTail d))
            ρ.matrix + n * keepCost X Z (Event.qrpmRate (Nh + (N + 1)) d) *
              ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  have h1 := outcomeMeasure_le_eventWeight (hwEmpty X Z) m₀ recStep
    (Event.qrpmBad π Nh structTgt covTail d) Inv hW 920 920 920 x hx ρ hs
  have h2 := Event.rpow_inv_two_eventWeight_qrpmReads_le (Nh := Nh) (structTgt := structTgt)
    (covTail := covTail) (d := d) (T := recSpec S M') hπ (hwEmpty KeccakRate KeccakCapacity) m₀ recStep stepsKeepNoBot_recStep
    (fun T r n σ hσ ↦ querySupportedOn_recStep T r n σ hσ) N .instruments x hcalls hkeep htn
    ρ.posSemidef hg (hs.mono fun s h ↦ h.1)
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h3
  exact h1.trans (add_le_add h3 le_rfl)

end record

/-- **The judge against the QRPM event**: from the state before the verifier, of database grade
at most `t` with no empty decompressed cell and in the invariant `Inv`, if every register of `Inv`
on which the held verifier accepts the fresh forgery is in `qrpmBad`, the winning mass is at most
`(n √(ε tr ρ) + √(potential ρ + n keepCost ε tr ρ))² + readError · tr ρ`, `n = 3 · 920`,
`ε = qrpmRate (Nh + (N + 1)) d`. -/
theorem judge_le_qrpm (hπ : PermGood π 18) {Nh N t : ℕ}
    {structTgt : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X →
      Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X → Bool}
    {d : letI := p.params; Multiset ForsPrice.View}
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (hIncl : ∀ s : Store p M, Inv s.2 →
      heldEval π (hwView s.2.1 s.1) (verifyProg P T (judgeKey p P y) o.1) = some true →
        fresh o → s ∈ (letI := p.params; Event.qrpmBad π Nh structTgt covTail d))
    (ρ : SubState (U × Store p M))
    (hs : QuerySupportedOn (fun m : U × Store p M ↦ m.2) {s | NoBotDb s.1 ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ
        compressReg X Z (Finset (@Paths.Joint.Coord p.params) × M)) ρ.matrix))
    (hg : QuerySupportedOn (fun m : U × Store p M ↦ dbGrade m.2.1) (Set.Iic t) ρ.matrix)
    (htn : t + 3 * 920 ≤ N) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    ((oracle p m₀).run₂ .instruments (judge π p P T y f (fun _ ↦ (keepMark : GraphKey.Mark M))
        o)).outcomeMeasure ρ Won ≤
      ((3 * 920 : ℕ) * (Event.qrpmRate (Nh + (N + 1)) d * ENNReal.ofReal ρ.matrix.trace.re) ^
          (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector (Event.qrpmBad π Nh structTgt covTail d))
            ρ.matrix + (3 * 920 : ℕ) * keepCost X Z (Event.qrpmRate (Nh + (N + 1)) d) *
              ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  let : MeasurableSpace (Output × Bool) := ⊤
  have hx := judge_held (M := M) π p P T y f o (Event.qrpmBad π Nh structTgt covTail d) Inv hIncl
  have hc := judge_calls (M := M) π p P T y f o
  have hk := judge_nonKeep (M := M) π p P T y f o
  exact runtimeR_le_qrpm π hπ Inv MeasurableSpace.measurableSet_top (∅, m₀) _ hx hc hk htn ρ hs hg

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
