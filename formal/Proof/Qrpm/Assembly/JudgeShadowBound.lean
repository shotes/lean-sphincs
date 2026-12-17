module

public import Proof.Qrpm.Assembly.JudgeWindow
public import Proof.Qrpm.Assembly.ShadowEvent

@[expose] public section

/-!
# The terminal judge against the shadow QRPM event

The shadow event `Shadow.shadowBad π Nh F structTgt covTail d` reads the virtual full frozen
register `F` beside the live databases. Its slices are those of `qrpmBad` at `F`
(`Shadow.upClosed_slice_shadowBad`, `Shadow.freshBound_slice_shadowBad`), so the verifier's reads
cost the same as on `qrpmBad`:

* `rpow_inv_two_eventWeight_shadowReads_le`: `n` reads keeping the memory, from grade at most `t`
  (`t + n ≤ N`), give `√w ≤ n √(ε tr ρ) + √(w ρ + n keepCost ε tr ρ)`,
  `ε = qrpmRate (Nh + (N + 1)) d`, for the shadow event.
* `runtimeR_le`, `judge_le`: for an arbitrary event `B` with upward closed slices and the fresh
  bound `ε` below `N + 1` entries, the judge's winning mass is at most
  `(n √(ε tr ρ) + √(potential B ρ + n keepCost ε tr ρ))² + readError · tr ρ`, `n = 3 · 920`, if
  every register of `Inv` on which the held verifier accepts the fresh forgery is in `B`.
* `runtimeR_le_shadow`, `judge_le_shadow`: the instances at the shadow event, at most
  `(n √(ε tr ρ) + √(potential (shadowBad) ρ + n keepCost ε tr ρ))² + readError · tr ρ`,
  `n = 3 · 920`, if every register of `Inv` on which the held verifier accepts the fresh forgery
  is in the shadow event.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open IPFunctor Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Judge
  _root_.Quantum.QuantumRuntime
open scoped Classical ENNReal Kronecker ComplexOrder

universe u v w

section reads

variable [Params] {M : Type} [Fintype M] [DecidableEq M]
  {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {Nh : ℕ} {F : Hw KeccakRate KeccakCapacity}
  {structTgt : Hw KeccakRate KeccakCapacity → M → List KeccakRate →
    Option (_root_.Quantum.Qrom.Bits 160)}
  {covTail : Hw KeccakRate KeccakCapacity → M → List KeccakRate → Bool}
  {d : Multiset Security.ForsPrice.View}

/-- **The verifier's reads on the shadow event.** -/
theorem rpow_inv_two_eventWeight_shadowReads_le (hπ : PermGood π 18)
    (W₀ : Hw KeccakRate KeccakCapacity) (m₀ : M) {T : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (T.In j × QReg.of (HwReg KeccakRate KeccakCapacity M))
      (T.Out j × QReg.of (HwReg KeccakRate KeccakCapacity M)) (T.Result j))
    (h'nb : StepsKeepNoBot step')
    (h'g : ∀ j r t (σ : Matrix (T.In j × HwReg KeccakRate KeccakCapacity M)
        (T.In j × HwReg KeccakRate KeccakCapacity M) ℂ),
      QuerySupportedOn (fun q : T.In j × HwReg KeccakRate KeccakCapacity M ↦ dbGrade q.2.1)
          (Set.Iic t) σ →
        QuerySupportedOn (fun q : T.Out j × HwReg KeccakRate KeccakCapacity M ↦ dbGrade q.2.1)
          (Set.Iic (t + 1)) ((step' j).branch r σ))
    (N : ℕ) {L : LocalSig.{u, v}} (I : L.Interp) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L ((hwSpec KeccakRate KeccakCapacity M).sum T) Ω A) {n t : ℕ}
    (hy : IPFunctor.IFreeM.IsChargeBound y (portCharge fun _ ↦ 1) n)
    (hyk : IPFunctor.IFreeM.IsChargeBound y
      (portCharge (nonKeep KeccakRate KeccakCapacity M T)) 0) (htn : t + n ≤ N)
    {ρ : Matrix (A × HwReg KeccakRate KeccakCapacity M) (A × HwReg KeccakRate KeccakCapacity M) ℂ}
    (hρ : ρ.PosSemidef)
    (hg : QuerySupportedOn (fun m : A × HwReg KeccakRate KeccakCapacity M ↦ dbGrade m.2.1)
      (Set.Iic t) ρ)
    (hnb : QuerySupportedOn (fun m : A × HwReg KeccakRate KeccakCapacity M ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg KeccakRate KeccakCapacity M) ρ)) :
    ((spongeHardwiredRuntime KeccakRate KeccakCapacity W₀ m₀).extend (t := T) step').eventWeight I
        (hwProjector (Shadow.shadowBad π Nh F structTgt covTail d)) y ρ ^ (2⁻¹ : ℝ) ≤
      n * (Event.qrpmRate (Nh + (N + 1)) d * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) +
        (potential (hwProjector (Shadow.shadowBad π Nh F structTgt covTail d)) ρ +
          n * keepCost KeccakRate KeccakCapacity (Event.qrpmRate (Nh + (N + 1)) d) *
            ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_eventWeight_keepReads_le (Shadow.shadowBad π Nh F structTgt covTail d)
    (fun W m ↦ Shadow.upClosed_slice_shadowBad W m) W₀ m₀ step' h'nb h'g
    (Event.qrpmRate_ne_top _ d)
    (fun W m ↦ Shadow.freshBound_slice_shadowBad hπ (N + 1) W m) I y hy hyk htn hρ hg hnb
  rwa [tsum_rpow_inv_two_ite] at h

end reads

section record

variable {S M' : Type} {iS : Fintype S} {dS : DecidableEq S} {iM : Fintype M'}
  {dM : DecidableEq M'} {par : Params}

/-- **Held reads against an event `B`** with upward closed slices and the fresh bound `ε` below
`N + 1` entries, on runtime 2 with record ports. -/
theorem runtimeR_le (B : Set (HwReg X Z (Finset S × M'))) (hup : ∀ W m, UpClosed (slice B W m))
    {N t n : ℕ} {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (Inv : Hw X Z × (Finset S × M') → Prop) {α : Type} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) (m₀ : Finset S × M') {A Bq : QReg}
    (x : QComp (recHwSpec X Z S M') A Bq α)
    (hx : Held (LeafGood B Inv W 920 920 920) x [])
    (hcalls : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) n)
    (hkeep : IFreeM.IsChargeBound x (portCharge (nonKeep X Z (Finset S × M') (recSpec S M'))) 0)
    (htn : t + n ≤ N) (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hs : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ m.2)
      {s | NoBotDb s.1 ∧ Inv s.2}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z (Finset S × M')) ρ.matrix))
    (hg : QuerySupportedOn (fun m : A × HwReg X Z (Finset S × M') ↦ dbGrade m.2.1) (Set.Iic t)
      ρ.matrix) :
    ((runtimeR m₀).run₂ .instruments x).outcomeMeasure ρ W ≤
      (n * (ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector B) ρ.matrix +
          n * keepCost X Z ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  have h1 := outcomeMeasure_le_eventWeight (hwEmpty X Z) m₀ recStep B Inv hW 920 920 920 x hx ρ hs
  have h2 := rpow_inv_two_eventWeight_keepReads_le B hup (hwEmpty KeccakRate KeccakCapacity) m₀
    (T := recSpec S M') recStep stepsKeepNoBot_recStep
    (fun T r n σ hσ ↦ querySupportedOn_recStep T r n σ hσ) hεtop hε .instruments x hcalls hkeep
    htn ρ.posSemidef hg (hs.mono fun s h ↦ h.1)
  rw [tsum_rpow_inv_two_ite] at h2
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
  rw [rpow_inv_two_rpow_two, ENNReal.rpow_two] at h3
  exact h1.trans (add_le_add h3 le_rfl)

/-- **Held reads against the shadow event on runtime 2 with record ports.** -/
theorem runtimeR_le_shadow (π : Equiv.Perm (X × Z)) (hπ : PermGood π 18) {Nh N t n : ℕ}
    {F : Hw X Z}
    {structTgt : Hw X Z → Finset S × M' → List X → Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset S × M' → List X → Bool} {d : Multiset ForsPrice.View}
    (Inv : Hw X Z × (Finset S × M') → Prop) {α : Type} [MeasurableSpace α] {W : Set α}
    (hW : MeasurableSet W) (m₀ : Finset S × M') {A Bq : QReg}
    (x : QComp (recHwSpec X Z S M') A Bq α)
    (hx : Held (LeafGood (Shadow.shadowBad π Nh F structTgt covTail d) Inv W 920 920 920) x [])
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
        (QuantumRuntime.potential (hwProjector (Shadow.shadowBad π Nh F structTgt covTail d))
            ρ.matrix + n * keepCost X Z (Event.qrpmRate (Nh + (N + 1)) d) *
              ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re :=
  runtimeR_le _ (fun W m ↦ Shadow.upClosed_slice_shadowBad W m) (Event.qrpmRate_ne_top _ d)
    (fun W m ↦ Shadow.freshBound_slice_shadowBad hπ (N + 1) W m) Inv hW m₀ x hx hcalls hkeep htn ρ
    hs hg

end record

variable {M : Type} [Fintype M] [DecidableEq M]
  (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X)
  (f : JointKey) (m₀ : M) (o : Output)

/-- **The judge against an event `B`** with upward closed slices and the fresh bound `ε` below
`N + 1` entries: from the state before the verifier, of database grade at most `t` with no empty
decompressed cell and in the invariant `Inv`, if every register of `Inv` on which the held verifier
accepts the fresh forgery is in `B`, the winning mass is at most
`(n √(ε tr ρ) + √(potential B ρ + n keepCost ε tr ρ))² + readError · tr ρ`, `n = 3 · 920`. -/
theorem judge_le (B : Set (Store p M)) (hup : ∀ W m, UpClosed (slice B W m)) {N t : ℕ}
    {ε : ℝ≥0∞} (hεtop : ε ≠ ⊤) (hε : ∀ W m, FreshBound (slice B W m) (N + 1) ε)
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (hIncl : ∀ s : Store p M, Inv s.2 →
      heldEval π (hwView s.2.1 s.1) (verifyProg P T (judgeKey p P y) o.1) = some true →
        fresh o → s ∈ B)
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
      ((3 * 920 : ℕ) * (ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ) +
        (QuantumRuntime.potential (hwProjector B) ρ.matrix +
          (3 * 920 : ℕ) * keepCost X Z ε * ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  let : MeasurableSpace (Output × Bool) := ⊤
  exact runtimeR_le B hup hεtop hε Inv MeasurableSpace.measurableSet_top (∅, m₀) _
    (judge_held (M := M) π p P T y f o B Inv hIncl) (judge_calls (M := M) π p P T y f o)
    (judge_nonKeep (M := M) π p P T y f o) htn ρ hs hg

/-- **The judge against the shadow event**: from the state before the verifier, of database grade
at most `t` with no empty decompressed cell and in the invariant `Inv`, if every register of `Inv`
on which the held verifier accepts the fresh forgery is in the shadow event, the winning mass is at
most `(n √(ε tr ρ) + √(potential ρ + n keepCost ε tr ρ))² + readError · tr ρ`, `n = 3 · 920`,
`ε = qrpmRate (Nh + (N + 1)) d`. -/
theorem judge_le_shadow (hπ : PermGood π 18) {Nh N t : ℕ} {F : Hw X Z}
    {structTgt : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X →
      Option (_root_.Quantum.Qrom.Bits 160)}
    {covTail : Hw X Z → Finset (@Paths.Joint.Coord p.params) × M → List X → Bool}
    {d : letI := p.params; Multiset ForsPrice.View}
    (Inv : Hw X Z × (Finset (@Paths.Joint.Coord p.params) × M) → Prop)
    (hIncl : ∀ s : Store p M, Inv s.2 →
      heldEval π (hwView s.2.1 s.1) (verifyProg P T (judgeKey p P y) o.1) = some true →
        fresh o → s ∈ (letI := p.params; Shadow.shadowBad π Nh F structTgt covTail d))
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
        (QuantumRuntime.potential (hwProjector (Shadow.shadowBad π Nh F structTgt covTail d))
            ρ.matrix + (3 * 920 : ℕ) * keepCost X Z (Event.qrpmRate (Nh + (N + 1)) d) *
              ENNReal.ofReal ρ.matrix.trace.re) ^ (2⁻¹ : ℝ)) ^ 2 +
        ENNReal.ofReal (readError X Z 920 920 920) * ENNReal.ofReal ρ.matrix.trace.re := by
  let := p.params
  exact judge_le π p P T y f m₀ o _ (fun W m ↦ Shadow.upClosed_slice_shadowBad W m)
    (Event.qrpmRate_ne_top _ d) (fun W m ↦ Shadow.freshBound_slice_shadowBad hπ (N + 1) W m) Inv
    hIncl ρ hs hg htn

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

end
