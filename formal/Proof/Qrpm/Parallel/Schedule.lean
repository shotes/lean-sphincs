module

public import Proof.Qrpm.Parallel.MacroLane
public import Proof.Qrpm.Parallel.Round

@[expose] public section

/-!
# The layer-major schedule of one parallel permutation layer

One parallel layer `d : Fin P → Bool` of the permutation game (lane `j` calls `φ` if `d j = false`,
`φ⁻¹` if `d j = true`) is simulated by **six synchronized mixed sublayers** of the grouped signature
`Round.mixSpec`: allocate the scratch state of every lane (a copy of its query input), run six calls
of the sublayer port interleaved with local gates, add each scratch state into its lane's
response, and remove all scratch states. Lane `j` calls, at sublayer `t`, the port
`schedPort (d j) t`:

| direction | 1 | 2 | 3 | add | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| forward | K | K' | H | XOR | H | K' | K |
| inverse | H | K' | K | XOR | K | K' | H |

The local gates (`gate`) are those of `Sponge.simCall`: the public permutation `π` (or `π⁻¹`)
between `K` and `K'` in the direction of traversal, and the negations `negRate`, `negCap` around the
calls of the inverse rounds. No classical port is called and the private register is never
measured: the block makes exactly six calls, all at the sublayer port, even when one direction is
absent (`layerCore_charge`, `layerBlock_charge`).

* `layerCore π d`: the block on the layer register `reg P (rpmReg (X × Z)) d`, as an explicit chain
  (`layerBody` then the removal `coGate` of the scratch copies). `layerBlock π d E ℓ` frames it
  beside an arbitrary remainder `E` (`frameBlock`).
* **Semantics** (`runsAs_layerCore`): against any runtime of the grouped signature whose sublayer
  port is the table oracle of a vector read `layerRead rd c` of the private register, the block runs
  as the controlled basis map that applies, at the basis state `t` of the private register, the
  pointwise action `act P (rpmAct φ_t) d` with `φ_t = spongePerm (rd h t, rd k t, rd k' t) π`. The
  scratch copies are restored for **every** basis state of the private register before they are
  removed (`lane_restore`), so the contraction `coGate` acts on its image.
-/

open Matrix
open scoped Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Schedule

open _root_.Quantum _root_.Quantum.Sponge IPFunctor Round Macro

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {P : ℕ}

/-! ## The schedule -/

/-- The sponge port called at sublayer `t` by a lane of direction `b` (`false`: forward). -/
def schedPort : Bool → Fin 6 → SpongePort
  | false => ![.k, .k', .h, .h, .k', .k]
  | true => ![.h, .k', .k, .k, .k', .h]

/-- The port vector of sublayer `t` of the layer `d`. -/
def sched (d : Fin P → Bool) (t : Fin 6) : Fin P → SpongePort :=
  fun j ↦ schedPort (d j) t

variable (X Z) in
/-- The local gates of a lane of direction `b`, in their eight slots: before the first call,
between consecutive calls, before and after the addition, and after the last call. -/
def gate (π : Equiv.Perm (X × Z)) : Bool → Fin 8 → Equiv.Perm (X × Z)
  | false => ![1, π, 1, 1, negRate X Z, negCap X Z * negRate X Z, negCap X Z * π⁻¹ * negCap X Z,
      negCap X Z]
  | true => ![negRate X Z, negCap X Z * negRate X Z, negCap X Z * π⁻¹ * negCap X Z, negCap X Z, 1,
      π, 1, 1]

/-! ## Registers -/

variable (X Z) in
/-- A scratch state read as the register of a port: `(x, z)` for `k` and `k'`, `(z, x)` for `h`. -/
def view : (p : SpongePort) → X × Z ≃ Addr X Z p × Round.Resp X Z p
  | .h => Equiv.prodComm X Z
  | .k => Equiv.refl _
  | .k' => Equiv.refl _

variable (X Z) in
/-- The scratch states of all lanes read as the register of the sublayer with ports `c`. -/
def laneView (c : Fin P → SpongePort) : (Fin P → X × Z) ≃ Lane X Z c where
  toFun σ := (fun j ↦ (view X Z (c j) (σ j)).1, fun j ↦ (view X Z (c j) (σ j)).2)
  invFun l := fun j ↦ (view X Z (c j)).symm (l.1 j, l.2 j)
  left_inv σ := funext fun j ↦ by simp
  right_inv l := by ext j <;> simp

variable (X Z) in
/-- The working register of a layer: the scratch states, then the layer register. -/
abbrev Work (d : Fin P → Bool) : QReg :=
  QReg.of ((Fin P → X × Z) × reg P (rpmReg (X × Z)) d)

/-- The query input of a game port. -/
def inOf : (b : Bool) → rpmReg (X × Z) b → (X × Z) × (X × Z)
  | false => id
  | true => id

/-- Allocate the scratch state of every lane, a copy of its query input. -/
def copyAll (d : Fin P → Bool) (x : reg P (rpmReg (X × Z)) d) :
    (Fin P → X × Z) × reg P (rpmReg (X × Z)) d :=
  (fun j ↦ (inOf (d j) (x j)).1, x)

theorem copyAll_injective (d : Fin P → Bool) : Function.Injective (copyAll (X := X) (Z := Z) d) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- Add a scratch state into the response of a game port. -/
def addE : (b : Bool) → X × Z → Equiv.Perm (rpmReg (X × Z) b)
  | false, a => (Equiv.refl (X × Z)).prodCongr (Equiv.addRight a)
  | true, a => (Equiv.refl (X × Z)).prodCongr (Equiv.addRight a)

/-! ## The block -/

variable (S M') in
/-- The local gates of slot `g` on every lane. -/
noncomputable def gateStage (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (g : Fin 8) :
    QComp (mixSpec X Z S M' P) (Work X Z d) (Work X Z d) Unit :=
  QComp.act (SubInstrument.relabel
    ((Equiv.piCongrRight fun j ↦ gate X Z π (d j) g).prodCongr (Equiv.refl _)))

variable (S M') in
/-- Add every scratch state into its lane's response. -/
noncomputable def addStage (d : Fin P → Bool) :
    QComp (mixSpec X Z S M' P) (Work X Z d) (Work X Z d) Unit :=
  QComp.act (SubInstrument.relabel
    (Equiv.prodShear (Equiv.refl _) fun σ ↦ Equiv.piCongrRight fun j ↦ addE (d j) (σ j)))

variable (S M') in
/-- One call of the sublayer port with ports `c` on the scratch states; the layer register is the
remainder. -/
noncomputable def vecCall (d : Fin P → Bool) (c : Fin P → SpongePort) :
    QComp (mixSpec X Z S M' P) (Work X Z d) (Work X Z d) Unit :=
  (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := mixSpec X Z S M' P) (.inr c)
    (QReg.of (reg P (rpmReg (X × Z)) d)) ((laneView X Z c).prodCongr (Equiv.refl _))).bind
    fun _ ↦ QComp.act (SubInstrument.relabel ((laneView X Z c).symm.prodCongr (Equiv.refl _)))

variable (S M') in
/-- The block before the removal of the scratch copies: allocation, then the six sublayers with
their gates, and the addition after the third. -/
noncomputable def layerBody (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    QComp (mixSpec X Z S M' P) (QReg.of (reg P (rpmReg (X × Z)) d)) (Work X Z d) Unit :=
  (isoGate.{0} (copyAll d) (copyAll_injective d)).bind fun _ ↦
  (gateStage S M' π d 0).bind fun _ ↦ (vecCall S M' d (sched d 0)).bind fun _ ↦
  (gateStage S M' π d 1).bind fun _ ↦ (vecCall S M' d (sched d 1)).bind fun _ ↦
  (gateStage S M' π d 2).bind fun _ ↦ (vecCall S M' d (sched d 2)).bind fun _ ↦
  (gateStage S M' π d 3).bind fun _ ↦ (addStage S M' d).bind fun _ ↦
  (gateStage S M' π d 4).bind fun _ ↦ (vecCall S M' d (sched d 3)).bind fun _ ↦
  (gateStage S M' π d 5).bind fun _ ↦ (vecCall S M' d (sched d 4)).bind fun _ ↦
  (gateStage S M' π d 6).bind fun _ ↦ (vecCall S M' d (sched d 5)).bind fun _ ↦
  gateStage S M' π d 7

variable (S M') in
/-- **The layer-major block** on the layer register: `layerBody`, then the removal of the scratch
copies. -/
noncomputable def layerCore (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    QComp (mixSpec X Z S M' P) (QReg.of (reg P (rpmReg (X × Z)) d))
      (QReg.of (reg P (rpmReg (X × Z)) d)) Unit :=
  (layerBody S M' π d).bind fun _ ↦ coGate.{0} (copyAll d) (copyAll_injective d)

variable (S M') in
/-- **The layer-major block** on the factor `reg P (rpmReg (X × Z)) d` of `A`, beside the
remainder `E`. -/
noncomputable def layerBlock (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    QComp (mixSpec X Z S M' P) A (QReg.of (reg P (rpmReg (X × Z)) d × E)) Unit :=
  frameBlock (layerCore S M' π d) E ℓ

/-! ## Charges -/

section charge

variable {L : LocalSig.{u, v}} {sp : QuantumOracleSpec.{0, 0}} {W : QReg → Type w}

theorem isChargeBound_ofInterp (κ : sp.Port → ℕ) (Iₗ : L.Interp) {A : QReg}
    {x : QuantumComp L sp W A} {n : ℕ} (h : IFreeM.IsChargeBound x (portCharge κ) n) :
    IFreeM.IsChargeBound (ofInterp Iₗ x) (portCharge κ) n := by
  induction x using QuantumComp.inductionOn generalizing n with
  | pure _ _ => exact IFreeM.isChargeBound_pure _ _
  | primBind _ o k ih =>
    rw [isChargeBound_portCharge_primBind_iff] at h
    rw [ofInterp_primBind, isChargeBound_portCharge_primBind_iff]
    exact fun b ↦ ih b (h b)
  | queryBind _ i E ℓ k ih =>
    rw [isChargeBound_portCharge_queryBind_iff] at h
    rw [ofInterp_queryBind, isChargeBound_portCharge_queryBind_iff]
    exact ⟨h.1, fun r ↦ ih r (h.2 r)⟩

/-- Framing preserves every port charge. -/
theorem isChargeBound_frameBlock (κ : sp.Port → ℕ) {C A : QReg} {blk : QComp sp C C Unit}
    {n : ℕ} (h : IFreeM.IsChargeBound blk (portCharge κ) n) (E : QReg) (ℓ : A ≃ C × E) :
    IFreeM.IsChargeBound (frameBlock blk E ℓ) (portCharge κ) n := by
  have hl : IFreeM.IsChargeBound (QuantumComp.liftAux E blk A ℓ) (portCharge κ) n := by
    refine (IFreeM.isChargeBound_traverse_iff (QuantumComp.liftTraversal E) _ ?_ ?_ ?_ ℓ blk n).2 h
    · intro A M e a; cases a <;> exact Function.surjective_id
    · intro A M e a; cases a <;> rfl
    · intro A M e y; trivial
  exact (IFreeM.isChargeBound_bind (isChargeBound_ofInterp κ _ hl) fun _ _ ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ 0).2 fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono
    (Nat.add_zero n).le

end charge

section charge

variable (κ : (mixSpec X Z S M' P).Port → ℕ) {n : ℕ} (hκ : ∀ c, κ (.inr c) ≤ n)

theorem gateStage_charge (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (g : Fin 8) (m : ℕ) :
    IFreeM.IsChargeBound (gateStage S M' π d g) (portCharge κ) m :=
  (isChargeBound_portCharge_primBind_iff κ _ _ m).2 fun _ ↦ IFreeM.isChargeBound_pure _ m

theorem addStage_charge (d : Fin P → Bool) (m : ℕ) :
    IFreeM.IsChargeBound (addStage S M' d) (portCharge κ) m :=
  (isChargeBound_portCharge_primBind_iff κ _ _ m).2 fun _ ↦ IFreeM.isChargeBound_pure _ m

include hκ in
theorem vecCall_charge (d : Fin P → Bool) (c : Fin P → SpongePort) :
    IFreeM.IsChargeBound (vecCall S M' d c) (portCharge κ) n := by
  unfold vecCall
  have hq : IFreeM.IsChargeBound (QuantumComp₂.query (L := LocalSig.instruments.{0})
      (spec := mixSpec X Z S M' P) (A := Work X Z d) (.inr c) (QReg.of (reg P (rpmReg (X × Z)) d))
      ((laneView X Z c).prodCongr (Equiv.refl _))) (portCharge κ) n :=
    (isChargeBound_portCharge_queryBind_iff κ (.inr c) _ _ _ n).2
      ⟨hκ c, fun _ ↦ IFreeM.isChargeBound_pure _ _⟩
  exact (FreeM₂.isChargeBound_bind hq fun _ ↦ (isChargeBound_portCharge_primBind_iff κ _ _ 0).2
    fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (Nat.add_zero n).le

include hκ in
/-- **Six calls, all at the sublayer port**: if every sublayer call is charged at most `n`, the
block is charged at most `6 * n`; classical and scalar ports are never called. -/
theorem layerCore_charge (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    IFreeM.IsChargeBound (layerCore S M' π d) (portCharge κ) (6 * n) := by
  have hg := gateStage_charge (S := S) (M' := M') κ π d
  have hv := vecCall_charge (S := S) (M' := M') κ hκ d
  have hiso : ∀ m, IFreeM.IsChargeBound (isoGate.{0} (spec := mixSpec X Z S M' P)
      (A := QReg.of (reg P (rpmReg (X × Z)) d)) (B := Work X Z d) (copyAll (X := X) (Z := Z) d) (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) m := fun m ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ m).2 fun _ ↦ IFreeM.isChargeBound_pure _ m
  have hco : ∀ m, IFreeM.IsChargeBound (coGate.{0} (spec := mixSpec X Z S M' P)
      (A := Work X Z d) (B := QReg.of (reg P (rpmReg (X × Z)) d)) (copyAll (X := X) (Z := Z) d) (copyAll_injective (X := X) (Z := Z) d)) (portCharge κ) m := fun m ↦
    (isChargeBound_portCharge_primBind_iff κ _ _ m).2 fun _ ↦ IFreeM.isChargeBound_pure _ m
  have h6 : 6 * n = 0 + (0 + (n + (0 + (n + (0 + (n + (0 + (0 + (0 + (n + (0 + (n +
      (0 + (n + 0)))))))))))))) + 0 := by ring
  rw [h6]
  unfold layerCore layerBody
  refine FreeM₂.isChargeBound_bind ?_ fun _ ↦ hco 0
  refine FreeM₂.isChargeBound_bind (hiso 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 0 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 1 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 2 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 3 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (addStage_charge κ d 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 4 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 5 0) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hv _) fun _ ↦ ?_
  refine FreeM₂.isChargeBound_bind (hg 6 0) fun _ ↦ ?_
  exact FreeM₂.isChargeBound_bind (hv _) fun _ ↦ hg 7 0

include hκ in
theorem layerBlock_charge (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    IFreeM.IsChargeBound (layerBlock S M' π d E ℓ) (portCharge κ) (6 * n) :=
  isChargeBound_frameBlock κ (layerCore_charge κ hκ π d) E ℓ

end charge

/-! ## Semantics -/

/-- The round of a lane at a port, read on its scratch state: `σ_k`, `σ_k'` or `ω_h` of the read
`rd p t` of the private register. -/
def laneRound {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i) (p : SpongePort)
    (t : T) : Equiv.Perm (X × Z) :=
  (view X Z p).trans ((oracleEquiv (rd p t)).trans (view X Z p).symm)

/-- The read of `h`, as a function `Z → X`. -/
def rdH {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i) (t : T) : Z → X :=
  rd .h t

/-- The read of `k`, as a function `X → Z`. -/
def rdK {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i) (t : T) : X → Z :=
  rd .k t

/-- The read of `k'`, as a function `X → Z`. -/
def rdK' {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i) (t : T) :
    X → Z :=
  rd .k' t

/-- The permutation simulated at the basis state `t` of the private register. -/
def phiOf {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i)
    (π : Equiv.Perm (X × Z)) (t : T) : Equiv.Perm (X × Z) :=
  spongePerm (rdH rd t, rdK rd t, rdK' rd t) π

/-- The controlled basis map that permutes every scratch state. -/
def onScr {Y T : Type} (e : T → Fin P → Equiv.Perm (X × Z)) :
    ((Fin P → X × Z) × Y) × T → ((Fin P → X × Z) × Y) × T :=
  fun q ↦ ((fun j ↦ e q.2 j (q.1.1 j), q.1.2), q.2)

section lane

variable {T : Type} (rd : (i : SpongePort) → T → Addr X Z i → Round.Resp X Z i) (π : Equiv.Perm (X × Z))
  (t : T)

/-- The lane chain up to the addition: the first three sublayers with their gates. -/
def chain₁ (b : Bool) (s : X × Z) : X × Z :=
  gate X Z π b 3 (laneRound rd (schedPort b 2) t (gate X Z π b 2 (laneRound rd (schedPort b 1) t
    (gate X Z π b 1 (laneRound rd (schedPort b 0) t (gate X Z π b 0 s))))))

/-- The lane chain after the addition: the last three sublayers with their gates. -/
def chain₂ (b : Bool) (s : X × Z) : X × Z :=
  gate X Z π b 7 (laneRound rd (schedPort b 5) t (gate X Z π b 6 (laneRound rd (schedPort b 4) t
    (gate X Z π b 5 (laneRound rd (schedPort b 3) t (gate X Z π b 4 s))))))

theorem negRate_rateRound_negRate (h : Z → X) (s : X × Z) :
    negRate X Z (rateRound h (negRate X Z s)) = (rateRound h)⁻¹ s := by
  rw [rateRound_inv_apply]
  simp [negRate, sub_eq_add_neg, add_comm]

theorem negCap_capacityRound_negCap (k : X → Z) (s : X × Z) :
    negCap X Z (capacityRound k (negCap X Z s)) = (capacityRound k)⁻¹ s := by
  rw [capacityRound_inv_apply]
  simp [negCap, sub_eq_add_neg, add_comm]

theorem laneRound_h (s : X × Z) : laneRound rd .h t s = rateRound (rdH rd t) s := rfl

theorem laneRound_k (s : X × Z) : laneRound rd .k t s = capacityRound (rdK rd t) s := rfl

theorem laneRound_k' (s : X × Z) : laneRound rd .k' t s = capacityRound (rdK' rd t) s :=
  rfl

/-- **The first half of a lane** evaluates `φ` (forward) or `φ⁻¹` (inverse) in place. -/
theorem chain₁_eq (b : Bool) (s : X × Z) :
    chain₁ rd π t b s = portPerm (phiOf rd π t) (QuantumGame.Qrpm.Core.portOf b) s := by
  cases b
  · rfl
  · change negCap X Z (laneRound rd .k t (negCap X Z (π⁻¹ (negCap X Z
      (laneRound rd .k' t (negCap X Z (negRate X Z (laneRound rd .h t (negRate X Z s))))))))) = _
    rw [laneRound_h, negRate_rateRound_negRate, laneRound_k', negCap_capacityRound_negCap,
      laneRound_k, negCap_capacityRound_negCap]
    rfl

/-- **The second half of a lane** evaluates the inverse of the first half in place. -/
theorem chain₂_eq (b : Bool) (s : X × Z) :
    chain₂ rd π t b s = portPerm (phiOf rd π t) (flipPort (QuantumGame.Qrpm.Core.portOf b)) s := by
  cases b
  · change negCap X Z (laneRound rd .k t (negCap X Z (π⁻¹ (negCap X Z
      (laneRound rd .k' t (negCap X Z (negRate X Z (laneRound rd .h t (negRate X Z s))))))))) = _
    rw [laneRound_h, negRate_rateRound_negRate, laneRound_k', negCap_capacityRound_negCap,
      laneRound_k, negCap_capacityRound_negCap]
    rfl
  · rfl

/-- **The scratch copy is restored** at every basis state of the private register. -/
theorem lane_restore (b : Bool) (s : X × Z) : chain₂ rd π t b (chain₁ rd π t b s) = s := by
  rw [chain₁_eq, chain₂_eq]
  exact portPerm_flipPort_apply _ _ s

/-- The addition of the first half into the response is the action of the game port. -/
theorem addE_chain₁ (b : Bool) (r : rpmReg (X × Z) b) :
    addE b (chain₁ rd π t b (inOf b r).1) r = rpmAct (phiOf rd π t) b r := by
  rw [chain₁_eq]
  cases b <;> rfl

theorem inOf_rpmAct (φ : Equiv.Perm (X × Z)) (b : Bool) (r : rpmReg (X × Z) b) :
    (inOf b (rpmAct φ b r)).1 = (inOf b r).1 := by
  cases b <;> rfl

end lane

section run

variable (Q : QuantumRuntime (mixSpec X Z S M' P))
  (rd : (i : SpongePort) → Q.D → Addr X Z i → Round.Resp X Z i)
  (hQ : ∀ c, (Q.step (.inr c)).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead rd c))))

/-- A call of the sublayer port runs as its regrouped basis map, when the port's step is one. -/
theorem runsAs_layerQuery (c : Fin P → SpongePort)
    (g : (mixSpec X Z S M' P).In (.inr c) × Q.D → (mixSpec X Z S M' P).In (.inr c) × Q.D)
    (hg : (Q.step (.inr c)).branch () = MatrixMap.conj (basisMatrix g)) (E : QReg) {A : QReg}
    (ℓ : A ≃ (mixSpec X Z S M' P).In (.inr c) × E) :
    RunsAs Q (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := mixSpec X Z S M' P)
      (.inr c) E ℓ)
      (QuantumRuntime.queryEquivOut ((mixSpec X Z S M' P).In (.inr c)) Q.D E ∘ Prod.map g id ∘
        QuantumRuntime.queryEquivIn ℓ Q.D) := by
  unfold RunsAs
  exact (branch_run₂_query (R := Q) (.inr c) E ℓ ()).trans (branch_queryStep_of_basis Q g hg E ℓ)

theorem runsAs_gateStage (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (g : Fin 8) :
    RunsAs Q (gateStage S M' π d g) (onScr fun _ j ↦ gate X Z π (d j) g) :=
  (runsAs_relabel _).congr fun _ ↦ rfl

theorem runsAs_addStage (d : Fin P → Bool) :
    RunsAs Q (addStage S M' d) fun q ↦ ((q.1.1, fun j ↦ addE (d j) (q.1.1 j) (q.1.2 j)), q.2) :=
  (runsAs_relabel _).congr fun _ ↦ rfl

include hQ in
theorem runsAs_vecCall (d : Fin P → Bool) (c : Fin P → SpongePort) :
    RunsAs Q (vecCall S M' d c) (onScr fun t j ↦ laneRound rd (c j) t) :=
  ((runsAs_layerQuery Q c _ (hQ c) _ _).bind (runsAs_relabel _)).congr fun _ ↦ rfl

include hQ in
/-- **The layer-major block runs as the layer's action**, controlled by the private register. -/
theorem runsAs_layerCore (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    RunsAs Q (layerCore S M' π d) fun q ↦ (act P (rpmAct (phiOf rd π q.2)) d q.1, q.2) := by
  have hg := runsAs_gateStage (S := S) (M' := M') Q π d
  have hv := runsAs_vecCall Q rd hQ d
  have hb := RunsAs.bind' (runsAs_isoGate (R := Q) (A := QReg.of (reg P (rpmReg (X × Z)) d))
    (B := Work X Z d) (copyAll (X := X) (Z := Z) d) (copyAll_injective d))
    (RunsAs.bind' (hg 0) (RunsAs.bind' (hv (sched d 0)) (RunsAs.bind' (hg 1)
    (RunsAs.bind' (hv (sched d 1)) (RunsAs.bind' (hg 2) (RunsAs.bind' (hv (sched d 2))
    (RunsAs.bind' (hg 3) (RunsAs.bind' (runsAs_addStage Q d) (RunsAs.bind' (hg 4)
    (RunsAs.bind' (hv (sched d 3)) (RunsAs.bind' (hg 5) (RunsAs.bind' (hv (sched d 4))
    (RunsAs.bind' (hg 6) (RunsAs.bind' (hv (sched d 5)) (hg 7)))))))))))))))
  refine RunsAs.bind_coGate hb _ _ _ fun q ↦ ?_
  obtain ⟨x, t⟩ := q
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) rfl
  · change chain₂ rd π t (d j) (chain₁ rd π t (d j) (inOf (d j) (x j)).1) =
      (inOf (d j) (rpmAct (phiOf rd π t) (d j) (x j))).1
    rw [lane_restore, inOf_rpmAct]
  · exact addE_chain₁ rd π t (d j) (x j)

end run

end leanSphincs.QuantumGame.Parallel.Qrpm.Schedule

end
