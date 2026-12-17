module

public import Proof.Qrpm.Multi.Template
public import Proof.Qrpm.Assembly.TrialAsk

@[expose] public section

/-!
# A digest call of one user in the joint machine

User `i`'s realized digest call `GraphRuntime.Staged.ask π mk B x`, lifted along its lane
(`liftRₙ i`), reads the shared hardware and updates only user `i`'s inner memory. Its value on the
joint record runtime is the value of the native joint call with the lifted mark:

* `liftUpd`, `liftC`, `liftMark`: a memory update, a read and a mark of user `i` on the joint
  memory `Fin n → M`, changing user `i`'s slot only.
* `upd_liftRead`, `read_liftRead`: the lane's read of a lifted local read is the lifted read of
  the joint read (the disclosed set is unchanged by a read).
* `vR_liftR_readCall`, `vR_liftR_bind`, `vR_liftR_map`: the value calculus of lifted reads.
* `vR_liftR_ask`: **the value of user `i`'s lifted digest call is the joint `Trial.trial`** at the
  lifted mark. The lifted continuation sees the user's view of the memory; the call's continuation
  reads only the three answers.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.StaticWave
  _root_.leanSphincs.QuantumGame.StaticWave.Cut _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  _root_.Quantum.QuantumRuntime _root_.leanSphincs.QuantumGame.Stopped
open scoped ENNReal Classical

variable {n : ℕ} {M : Type}

/-- **A memory update of user `i`** on the joint inner memories. -/
def liftUpd (i : Fin n) {V : Type} (f : M → Option V → M) : (Fin n → M) → Option V → Fin n → M :=
  fun g o ↦ Function.update g i (f (g i) o)

/-- **A read of user `i`** on the joint inner memories. -/
def liftC (i : Fin n) : HwRead X Z M → HwRead X Z (Fin n → M)
  | .readH z f => .readH z (liftUpd i f)
  | .readK x f => .readK x (liftUpd i f)
  | .readK' x f => .readK' x (liftUpd i f)

/-- **The mark of user `i`** on the joint inner memories. -/
def liftMark (i : Fin n) (mk : GraphRuntime.Staged.Mark M) :
    GraphRuntime.Staged.Mark (Fin n → M) :=
  fun x s ↦ liftUpd i (mk x s)

theorem liftUpd_keepR (i : Fin n) {V : Type} : liftUpd i (keepR (M := M) (Y := V)) = keepR := by
  funext g o
  exact Function.update_eq_self i g

variable [Params] (i : Fin n)

/-- The lane's update of a lifted local update: the disclosed set is unchanged. -/
theorem upd_liftRead {V : Type} (f : M → Option V → M) (g : JMem n (Coord n) M) (o : Option V) :
    (lane i).upd (fun m o ↦ (m.1, f m.2 o)) g o = (g.1, liftUpd i f g.2 o) := by
  refine Prod.ext (Finset.union_eq_left.mpr fun c hc ↦ ?_) rfl
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hc
  exact (lane i).mem_view.mp hs

/-- **The lane's read of a lifted local read** is the lifted joint read. -/
theorem read_liftRead (c : HwRead X Z M) :
    (lane i).read (liftRead (S := Paths.Joint.Coord) c) = liftRead (S := Coord n) (liftC i c) := by
  cases c with
  | readH z f => exact congrArg (HwRead.readH z) (funext fun g ↦ funext (upd_liftRead i f g))
  | readK x f => exact congrArg (HwRead.readK x) (funext fun g ↦ funext (upd_liftRead i f g))
  | readK' x f => exact congrArg (HwRead.readK' x) (funext fun g ↦ funext (upd_liftRead i f g))

/-- The result of a lifted joint read, read back as the local result of user `i`. -/
def unliftC : (c : HwRead X Z M) → (liftRead (S := Coord n) (liftC i c)).Result → c.Result
  | .readH _ _, r => (r.1, r.2.2 i)
  | .readK _ _, r => (r.1, r.2.2 i)
  | .readK' _ _, r => (r.1, r.2.2 i)

variable [Fintype M] [DecidableEq M] (m₀ : JMem n (Coord n) M) {A : QReg}
  {D : Paths.Joint.Coord → Type} {good : LazyProg X Z Paths.Joint.Coord D → Prop}
  (v : (s : Paths.Joint.Coord) → D s)

local notation "Stₙ" => Live.State X Z (Coord n) (Fin n → M)

/-- The value of a read port of the joint record runtime, the relabelling back and a result. -/
theorem vR_readPort {β : Type} (c' : HwRead X Z (JMem n (Coord n) M)) (k : c'.Result → β)
    {G : β → SubState (A × Stₙ) → ℝ≥0∞} (hG : ∀ b, Payoff (G b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (QuantumComp₂.queryBind (spec := recHwSpec X Z (Coord n) (Fin n → M))
      (L := LocalSig.instruments) (.inl (.inl (.inr c'))) A (Equiv.uniqueProd A Unit).symm
      (fun r ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
        (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
          QuantumComp₂.pure (k r))) G ρ =
      ∑' r, G (k r) (Trial.join (Trial.qpost m₀ c' ρ r)) := by
  refine (Trial.val_queryBind (R := runtimeR (X := X) (Z := Z) m₀) _ _ _ _ hG ρ).trans ?_
  refine tsum_congr fun r ↦ ?_
  refine (Trial.val_primBind (R := runtimeR (X := X) (Z := Z) m₀) (Trial.joinOp A)
    (fun _ ↦ QuantumComp₂.pure (k r)) hG _).trans ?_
  let _ : Unique (LocalSig.instruments.Outcome (Trial.joinOp A)) := inferInstanceAs (Unique Unit)
  rw [tsum_eq_single default fun b hb ↦ (hb (Subsingleton.elim b default)).elim]
  exact Trial.val_pure (R := runtimeR (X := X) (Z := Z) m₀) _ hG _

theorem lane_upd_liftRead {V : Type} (f : M → Option V → M) :
    (lane i).upd (fun m o ↦ (m.1, f m.2 o)) = fun m o ↦ (m.1, liftUpd i f m.2 o) :=
  funext fun g ↦ funext (upd_liftRead i f g)

/-- **The value of a lifted `k` read** of user `i`: the joint `k` read, the continuation reading
the user's answer and inner memory. -/
theorem vR_liftR_readK (x : X) {G : Option Z × M → SubState (A × Stₙ) → ℝ≥0∞}
    (hG : ∀ b, Payoff (G b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (readCall (.readK x keepR) A)))) G ρ =
      ∑' r : Option Z × JMem n (Coord n) M, G (r.1, r.2.2 i) (Trial.join (Trial.qK m₀ x ρ r)) := by
  rw [Trial.realize_readCall]
  show Trial.vR m₀ (QuantumComp₂.queryBind (spec := recHwSpec X Z (Coord n) (Fin n → M))
    (L := LocalSig.instruments) (.inl (.inl (.inr (.readK x ((lane i).upd
      fun m o ↦ (m.1, keepR m.2 o)))))) A (Equiv.uniqueProd A Unit).symm
    (fun (r : Option Z × JMem n (Coord n) M) ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
      (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
        QuantumComp₂.pure ((r.1, r.2.2 i) : Option Z × M))) G ρ = _
  rw [lane_upd_liftRead, liftUpd_keepR]
  exact vR_readPort m₀ (.readK x fun m o ↦ (m.1, keepR m.2 o))
    (fun (r : Option Z × JMem n (Coord n) M) ↦ ((r.1, r.2.2 i) : Option Z × M)) hG ρ

/-- **The value of a lifted `k'` read** of user `i`. -/
theorem vR_liftR_readK' (x : X) {G : Option Z × M → SubState (A × Stₙ) → ℝ≥0∞}
    (hG : ∀ b, Payoff (G b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (readCall (.readK' x keepR) A)))) G ρ =
      ∑' r : Option Z × JMem n (Coord n) M, G (r.1, r.2.2 i) (Trial.join (Trial.qK' m₀ x ρ r)) := by
  rw [Trial.realize_readCall]
  show Trial.vR m₀ (QuantumComp₂.queryBind (spec := recHwSpec X Z (Coord n) (Fin n → M))
    (L := LocalSig.instruments) (.inl (.inl (.inr (.readK' x ((lane i).upd
      fun m o ↦ (m.1, keepR m.2 o)))))) A (Equiv.uniqueProd A Unit).symm
    (fun (r : Option Z × JMem n (Coord n) M) ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
      (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
        QuantumComp₂.pure ((r.1, r.2.2 i) : Option Z × M))) G ρ = _
  rw [lane_upd_liftRead, liftUpd_keepR]
  exact vR_readPort m₀ (.readK' x fun m o ↦ (m.1, keepR m.2 o))
    (fun (r : Option Z × JMem n (Coord n) M) ↦ ((r.1, r.2.2 i) : Option Z × M)) hG ρ

/-- **The value of a lifted `h` read** of user `i`, with its memory update on user `i`'s slot. -/
theorem vR_liftR_readH (z : Z) (f : M → Option X → M) {G : Option X × M → SubState (A × Stₙ) → ℝ≥0∞}
    (hG : ∀ b, Payoff (G b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (readCall (.readH z f) A)))) G ρ =
      ∑' r : Option X × JMem n (Coord n) M,
        G (r.1, r.2.2 i) (Trial.join (Trial.qH m₀ z (liftUpd i f) ρ r)) := by
  rw [Trial.realize_readCall]
  show Trial.vR m₀ (QuantumComp₂.queryBind (spec := recHwSpec X Z (Coord n) (Fin n → M))
    (L := LocalSig.instruments) (.inl (.inl (.inr (.readH z ((lane i).upd
      fun m o ↦ (m.1, f m.2 o)))))) A (Equiv.uniqueProd A Unit).symm
    (fun (r : Option X × JMem n (Coord n) M) ↦ (QComp.act (A := QReg.of (Unit × A)) (B := A)
      (SubInstrument.relabel (Equiv.uniqueProd A Unit))).bind fun _ ↦
        QuantumComp₂.pure ((r.1, r.2.2 i) : Option X × M))) G ρ = _
  rw [lane_upd_liftRead]
  exact vR_readPort m₀ (.readH z fun m o ↦ (m.1, liftUpd i f m.2 o))
    (fun (r : Option X × JMem n (Coord n) M) ↦ ((r.1, r.2.2 i) : Option X × M)) hG ρ

theorem vR_liftR_bind {α β : Type} (x : QComp (hwReadSpec X Z M) A A α)
    (k : α → QComp (hwReadSpec X Z M) A A β)
    {F : β → SubState (A × Stₙ) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (x.bind k)))) F ρ =
      Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good x)))
        (fun a σ ↦ Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (k a)))) F σ) ρ := by
  rw [readLift_bind₂, realizeT_bind₂]
  have h := liftRₙ_bind i (realizeT v (readLiftQ good x) : QComp _ A A α)
    fun a ↦ (realizeT v (readLiftQ good (k a)) : QComp _ A A β)
  exact (congrArg (fun z ↦ Trial.vR m₀ z F ρ) h).trans (Trial.vR_bind m₀ _ _ hF ρ)

theorem vR_liftR_map {α β : Type} (f : α → β) (x : QComp (hwReadSpec X Z M) A A α)
    {F : β → SubState (A × Stₙ) → ℝ≥0∞} (hF : ∀ b, Payoff (F b)) (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good (QuantumComp₂.map f x)))) F ρ =
      Trial.vR m₀ (liftRₙ i (realizeT v (readLiftQ good x))) (fun a σ ↦ F (f a) σ) ρ := by
  rw [QuantumComp₂.map_eq_bind_pure, vR_liftR_bind i m₀ v _ _ hF]
  congr 1
  funext a σ
  exact Trial.vR_pure m₀ (f a) hF σ

/-- **The value of user `i`'s lifted digest call** is the joint call at the lifted mark. -/
theorem vR_liftR_ask (π : Equiv.Perm (X × Z)) (mk : GraphRuntime.Staged.Mark M)
    (x : GraphSigner.Input) {F : HashOutput → SubState (A × Stₙ) → ℝ≥0∞} (hF : ∀ y, Payoff (F y))
    (ρ : SubState (A × Stₙ)) :
    Trial.vR m₀ (liftRₙ i (realizeT v (GraphRuntime.Staged.ask (D := D) π mk A x)))
      F ρ = Trial.trial m₀ π false (keccakStateEquiv (absorbOne x.val)) (liftMark i mk x) F ρ := by
  unfold GraphRuntime.Staged.ask taggedPerm Trial.trial
  refine (vR_liftR_map i m₀ v _ _ hF ρ).trans ?_
  refine (vR_liftR_map i m₀ v _ _ (fun b ↦ hF _) ρ).trans ?_
  refine (vR_liftR_bind i m₀ v _ _ (fun b ↦ hF _) ρ).trans ?_
  refine (vR_liftR_readK i m₀ v _ (fun a ↦ Trial.payoff_vR m₀ _ fun b ↦ hF _) ρ).trans ?_
  refine tsum_congr fun r₁ ↦ ?_
  refine (vR_liftR_bind i m₀ v _ _ (fun b ↦ hF _) _).trans ?_
  refine (vR_liftR_readK' i m₀ v _ (fun a ↦ Trial.payoff_vR m₀ _ fun b ↦ hF _) _).trans ?_
  refine tsum_congr fun r₂ ↦ ?_
  refine (vR_liftR_map i m₀ v _ _ (fun b ↦ hF _) _).trans ?_
  refine (vR_liftR_readH i m₀ v _ _ (fun b ↦ hF _) _).trans ?_
  refine tsum_congr fun r₃ ↦ ?_
  simp only [Trial.t₃, Trial.t₂, Trial.t₁, Trial.keep, Trial.guard,
    Bool.false_eq_true, ↓reduceIte, Set.mem_univ, Set.ofPred_true, Trial.retain_univ]
  rfl

end leanSphincs.QuantumGame.Multi.Qrpm
