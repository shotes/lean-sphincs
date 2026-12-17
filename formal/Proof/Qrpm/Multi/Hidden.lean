module

public import Proof.Qrpm.Multi.GroupBound
public import Proof.Qrpm.Multi.ContactMass
public import Proof.Qrpm.Multi.Projection
public import Proof.Qrpm.Multi.Ledger

@[expose] public section

/-!
# The grouped hidden comparison and the contact mass of the linked program

For a linked program `x` of all users over the joint template signature `Kitₙ` (one record set,
one hardware memory, shared structural keys) with

* `Disc x ∅` and the support witness `validₙ` on every observed query (every user's projection
  of the shared record is witnessed for its frozen masks),
* at most `6 W = 6 P q` scalar sponge calls and `Kp` reads on every path, and
* a grouped witness with at most `6 q` quantum calls on every path,

the global sources `sourcesₙ` (hidden sources of weight `κ = 2u`, `u = 2^-160`, per global cell
from capacity load two, no union over users) give, on the **uncut, unprojected** game:

* `hiddenₙ_of`: `E restrictedₙ ≤ (√(E bareₙ) + hiddenAmpₙ Kp P q)²` against the full structural
  union `layerₙ`, with `hiddenAmpₙ Kp P q = 12 √2 q √P / 2^80 + √(2 Kp u)`
  (`hiddenAmpₙ_eq_groupedRow`: the ledger row `groupedRow` at `Kp = reads p n B`);
* `contactₙ_of`: `E w(contactSetₙ) ≤ (6 W + Kp) 2u` by the same scalar weights
  (`contact_le_row`: its root is the ledger row `contactRow`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open IPFunctor _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumBridge _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Spec Private
open _root_.leanSphincs.QuantumGame.StaticWave (Support.observe)
open _root_.leanSphincs.QuantumGame.Parallel.Qrpm.Round (Groups)
open scoped ENNReal Kronecker Classical

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) {M : Type} [Fintype M]
  [DecidableEq M] (m₀ : Fin n → M)

/-- **The support witness** of a linked program: on every observed query, every user's projection
of the shared record is witnessed for its frozen masks. -/
def SupportWitness (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool)) : Prop :=
  letI := p.params
  ∀ w : World n, (runtimeR (X := X) (Z := Z) ((∅ : Finset (Coord n)), m₀)).ForallQueries
    .instruments (Qrpm.Mass.invSupp (runtimeR ((∅ : Finset (Coord n)), m₀)) Support.observe
      (validₙ π p A w)) (realizeT w x)
    ((SubState.basis ()).matrix ⊗ₖ
      (runtimeR (X := X) (Z := Z) ((∅ : Finset (Coord n)), m₀)).init.matrix)

/-- At most `W` scalar sponge calls on every path. -/
def SpongeBound (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool)) (W : ℕ) : Prop :=
  letI := p.params
  ∀ w : World n, IFreeM.IsChargeBound (realizeT w x) (portCharge fun i ↦
    if extCls X Z (Finset (Coord n) × (Fin n → M)) (recSpec (Coord n) (Fin n → M)) i then 0
    else 1) W

/-- At most `r` reads on every path. -/
def ReadBound (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool)) (r : ℕ) : Prop :=
  letI := p.params
  ∀ w : World n, IFreeM.IsChargeBound (realizeT w x) (portCharge fun i ↦
    if Qrom.Mass.readPort (X := X) (Z := Z) (S := Coord n) (M' := Fin n → M) i then 1 else 0) r

variable {π p A m₀}

/-- **The grouped hidden comparison of the linked program**: against the global structural
union, at most `12 √2 q √P / 2^80 + √(2 Kp u)` in amplitude. -/
theorem hiddenₙ_of {x : QComp (@Kitₙ p.params M n) U U (Output n × Bool)} (hy : Disc x ∅)
    (hs : SupportWitness π p A m₀ x) {Kp P q : ℕ} (hW : SpongeBound p x (6 * (P * q)))
    (hr : ReadBound p x Kp)
    (hg : ∀ w : @World p.params n, Groups P ((∅ : Finset (@Coord p.params n)), m₀) (6 * q) w x) :
    avg (restrictedₙ π p A m₀ x) ≤
      (avg (bareₙ p m₀ x) ^ (2⁻¹ : ℝ) + hiddenAmpₙ Kp P q) ^ 2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output n × Bool) := ⊤
  have h := grouped_hybrid P ((∅ : Finset (Coord n)), m₀) x hy (validₙ π p A) hs
    (absentHₙ π p A) (absentKₙ π p A) (absentK'ₙ π p A) _ (sourcesₙ π p A (Fin n → M))
    (layerₙ π p A) (coversₙ π p A) hW hr hg (graphWon n) (MeasurableSpace.measurableSet_top)
  rw [hiddenAmpₙ, ← add_assoc]
  exact h

variable (π p A m₀) in
/-- The contact weight of the linked program at the end of the whole uncut game, verifier
included. -/
noncomputable def contactWeightₙ (x : QComp (@Kitₙ p.params M n) U U (Output n × Bool))
    (w : @World p.params n) : ℝ≥0∞ :=
  letI := p.params
  (runtimeR (X := X) (Z := Z) ((∅ : Finset (Coord n)), m₀)).eventWeight .instruments
    (hwProjector (contactSetₙ π p A w)) (realizeT w x)
    ((SubState.basis ()).matrix ⊗ₖ
      (runtimeR (X := X) (Z := Z) ((∅ : Finset (Coord n)), m₀)).init.matrix)

/-- **The global contact mass**: `E w(Contact) ≤ (6 W + Kp) 2u` with the same uncut scalar weights
as the grouped comparison. -/
theorem contactₙ_of {x : QComp (@Kitₙ p.params M n) U U (Output n × Bool)} (hy : Disc x ∅)
    (hs : SupportWitness π p A m₀ x) {Kp P q : ℕ} (hW : SpongeBound p x (6 * (P * q)))
    (hr : ReadBound p x Kp) :
    avg (contactWeightₙ π p A m₀ x) ≤
      (6 * ((P * q : ℕ) : ℝ≥0∞) + Kp) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
  let _ := p.params
  have h := contact_sources ((∅ : Finset (Coord n)), m₀) x hy (validₙ π p A) hs
    (absentHₙ π p A) (absentKₙ π p A) (absentK'ₙ π p A) _ (sourcesₙ π p A (Fin n → M)) hW hr
  push_cast at h ⊢
  exact h

/-! ## The ledger rows -/

/-- **The grouped term is the ledger row** at the read budget `Kp = reads p n B` and width `P`. -/
theorem hiddenAmpₙ_eq_groupedRow (p : Profile) (n B P q : ℕ) :
    hiddenAmpₙ (reads p n B) P q = groupedRow p n B P q := by
  rw [hiddenAmpₙ_eq, groupedRow, readsAmp]

/-- **The contact amplitude is the ledger row** at `Kp = reads p n B` and width `P`. -/
theorem contact_le_row (p : Profile) (n B P q : ℕ) {c : ℝ≥0∞}
    (h : c ≤ (6 * ((P * q : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) :
    c ^ (2⁻¹ : ℝ) ≤ contactRow p n B P q :=
  ENNReal.rpow_le_rpow h (by norm_num)

end leanSphincs.QuantumGame.Multi.Qrpm

end
