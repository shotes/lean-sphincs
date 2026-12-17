module

public import Proof.Quantum.Multi.Live
public import Proof.Quantum.Multi.Twin
public import Proof.Qrom.Assembly.WindowCut

@[expose] public section

/-!
# Live digest cells of the shared QROM digest oracle

For `n` users with public parameters `P u` and public data `d u`, the key `(u, m)` owns the fiber
of its `2^160` physical digest addresses `loc P d (u, m) b = location (P u) (d u) m b`, of
`120`-byte inputs. Under distinct public parameters equal physical locations have equal keys and
bases (`loc_eq_key`), so fibers of distinct keys are disjoint, also for equal messages of
different users. The live grade (`liveG`) is the prior grade of the store off every cell outside
the fibers of the keys not yet requested, counting compressed and hardwired cells with
multiplicity. The store is any hardware register `HwReg DigestResponse Address N`.

* `cellCost_live`: a cell outside the live fibers is free; in particular every cell that is not
  the address of a `120`-byte input (`cellCost_short`), and every digest cell of a requested key
  (`cellCost_requested`).
* `window_live`: at the first request of a key, the mass of the basis states failing the clear
  window test at a fresh start, plus `L / 2^160` times the live potential after the key is
  retired, is at most `L / 2^160` times the live potential before.
* `par_injective`: distinct public fields give distinct encoded public parameters.
-/

namespace leanSphincs.QuantumGame.Multi.Scan

open Finset Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView
  Concrete Qrom.Assembly Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.PriorGrade
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key load excl live mem_excl)
open scoped ENNReal

section cells

variable [Params] {n : ℕ} (P : Fin n → PublicParameter) (d : Fin n → PublicData)

/-- The physical digest address of the key `(u, m)` at base `b`. -/
def loc (k : Key n) (b : Base) : Address := location (P k.1) (d k.1) k.2 b

theorem loc_fst (k : Key n) (b : Base) : (loc P d k b).1 = 120 := by
  change (((digestInput (P k.1) (d k.1) (decMessage k.2) b).val.length : ℕ) : ZMod 843) = 120
  rw [location_len, Nat.cast_ofNat]

theorem loc_inj (k : Key n) : Function.Injective (loc P d k) :=
  location_inj (P k.1) (d k.1) k.2

variable {P d}

/-- Equal physical locations have equal public parameters, messages and bases, whatever the
roots. -/
theorem loc_eq {k k' : Key n} {b b' : Base} (h : loc P d k b = loc P d k' b') :
    P k.1 = P k'.1 ∧ k.2 = k'.2 ∧ b = b' := by
  have hi := location_len (P k.1) (d k.1) k.2 b
  have hj := location_len (P k'.1) (d k'.1) k'.2 b'
  unfold loc location at h
  obtain ⟨hp, -, hm, hb⟩ :=
    digestAddr_injective (address_inj (hi.trans_le (by decide)) (hj.trans_le (by decide)) h)
  refine ⟨hp, ?_, hb⟩
  rw [← leanSphincs.Quantum.Codec.reqOf_decMessage k.2,
    ← leanSphincs.Quantum.Codec.reqOf_decMessage k'.2]
  exact congrArg leanSphincs.Quantum.Codec.reqOf hm

/-- **Physical locations are keyed**: under distinct public parameters, equal locations have
equal users, messages and bases. -/
theorem loc_eq_key (hP : Function.Injective P) {k k' : Key n} {b b' : Base}
    (h : loc P d k b = loc P d k' b') : k = k' ∧ b = b' := by
  obtain ⟨hp, hm, hb⟩ := loc_eq h
  exact ⟨Prod.ext (hP hp) hm, hb⟩

variable (P d)

/-- The live grade of a store at memo `t`. -/
noncomputable def liveG {N : Type} (t : Memo (Key n)) (s : HwReg DigestResponse Address N) : ℕ :=
  priorGrade (excl (loc P d) t) s

/-- The clear window of a first request of `k` at word `w`: no compressed or hardwired cell of
the store meets the `L` consecutive bases from `base w` in the fiber of `k`. -/
def clear (L : ℕ) (B : QReg) (N : Type) (k : Key n) (w : Word) :
    Set (B × HwReg DigestResponse Address N) :=
  {a | ∃ z ∈ window (loc P d k) (base w) L, (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome}ᶜ

/-- On the store of the scalar machine the keyed clear window is the clear window of the user. -/
theorem clear_store (L : ℕ) (B : QReg) (k : Key n) (w : Word) :
    clear P d L B (Finset Coord × Selector.Memory) k w = Staged.clear (P k.1) (d k.1) L B k.2 w :=
  rfl

theorem cellCost_live {t : Memo (Key n)} {z : Address}
    (h : ∀ k b, t k = none → loc P d k b ≠ z) : cellCost (excl (loc P d) t) z = 0 := by
  have hz : z ∈ excl (loc P d) t := mem_excl.2 fun k hk b ↦ h k b hk
  simp only [PriorGrade.cellCost, hz, ↓reduceIte]

/-- Every cell that is not the address of a `120`-byte input is free. -/
theorem cellCost_short (t : Memo (Key n)) {z : Address} (hz : z.1 ≠ 120) :
    cellCost (excl (loc P d) t) z = 0 :=
  cellCost_live P d fun k b _ he ↦ hz (he ▸ loc_fst P d k b)

/-- Every digest cell of a requested key is free, under distinct public parameters. -/
theorem cellCost_requested (hP : Function.Injective P) {t : Memo (Key n)} {k : Key n}
    (hk : t k ≠ none) (b : Base) : cellCost (excl (loc P d) t) (loc P d k b) = 0 :=
  cellCost_live P d fun _ _ hk' he ↦ hk ((loc_eq_key hP he).1 ▸ hk')

/-- **The window charge of a first request** on the store. -/
theorem window_live (hP : Function.Injective P) (L : ℕ) (B : QReg) {N : Type} [Fintype N]
    {t : Memo (Key n)} {k : Key n} (hk : t k = none)
    (ρ : SubState (B × HwReg DigestResponse Address N)) :
    avg (fun w ↦ diagMass (clear P d L B N k w)ᶜ ρ.matrix +
        (L / 2 ^ 160 : ℝ≥0∞) * load (liveG P d) (Function.update t k (some w)) ρ) ≤
      (L / 2 ^ 160 : ℝ≥0∞) * load (liveG P d) t ρ := by
  let w₀ : Word := base.symm 0
  have hl (w : Word) : load (liveG P d) (Function.update t k (some w)) ρ =
      load (liveG P d) (Function.update t k (some w₀)) ρ := by
    unfold load liveG
    rw [Keyed.excl_update_word t k w w₀]
  rw [avg_add, avg_congr fun w ↦ congrArg _ (hl w), avg_const]
  simp only [clear, compl_compl]
  let f (b : Base) := diagMass {a : B × HwReg DigestResponse Address N |
    ∃ z ∈ window (loc P d k) b L, (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome} ρ.matrix
  rw [avg_equiv base f]
  exact Keyed.avg_window_live (α := B × HwReg DigestResponse Address N) (fun a ↦ a.2.1.1)
    (fun a ↦ a.2.2.1.1) (fun _ _ _ _ h ↦ (loc_eq_key hP h).1) (loc_inj P d) hk w₀ L ρ.matrix

end cells

/-- **Distinct public fields give distinct public parameters**, whatever the private tables. -/
theorem par_injective (p : Profile) {n : ℕ} {A : Fin n → Word} (hA : Function.Injective A)
    (T : Fin n → Table) : Function.Injective fun u ↦ par p (A u) (T u) := by
  intro u v h
  refine hA (Vector.toList_inj.mp ?_)
  rw [← par_bytes p (A u) (T u), ← par_bytes p (A v) (T v)]
  let _ := p.params
  exact congrArg (bytesLE hashBytes) h

end leanSphincs.QuantumGame.Multi.Scan
