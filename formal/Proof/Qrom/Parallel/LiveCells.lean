module

public import Proof.Quantum.Parallel.Live
public import Proof.Quantum.Parallel.TwinCut
public import Proof.Qrom.Assembly.WindowCut

@[expose] public section

/-!
# Live digest cells of the QROM runtime

The fiber of a request `m` is the set of its `2^160` digest addresses `WindowCut.location`, of
`120`-byte inputs. Fibers of distinct requests are disjoint. The live grade (`liveG`) is the prior
grade of runtime 2 off every cell that is not in the fiber of a message not yet requested.

* `cellCost_live`: a cell outside the live fibers is free; in particular every cell that is not
  the address of a `120`-byte input (`cellCost_short`), and every digest cell of a requested
  message (`cellCost_requested`).
* `window_live`: at the first request for `m`, the mass of the basis states failing the clear
  window test at a fresh start, plus `L / 2^160` times the live potential after `m`, is at most
  `L / 2^160` times the live potential before.
-/

namespace leanSphincs.QuantumGame.Qrom.Parallel

open Finset Private Stopped StaticWave StaticWave.Cut GraphSigner QuantumBridge Spec
  Security Security.GraphView Concrete Assembly Assembly.Staged Assembly.PriorGrade
  Parallel.Amortized _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable [Params] (A : PublicParameter) (d : PublicData)

theorem location_msg (m m' : Req) (b b' : Base) (h : location A d m b = location A d m' b') :
    m = m' := by
  have hi := location_len A d m b
  have hj := location_len A d m' b'
  unfold location at h
  have he := (digestAddr_injective (address_inj (hi.trans_le (by decide)) (hj.trans_le (by decide))
    h)).2.2.1
  rw [← leanSphincs.Quantum.Codec.reqOf_decMessage m, ← leanSphincs.Quantum.Codec.reqOf_decMessage m']
  exact congrArg leanSphincs.Quantum.Codec.reqOf he

/-- The live grade of the oracle register of runtime 2 at memo `t`. -/
noncomputable def liveG (t : Memo) (s : Store) : ℕ :=
  priorGrade (excl (location A d) t) s

theorem location_fst (m : Req) (b : Base) : (location A d m b).1 = 120 := by
  change (((digestInput A d (decMessage m) b).val.length : ℕ) : ZMod 843) = 120
  rw [location_len, Nat.cast_ofNat]

theorem cellCost_live {t : Memo} {z : Address}
    (h : ∀ m b, t m = none → location A d m b ≠ z) :
    PriorGrade.cellCost (excl (location A d) t) z = 0 := by
  have hz : z ∈ excl (location A d) t := mem_excl.2 fun m hm b ↦ h m b hm
  simp only [PriorGrade.cellCost, hz, ↓reduceIte]

theorem cellCost_short (t : Memo) {z : Address} (hz : z.1 ≠ 120) :
    PriorGrade.cellCost (excl (location A d) t) z = 0 :=
  cellCost_live A d fun m b _ he ↦ hz (he ▸ location_fst A d m b)

theorem cellCost_requested {t : Memo} {m : Req} (hm : t m ≠ none) (b : Base) :
    PriorGrade.cellCost (excl (location A d) t) (location A d m b) = 0 :=
  cellCost_live A d fun m' b' hm' he ↦ hm (location_msg A d m' m b' b he ▸ hm')

/-- **The window charge of a first request** on the register of runtime 2. -/
theorem window_live (L : ℕ) (B : QReg) {t : Memo} {m : Req} (hm : t m = none)
    (ρ : SubState (B × Store)) :
    avg (fun w ↦ diagMass (clear A d L B m w)ᶜ ρ.matrix +
        (L / 2 ^ 160 : ℝ≥0∞) * load (liveG A d) (Function.update t m (some w)) ρ) ≤
      (L / 2 ^ 160 : ℝ≥0∞) * load (liveG A d) t ρ := by
  let w₀ : Word := base.symm 0
  have hl (w : Word) : load (liveG A d) (Function.update t m (some w)) ρ =
      load (liveG A d) (Function.update t m (some w₀)) ρ := by
    have he : live (location A d) (Function.update t m (some w)) =
        live (location A d) (Function.update t m (some w₀)) := by
      ext z
      simp only [live, mem_filter, mem_univ, true_and]
      refine exists_congr fun m' ↦ and_congr_left fun _ ↦ ?_
      by_cases h : m' = m
      · subst h
        simp
      · simp [Function.update_of_ne h]
    unfold load liveG excl
    rw [he]
  rw [avg_add, avg_congr fun w ↦ congrArg _ (hl w), avg_const]
  simp only [clear, compl_compl]
  let f (b : Base) := diagMass {a : B × Store | ∃ z ∈ window (location A d m) b L,
    (a.2.1.1 z).isSome ∨ (a.2.2.1.1 z).isSome} ρ.matrix
  rw [avg_equiv base f]
  exact avg_window_live (α := B × Store) (fun a ↦ a.2.1.1) (fun a ↦ a.2.2.1.1)
    (fun m m' b b' h ↦ location_msg A d m m' b b' h) (location_inj A d) hm w₀ L ρ.matrix

end leanSphincs.QuantumGame.Qrom.Parallel
