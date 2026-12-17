module

public import Proof.Qrpm.Parallel.MacroCount
public import Proof.Qrpm.Parallel.MacroSerial

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open scoped ENNReal ComplexOrder

/-- Pull a lane-local counting observable through a serial execution. The predecessor map
permutes only earlier wires and preserves the controlling database. Neither distinct addresses
nor a tensor-product input state are required. -/
theorem serialPrefix_cntMass {I : Type} {P : ℕ} (Rg : I → QReg) (d : Fin P → I)
    (O : QuantumRuntime (directSpec Rg)) (G : (i : I) → O.D → Equiv.Perm (Rg i))
    (hO : ∀ i, (O.step i).branch () = MatrixMap.conj (basisMatrix fun q : Rg i × O.D ↦
      (G i q.2 q.1, q.2)))
    (w : ∀ i, Matrix (Rg i × O.D) (Rg i × O.D) ℂ → ℝ≥0∞) (n : ∀ i, Rg i × O.D → ℕ)
    (hw : ∀ i (τ : Matrix (Rg i × O.D) (Rg i × O.D) ℂ), τ.PosSemidef → w i τ = cntMass (n i) τ)
    {σ : Matrix (reg P Rg d × O.D) (reg P Rg d × O.D) ℂ} (hσ : σ.PosSemidef) :
    O.totalWeight .instruments w (serialPrefix Rg d P le_rfl) σ =
      cntMass (fun a ↦ ∑ j, n (d j) (a.1 j, a.2)) σ := by
  rw [totalWeight_serialPrefix]
  let N : Fin P → reg P Rg d × O.D → ℕ := fun j a ↦ n (d j) (a.1 j, a.2)
  refine Eq.trans ?_ ((cntMass_finset_sum Finset.univ hσ N).symm.trans
    (cntMass_congr (fun a ↦ Finset.sum_apply a _ _) σ))
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let f : reg P Rg d × O.D → reg P Rg d × O.D :=
    fun a ↦ (prefixPerm d (fun i ↦ G i a.2) j.val j.isLt.le a.1, a.2)
  have hf : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    obtain rfl : u = v := congrArg Prod.snd e
    exact Prod.ext ((prefixPerm d (fun i ↦ G i u) j.val j.isLt.le).injective (congrArg Prod.fst e)) rfl
  have hs := runsAs_serialPrefix_ctrl G hO d j.val j.isLt.le
  unfold RunsAs at hs
  rw [hw _ _ (posSemidef_callInput _ ((O.run₂ .instruments _).posSemidef_branch_apply () hσ)),
    cntMass_callInput, hs, cntMass_conj_basis hf]
  apply cntMass_congr
  intro a
  change n (d j) (prefixPerm d (fun i ↦ G i a.2) j.val j.isLt.le a.1 j, a.2) = _
  rw [prefixPerm_apply, ite_eq_right (lt_irrefl _)]

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
