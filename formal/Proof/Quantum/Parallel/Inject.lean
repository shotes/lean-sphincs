module

public import Proof.Quantum.Compile.Basic

@[expose] public section

/-!
# One call through a basis injection

A block on a register `C` that embeds `C` into the register of a port `j` by the basis
injection `ι` (`injGate`: the isometry `|c⟩ ↦ |ι c⟩`), calls port `j` on the whole register and
reads the image back by the adjoint (`injBack`: a contraction, no measurement and no discarded
register). If the call preserves the image of `ι` and agrees there with the permutation `σ` of `C`
(`∀ c, ι (σ c) = act j (ι c)`), the block implements `σ` exactly, on arbitrary inputs entangled
with any frame (`run₂_injBlock`). It makes one direct call (`injBlock_cost`).

A bijection is the case of a relabelling with no lost weight; a proper injection embeds a smaller
register, for example a classically selected summand of every slot of a coherent choice.
-/

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum
open scoped Matrix

variable {J : Type} {R : J → QReg}

/-- The isometry `|c⟩ ↦ |ι c⟩` of a basis injection. -/
noncomputable def injGate {C T : Type} [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]
    (ι : C → T) (hι : Function.Injective ι) : SubInstrument C T Unit :=
  SubInstrument.ofIsometry (basisMatrix ι) (conjTranspose_basisMatrix_mul_self hι)

/-- The adjoint of `injGate ι`: it reads the image of `ι` back and loses exactly the weight
outside that image. -/
noncomputable def injBack {C T : Type} [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T]
    (ι : C → T) (hι : Function.Injective ι) : SubInstrument T C Unit :=
  SubInstrument.ofMap (MatrixMap.conj (basisMatrix ι)ᴴ) (MatrixMap.isCP_conj _)
    (MatrixMap.isTNI_conj (Matrix.posSemidef_one_sub_conjTranspose_mul_self (by
      rw [Matrix.conjTranspose_conjTranspose, conjTranspose_basisMatrix_mul_self hι])))

/-- Embedding, permuting the image compatibly, and reading back is the permutation of the
source. -/
theorem injGate_bind_relabel_bind_injBack {C T : Type} [Fintype C] [DecidableEq C] [Fintype T]
    [DecidableEq T] {ι : C → T} (hι : Function.Injective ι) {π : Equiv.Perm T}
    {σ : Equiv.Perm C} (hσ : ∀ c, ι (σ c) = π (ι c)) :
    ((injGate ι hι).bind fun _ ↦ (SubInstrument.relabel π).bind fun _ ↦ injBack ι hι) =
      SubInstrument.relabel σ :=
  DSubInstrument.ext <| funext fun u ↦ by
    cases u
    have e : (⇑π ∘ ι) = ι ∘ ⇑σ := funext fun c ↦ (hσ c).symm
    rw [DSubInstrument.branch_bind_unit, DSubInstrument.branch_bind_unit, injGate,
      SubInstrument.branch_ofIsometry_apply, SubInstrument.branch_relabel, injBack,
      SubInstrument.branch_ofMap, SubInstrument.branch_relabel, ← MatrixMap.conj_mul,
      ← MatrixMap.conj_mul, Matrix.mul_assoc, ← basisMatrix_comp, e, basisMatrix_comp,
      ← Matrix.mul_assoc, conjTranspose_basisMatrix_mul_self hι, Matrix.one_mul]

variable {C : QReg}

/-- Embed `C` into the register of port `j` by `ι`, call port `j`, and read back. -/
noncomputable def injBlock (j : J) (ι : C → R j) (hι : Function.Injective ι) : Block R C :=
  (QComp.act (B := R j) (injGate ι hι)).bind fun _ ↦
    (callBlock j).bind fun _ ↦ QComp.act (injBack ι hι)

/-- The block makes one direct call. -/
theorem injBlock_cost (j : J) (ι : C → R j) (hι : Function.Injective ι) :
    QuantumComp.IsTotalQueryBound (injBlock j ι hι) 1 :=
  ⟨Nat.zero_le _, fun _ ↦ ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _,
    fun _ ↦ trivial⟩⟩⟩⟩

/-- **Exact embedding.** Against `unitaryOracle act`, the block is the permutation `σ` framed by
the runtime register, whenever the call agrees with `σ` on the image of `ι`. -/
theorem run₂_injBlock (act : Action R) (j : J) {ι : C → R j} (hι : Function.Injective ι)
    {σ : Equiv.Perm C} (hσ : ∀ c, ι (σ c) = act j (ι c)) :
    (unitaryOracle act).run₂ .instruments (injBlock j ι hι) =
      (SubInstrument.relabel σ).frame Unit := by
  rw [injBlock, QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_bind, run₂_callBlock,
    QuantumRuntime.run₂_act, ← injGate_bind_relabel_bind_injBack hι hσ]
  simp only [SubInstrument.bind_pure, SubInstrument.frame_bind]
  rfl

end leanSphincs.QuantumGame.Parallel
