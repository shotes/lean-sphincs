module

public import Proof.Qrpm.Parallel.Schedule
public import Proof.Qrpm.Parallel.MacroBridge

@[expose] public section

/-!
# The layer-major block and the exact scalar tree have the same framed Kraus map

For one parallel permutation layer `d`, compare

1. the exact lane-major scalar tree: the serialized layer `Parallel.callMacro d E ℓ` compiled by the
   six-call simulator `simCompiler π`, run against the direct sponge steps of `runtimeR m₀` or of
   `runtime1R L m₀` (`Cut.directOf id`), and
2. the layer-major block `Schedule.layerBlock S M' π d E ℓ`: six synchronized mixed sublayers,
   run against the grouped runtimes `mixR` / `mix1R`.

**They have the same subinstrument** (`run₂_compiledMacro_runtimeR`,
`run₂_compiledMacro_runtime1R`), for every remainder `E` and relabelling `ℓ`, hence the same framed
post-state from every input, including coherences between lanes and with the remainder. The proof
works in the basis where every database cell is decompressed (`conjReg` by `compressReg`): both
runtimes become table oracles of the **same** reads of the shared databases and hardwired cells
(`read2`, `read1 L`), so both programs run as the controlled basis map of the pointwise action
`act P (rpmAct φ_t) d` (`MacroLane.runsAs_layer_ctrl`, `Schedule.runsAs_layerCore`), and conjugating
back gives equal subinstruments. Nothing is measured and no database is copied.
-/

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Parallel IPFunctor Round Schedule
open leanSphincs.QuantumGame (frameBlock run₂_frameBlock)
open leanSphincs.QuantumGame.Qrpm.Core (simBlock simCompiler)
open leanSphincs.QuantumGame.Parallel (serialPrefix compiler callMacro)
open leanSphincs.QuantumGame.StaticWave (Cut.directOf)

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {P : ℕ}

/-! ## Decompressed hardwired ports -/

section port

variable {M : Type} [Fintype M] [DecidableEq M] {A Y : Type} [Fintype A] [DecidableEq A]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- **A hardwired port in the decompressed basis** is the table oracle of its read. -/
theorem conj_hwPort (r : HwReg X Z M → A → Y) :
    MatrixMap.conj ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) ∘ₗ
        MatrixMap.conj (hwPort r) ∘ₗ
          MatrixMap.conj ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) =
      MatrixMap.conj (basisMatrix (tableOracleEquiv r)) := by
  rw [← MatrixMap.conj_mul, ← MatrixMap.conj_mul, hwPort]
  have hCC := Quantum.Parallel.one_kronecker_compressReg_mul_self (X := X) (Z := Z) (M := M)
    (A := A) (Y := Y)
  congr 1
  simp only [← Matrix.mul_assoc, hCC, Matrix.one_mul]
  rw [Matrix.mul_assoc, hCC, Matrix.mul_one]
  rfl

end port

/-! ## The generic comparison -/

section generic

variable (Rt : QuantumRuntime (recHwSpec X Z S M')) (C : Matrix Rt.D Rt.D ℂ) (hC : C * C = 1)
  (hCh : Cᴴ = C)
  (step' : ∀ c : (layerSpec X Z P).Port,
    SubInstrument ((layerSpec X Z P).In c × Rt.D) ((layerSpec X Z P).Out c × Rt.D) Unit)
  (rd : (i : SpongePort) → Rt.D → Addr X Z i → Round.Resp X Z i)
  (hh : ((conjReg (Cut.directOf id Rt) C hC hCh).step .h).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (rdH rd))))
  (hk : ((conjReg (Cut.directOf id Rt) C hC hCh).step .k).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK rd))))
  (hk' : ((conjReg (Cut.directOf id Rt) C hC hCh).step .k').branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK' rd))))
  (hL : ∀ c, ((conjReg (Rt.extend step') C hC hCh).step (.inr c)).branch () =
    MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead rd c))))

/-- The decompressed sponge ports of the direct steps of `Rt`. -/
def tablesOf : Tables (conjReg (Cut.directOf id Rt) C hC hCh) where
  h := rdH rd
  k := rdK rd
  k' := rdK' rd
  step_h := hh
  step_k := hk
  step_k' := hk'

include hh hk hk' hL in
/-- **The serialized compiled layer and the layer-major block have the same subinstrument** on the
layer register. -/
theorem run₂_serialPrefix_eq_layerCore (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) :
    ((simCompiler π).oracle (Cut.directOf id Rt)).run₂ .instruments
        (serialPrefix (rpmReg (X × Z)) d P le_rfl) =
      (Rt.extend step').run₂ .instruments (layerCore S M' π d) := by
  have hO : ∀ i, ((conjReg ((simCompiler π).oracle (Cut.directOf id Rt)) C hC hCh).step i).branch
      () = MatrixMap.conj (basisMatrix fun q : rpmReg (X × Z) i × Rt.D ↦
        (rpmAct (phiOf rd π q.2) i q.1, q.2)) := fun i ↦
    (branch_run₂_conjReg (Cut.directOf id Rt) C hC hCh (simBlock π i) ()).symm.trans
      (runsAs_simBlock (tablesOf Rt C hC hCh rd hh hk hk') π i)
  have h1 := branch_run₂_of_runsAs_conjReg ((simCompiler π).oracle (Cut.directOf id Rt)) C hC hCh
    (runsAs_layer_ctrl (O := conjReg ((simCompiler π).oracle (Cut.directOf id Rt)) C hC hCh)
      (Rg := rpmReg (X × Z)) (fun (i : Bool) (q : Rt.D) ↦ rpmAct (phiOf rd π q) i) hO d)
  have h2 := branch_run₂_of_runsAs_conjReg (Rt.extend step') C hC hCh
    (runsAs_layerCore (S := S) (M' := M') (conjReg (Rt.extend step') C hC hCh) rd hL π d)
  refine DSubInstrument.ext (funext fun r ↦ ?_)
  cases r
  exact h1.trans h2.symm

include hh hk hk' hL in
/-- **Framed Kraus maps agree.** For every remainder `E` and relabelling `ℓ`, the exact scalar tree
of the layer `d` run against the direct sponge steps of `Rt` and the layer-major block run against
`Rt` with the sublayer port are the same subinstrument. -/
theorem run₂_compiledMacro_eq (sgn : Req → Resp) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool)
    (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    (runtimeOf (Cut.directOf id Rt) sgn).run₂ .instruments
        ((simCompiler π).translate (callMacro d E ℓ)) =
      (Rt.extend step').run₂ .instruments (layerBlock S M' π d E ℓ) := by
  rw [run₂_translate_callMacro, layerBlock, run₂_frameBlock,
    ← run₂_serialPrefix_eq_layerCore Rt C hC hCh step' rd hh hk hk' hL π d]
  rfl

end generic

/-! ## Runtime 2 and runtime 1 -/

section runtimes

variable [Nonempty X] [Nonempty Z]

/-- Decidable equality of a sublayer register beside the hardwired register. -/
local instance instDecidableEqLaneHw (c : Fin P → SpongePort) (M : Type) [Fintype M]
    [DecidableEq M] : DecidableEq (Lane X Z c × HwReg X Z M) :=
  instDecidableEqProd

theorem conjReg_runtimeR_step_h (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .h).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdH (read2 (X := X) (Z := Z)
        (M := Finset S × M'))))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_runtimeR_step_k (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .k).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK (read2 (X := X) (Z := Z)
        (M := Finset S × M'))))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_runtimeR_step_k' (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .k').branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK' (read2 (X := X) (Z := Z)
        (M := Finset S × M'))))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_mixR_step_layer (m₀ : Finset S × M') (c : Fin P → SpongePort) :
    ((conjReg (mixR X Z P m₀) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step (.inr c)).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead (read2 (X := X) (Z := Z)
        (M := Finset S × M')) c))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_runtime1R_step_h (L : Hw X Z) (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtime1R X Z L m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .h).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdH (read1 (X := X) (Z := Z)
        (M := Finset S × M') L)))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_runtime1R_step_k (L : Hw X Z) (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtime1R X Z L m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .k).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK (read1 (X := X) (Z := Z)
        (M := Finset S × M') L)))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_runtime1R_step_k' (L : Hw X Z) (m₀ : Finset S × M') :
    ((conjReg (Cut.directOf id (runtime1R X Z L m₀)) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step .k').branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK' (read1 (X := X) (Z := Z)
        (M := Finset S × M') L)))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

theorem conjReg_mix1R_step_layer (L : Hw X Z) (m₀ : Finset S × M') (c : Fin P → SpongePort) :
    ((conjReg (mix1R X Z P L m₀) (compressReg X Z (Finset S × M'))
      compressReg_mul_self conjTranspose_compressReg).step (.inr c)).branch () =
      MatrixMap.conj (basisMatrix (tableOracleEquiv (layerRead (read1 (X := X) (Z := Z)
        (M := Finset S × M') L) c))) := by
  refine (conjReg_branch _ _ _ _ _ _).trans ?_
  exact conj_hwPort _

/-- **Runtime 2.** The exact scalar tree against the direct steps of `runtimeR m₀` and the
layer-major block against `mixR` have the same subinstrument. -/
theorem run₂_compiledMacro_runtimeR (m₀ : Finset S × M') (sgn : Req → Resp)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    (runtimeOf (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) sgn).run₂ .instruments
        ((simCompiler π).translate (callMacro d E ℓ)) =
      (mixR X Z P m₀).run₂ .instruments (layerBlock S M' π d E ℓ) :=
  run₂_compiledMacro_eq (runtimeR m₀) _ compressReg_mul_self conjTranspose_compressReg _ _
    (conjReg_runtimeR_step_h m₀) (conjReg_runtimeR_step_k m₀) (conjReg_runtimeR_step_k' m₀)
    (conjReg_mixR_step_layer m₀) sgn π d E ℓ

/-- **Runtime 1.** The exact scalar tree against the direct steps of `runtime1R L m₀` and the
layer-major block against `mix1R` have the same subinstrument. -/
theorem run₂_compiledMacro_runtime1R (L : Hw X Z) (m₀ : Finset S × M') (sgn : Req → Resp)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    (runtimeOf (Cut.directOf id (runtime1R X Z L m₀)) sgn).run₂ .instruments
        ((simCompiler π).translate (callMacro d E ℓ)) =
      (mix1R X Z P L m₀).run₂ .instruments (layerBlock S M' π d E ℓ) :=
  run₂_compiledMacro_eq (runtime1R X Z L m₀) _ compressReg_mul_self conjTranspose_compressReg _ _
    (conjReg_runtime1R_step_h L m₀) (conjReg_runtime1R_step_k L m₀)
    (conjReg_runtime1R_step_k' L m₀) (conjReg_mix1R_step_layer L m₀) sgn π d E ℓ

end runtimes

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro

end
