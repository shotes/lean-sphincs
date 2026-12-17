module

public import Proof.Quantum.Parallel.Batch
public import Proof.Quantum.Hybrid.Graded

@[expose] public section

/-!
# The grouped runtimes and their classical labels

The grouped signature `roundSpec X Z S M' P` adds one quantum port to the signature of runtime 2
with record ports (`recHwSpec`): a batch of `P` simultaneous `h` queries, with register the address
tuple and the response tuple (`batchSpec`), one unitary Kraus operator and result `Unit`. The
old ports are kept unchanged; no new `SpongePort` is introduced.

* **The grouped runtimes** (`roundR`, `round1R`): `runtimeR` and `runtime1R`, on the same register
  and initial state, extended by the batched `h` port of runtime 2 (`batchKraus2`, the read
  `readH2`) and of runtime 1 (`batchKraus1`, the read `readH1` of the view over `L`). The two batch
  operators differ.
* **The labels** (`roundLabMap`, `roundHidSet`, `roundCls`): the hardwired cells of the register,
  moved along `hwLabMap` on the old ports and kept by the batch (`hwLab_roundKraus2`,
  `hwLab_roundKraus1`, from `hwPort_ne_zero_snd`); the classical difference sets are
  `readHidSet` on the old ports and empty on the batch, which is a quantum port
  (`roundKraus_eq_of_not_mem_roundHidSet`). The classical mass of these labels is the read mass
  extended by `0` (`clsMass_roundHidSet`).
-/

open Matrix
open scoped Kronecker ENNReal

namespace Quantum.Parallel

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

variable (X Z) in
/-- **The batch port**: one simultaneous call of `h` on `P` lanes, with the address tuple and the
response tuple as its register. -/
@[reducible]
def batchSpec (P : ℕ) : QuantumOracleSpec.{0, 0} where
  Port := Unit
  In _ := QReg.of ((Fin P → Z) × (Fin P → X))
  Out _ := QReg.of ((Fin P → Z) × (Fin P → X))
  Result _ := Unit

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']

variable (X Z S M') in
/-- **The grouped signature**: runtime 2's ports with record ports, then the batch port. -/
@[reducible]
def roundSpec (P : ℕ) : QuantumOracleSpec.{0, 0} :=
  (recHwSpec X Z S M').sum (batchSpec X Z P)

section reads

variable [AddCommGroup X] {M : Type}

/-- The read of the `h` port of runtime 2: the hardwired value, else the database. -/
def readH2 : HwReg X Z M → Z → X :=
  fun s z ↦ (s.2.1.1 z).getD (s.1.1.lookup z)

/-- The read of the `h` port of runtime 1: the view over `L`, else the database. -/
def readH1 (L : Hw X Z) : HwReg X Z M → Z → X :=
  fun s z ↦ ((hwView s.2.1 L).1 z).getD (s.1.1.lookup z)

end reads

variable [AddCommGroup X] [AddCommGroup Z]

section kraus

variable {M : Type} [Fintype M] [DecidableEq M]

/-- A unitary as the step of a port with result `Unit`. -/
noncomputable def unitaryStep {B : Type} [Fintype B] [DecidableEq B]
    {U : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (hU : U ∈ unitaryGroup (B × HwReg X Z M) ℂ) :
    SubInstrument (B × HwReg X Z M) (B × HwReg X Z M) Unit :=
  SubInstrument.ofIsometry U (by
    have h := mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose] at h)

theorem unitaryStep_branch {B : Type} [Fintype B] [DecidableEq B]
    {U : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (hU : U ∈ unitaryGroup (B × HwReg X Z M) ℂ) (r : Unit) :
    (unitaryStep hU).branch r = MatrixMap.conj U :=
  rfl

variable (X Z M) in
/-- The batched `h` operator of runtime 2. -/
noncomputable def batchKraus2 (P : ℕ) : ∀ j : (batchSpec X Z P).Port, (batchSpec X Z P).Result j →
    Matrix ((batchSpec X Z P).Out j × QReg.of (HwReg X Z M))
      ((batchSpec X Z P).In j × QReg.of (HwReg X Z M)) ℂ :=
  fun _ _ ↦ hwPort (batchRead (readH2 (X := X) (Z := Z) (M := M)) P)

variable (X Z M) in
/-- The batched `h` operator of runtime 1. -/
noncomputable def batchKraus1 (L : Hw X Z) (P : ℕ) :
    ∀ j : (batchSpec X Z P).Port, (batchSpec X Z P).Result j →
      Matrix ((batchSpec X Z P).Out j × QReg.of (HwReg X Z M))
        ((batchSpec X Z P).In j × QReg.of (HwReg X Z M)) ℂ :=
  fun _ _ ↦ hwPort (batchRead (readH1 (X := X) (Z := Z) (M := M) L) P)

variable (X Z M) in
/-- The batched `h` step of runtime 2. -/
noncomputable def batchStep2 (P : ℕ) : ∀ j : (batchSpec X Z P).Port,
    SubInstrument ((batchSpec X Z P).In j × QReg.of (HwReg X Z M))
      ((batchSpec X Z P).Out j × QReg.of (HwReg X Z M)) ((batchSpec X Z P).Result j) :=
  fun _ ↦ unitaryStep (hwPort_mem_unitaryGroup (batchRead (readH2 (X := X) (Z := Z) (M := M)) P))

variable (X Z M) in
/-- The batched `h` step of runtime 1. -/
noncomputable def batchStep1 (L : Hw X Z) (P : ℕ) : ∀ j : (batchSpec X Z P).Port,
    SubInstrument ((batchSpec X Z P).In j × QReg.of (HwReg X Z M))
      ((batchSpec X Z P).Out j × QReg.of (HwReg X Z M)) ((batchSpec X Z P).Result j) :=
  fun _ ↦ unitaryStep
    (hwPort_mem_unitaryGroup (batchRead (readH1 (X := X) (Z := Z) (M := M) L) P))

theorem batchStep2_branch (P : ℕ) (j : Unit) (r : Unit) :
    (batchStep2 X Z M P j).branch r = MatrixMap.conj (batchKraus2 X Z M P j r) :=
  rfl

theorem batchStep1_branch (L : Hw X Z) (P : ℕ) (j : Unit) (r : Unit) :
    (batchStep1 X Z M L P j).branch r = MatrixMap.conj (batchKraus1 X Z M L P j r) :=
  rfl

end kraus

variable [Nonempty X] [Nonempty Z]

variable (X Z) in
/-- **The grouped runtime 2**: `runtimeR` with the batched `h` port. -/
@[reducible]
noncomputable def roundR (P : ℕ) (m₀ : Finset S × M') : QuantumRuntime (roundSpec X Z S M' P) :=
  (runtimeR (X := X) (Z := Z) m₀).extend (t := batchSpec X Z P)
    (batchStep2 X Z (Finset S × M') P)

variable (X Z) in
/-- **The grouped runtime 1**: `runtime1R` with the batched `h` port of the view over `L`. -/
@[reducible]
noncomputable def round1R (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M') :
    QuantumRuntime (roundSpec X Z S M' P) :=
  (runtime1R X Z L m₀).extend (t := batchSpec X Z P) (batchStep1 X Z (Finset S × M') L P)

variable (X Z S M') in
/-- The Kraus operators of the grouped runtime 2. -/
noncomputable abbrev roundKraus2 (P : ℕ) (m₀ : Finset S × M') :
    ∀ i : (roundSpec X Z S M' P).Port, (roundSpec X Z S M' P).Result i →
      Matrix ((roundSpec X Z S M' P).Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((roundSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := batchSpec X Z P)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus2 X Z m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (batchKraus2 X Z (Finset S × M') P)

variable (X Z S M') in
/-- The Kraus operators of the grouped runtime 1. -/
noncomputable abbrev roundKraus1 (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i : (roundSpec X Z S M' P).Port, (roundSpec X Z S M' P).Result i →
      Matrix ((roundSpec X Z S M' P).Out i × QReg.of (HwReg X Z (Finset S × M')))
        ((roundSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ :=
  sumKraus (s := recHwSpec X Z S M') (t := batchSpec X Z P)
    (sumKraus (s := hwSpec X Z (Finset S × M')) (t := recSpec S M') (kraus1 X Z L m₀)
      fun T m ↦ recKraus (X := X) (Z := Z) T m)
    (batchKraus1 X Z (Finset S × M') L P)

theorem roundR_branch (P : ℕ) (m₀ : Finset S × M') :
    ∀ i r, ((roundR X Z P m₀).step i).branch r = MatrixMap.conj (roundKraus2 X Z S M' P m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime2 X Z m₀) recStep (runtime2_branch m₀)
      fun T r ↦ recStep_branch T r)
    (batchStep2_branch P)

theorem round1R_branch (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M') :
    ∀ i r, ((round1R X Z P L m₀).step i).branch r =
      MatrixMap.conj (roundKraus1 X Z S M' P L m₀ i r) :=
  extend_branch_eq_conj _ _
    (extend_branch_eq_conj (t := recSpec S M') (runtime1 X Z L m₀) recStep (runtime1_branch L m₀)
      fun T r ↦ recStep_branch T r)
    (batchStep1_branch L P)

/-! ## The labels -/

variable (X Z S M') in
/-- The classical ports of the grouped runtime: those of `extCls`; the batch is quantum. -/
def roundCls (P : ℕ) : (roundSpec X Z S M' P).Port → Bool
  | .inl i => extCls X Z (Finset S × M') (recSpec S M') i
  | .inr _ => false

variable (S M') in
/-- The label map: `hwLabMap` on the old ports; the batch keeps the hardwired cells. -/
def roundLabMap (P : ℕ) :
    ∀ i : (roundSpec X Z S M' P).Port, (roundSpec X Z S M' P).Result i → Hw X Z → Hw X Z
  | .inl i, r => hwLabMap i r
  | .inr _, _ => id

variable (S M') in
/-- The classical difference sets: `readHidSet` on the old ports, empty on the batch. -/
def roundHidSet (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) : (roundSpec X Z S M' P).Port → Set (Hw X Z)
  | .inl i => readHidSet Hh Hk Hk' i
  | .inr _ => ∅

theorem hwLab_roundKraus2 (P : ℕ) (m₀ : Finset S × M') (i : (roundSpec X Z S M' P).Port)
    (r : (roundSpec X Z S M' P).Result i) (o : (roundSpec X Z S M' P).Out i)
    (d' : HwReg X Z (Finset S × M')) (j : (roundSpec X Z S M' P).In i)
    (d : HwReg X Z (Finset S × M')) (h : roundKraus2 X Z S M' P m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = roundLabMap S M' P i r (hwLab d) := by
  rcases i with i | u
  · exact hwLab_sumKraus2 m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

theorem hwLab_roundKraus1 (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M')
    (i : (roundSpec X Z S M' P).Port) (r : (roundSpec X Z S M' P).Result i)
    (o : (roundSpec X Z S M' P).Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (roundSpec X Z S M' P).In i) (d : HwReg X Z (Finset S × M'))
    (h : roundKraus1 X Z S M' P L m₀ i r (o, d') (j, d) ≠ 0) :
    hwLab d' = roundLabMap S M' P i r (hwLab d) := by
  rcases i with i | u
  · exact hwLab_sumKraus1 L m₀ i r o d' j d h
  · exact congrArg Prod.fst (hwPort_ne_zero_snd _ h)

/-- At a classical port, the grouped runtimes agree outside the difference sets. -/
theorem roundKraus_eq_of_not_mem_roundHidSet {Hh : Set Z} {Hk Hk' : Set X} (P : ℕ) (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (roundSpec X Z S M' P).Port)
    (hi : roundCls X Z S M' P i = true) (r : (roundSpec X Z S M' P).Result i)
    (o : (roundSpec X Z S M' P).Out i) (d' : HwReg X Z (Finset S × M'))
    (j : (roundSpec X Z S M' P).In i) (d : HwReg X Z (Finset S × M'))
    (hd : hwLab d ∉ roundHidSet S M' P Hh Hk Hk' i) :
    roundKraus2 X Z S M' P m₀ i r (o, d') (j, d) =
      roundKraus1 X Z S M' P L m₀ i r (o, d') (j, d) := by
  rcases i with i | u
  · exact sumKraus_eq_of_not_mem_readHidSet L m₀ hL i hi r o d' j d hd
  · exact absurd hi (by simp [roundCls])

/-- The read mass, extended by `0` on the batch. -/
noncomputable def roundReadMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (t := batchSpec X Z P) (D := QReg.of (HwReg X Z (Finset S × M')))
    (readMass (S := S) (M' := M') Hh Hk Hk') fun _ _ ↦ 0

/-- **The classical mass of the grouped labels** is the read mass, extended by `0` on the
batch. -/
theorem clsMass_roundHidSet (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    clsMass (D := QReg.of (HwReg X Z (Finset S × M'))) (roundCls X Z S M' P) hwLab
      (roundHidSet S M' P Hh Hk Hk') = roundReadMass (S := S) (M' := M') P Hh Hk Hk' := by
  funext i σ
  rcases i with i | u
  · exact congrFun (congrFun (clsMass_readHidSet (S := S) (M' := M') Hh Hk Hk') i) σ
  · simp [clsMass, roundCls, roundReadMass, sumWeight]

end Quantum.Parallel

end
