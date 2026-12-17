module

public import Proof.Qrpm.Multi.Compile
public import Proof.Qrpm.Parallel.Pairing

@[expose] public section

/-!
# The tagged lane-major layer and the six synchronized sublayers

For one direct layer `d` of width `P` of a multi-user parallel adversary, compare

1. the tagged lane-major tree `compiledMacro (simCompiler π) d E ℓ`: the serialized layer of
   `Multi.serial`, each scalar call compiled into the six-call simulation, run in the tagged game
   against the direct sponge steps of `runtimeR m₀` or `runtime1R L m₀` with **any** vector of
   signers, and
2. the layer-major block `Schedule.layerBlock S M π d E ℓ`: six synchronized mixed sublayers
   (`K, K', H | XOR | H, K', K` forward, `H, K', K | XOR | K, K', H` inverse, `π` or `π⁻¹`
   between `K` and `K'`), run against the grouped runtimes `mixR` / `mix1R`.

They have the same subinstrument (`run₂_simMacro_runtimeR`, `run₂_simMacro_runtime1R`), for
every remainder `E` and relabelling `ℓ`, hence the same framed post-state from every input. The
signers are never called inside a layer: the tagged layer makes no signing request
(`simMacro_charge_of_direct`) and exactly `6 P` sponge calls (`simMacro_charge_direct`), the block
at most six quantum sublayers. On the template the tagged layer is, for every vector of signers,
the scalar layer (`template_simMacro`), so every block satisfying the scalar `Round.Grouping` is
paired with the tagged layer (`grouping_tpairs`), in particular `layerBlock` itself
(`layerBlock_tpairs`).
-/

open IPFunctor

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
open Stopped (Answer)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel.Qrpm.Round (mixR mix1R mixSpec Pairs Grouping Blocks)
open leanSphincs.QuantumGame.Parallel.Qrpm.Schedule (layerBlock layerBlock_grouping)
open leanSphincs.QuantumGame.Parallel (reg)

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {n P : ℕ}

/-- **The tagged lane-major layer**: the `P` serialized calls of a direct layer, each compiled into
the six-call simulation of `π`. -/
noncomputable abbrev simMacro (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    QComp (taggedSpec n (spongeIn X Z)) A (QReg.of (reg P (rpmReg (X × Z)) d × E)) Unit :=
  compiledMacro (simCompiler π) d E ℓ

section charge

variable (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
  (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E)

/-- Six sponge calls per lane. -/
theorem simMacro_charge_direct :
    IFreeM.IsChargeBound (simMacro (n := n) π d E ℓ) (charge direct) (6 * P) :=
  compiledMacro_charge_direct _ d E ℓ

/-- **The signers are unchanged**: no total or per-user signing request inside a layer. -/
theorem simMacro_charge_of_direct (cost : TaggedPort n SpongePort → ℕ)
    (hc : ∀ b, cost (.direct b) = 0) :
    IFreeM.IsChargeBound (simMacro (n := n) π d E ℓ) (charge cost) 0 :=
  compiledMacro_charge_of_direct _ cost hc d E ℓ

end charge

/-! ## The same subinstrument -/

section runtimes

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [Nonempty X]
  [Nonempty Z]

/-- **Runtime 2.** The tagged lane-major layer against the direct steps of `runtimeR m₀`, with any
vector of signers, and the layer-major block against `mixR` have the same subinstrument. -/
theorem run₂_simMacro_runtimeR (m₀ : Finset S × M) (sgn : Fin n → Req → Resp)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    (runtimeOf (StaticWave.Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) sgn).run₂ .instruments
        (simMacro π d E ℓ) =
      (mixR X Z P m₀).run₂ .instruments (layerBlock S M π d E ℓ) :=
  (run₂_compiledMacro (simCompiler π) _ sgn (fun _ ↦ none) d E ℓ).trans
    (Parallel.Qrpm.Macro.run₂_compiledMacro_runtimeR m₀ (fun _ ↦ none) π d E ℓ)

/-- **Runtime 1.** The same against `runtime1R L m₀` and `mix1R`, at every hardwired table. -/
theorem run₂_simMacro_runtime1R (L : Hw X Z) (m₀ : Finset S × M) (sgn : Fin n → Req → Resp)
    (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    (runtimeOf (StaticWave.Cut.directOf id (runtime1R X Z L m₀)) sgn).run₂ .instruments
        (simMacro π d E ℓ) =
      (mix1R X Z P L m₀).run₂ .instruments (layerBlock S M π d E ℓ) :=
  (run₂_compiledMacro (simCompiler π) _ sgn (fun _ ↦ none) d E ℓ).trans
    (Parallel.Qrpm.Macro.run₂_compiledMacro_runtime1R L m₀ (fun _ ↦ none) π d E ℓ)

/-- The framed post-state of the tagged layer is that of the scalar compiled layer
(`Cut.flow`), and of the layer-major block. -/
theorem flow_simMacro (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool) (E : QReg)
    {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E)
    (ρ : SubState (A × QReg.of (HwReg X Z (Finset S × M)))) :
    StaticWave.Cut.flow id (runtimeR m₀)
        (StaticWave.Cut.compiledMacro id (simCompiler π) d E ℓ) ρ () =
      ((mixR X Z P m₀).run₂ .instruments (layerBlock S M π d E ℓ)).post ρ () :=
  congrArg (fun V ↦ DSubInstrument.post V ρ ())
    (Parallel.Qrpm.Macro.run₂_compiledMacro_runtimeR m₀ (fun _ ↦ none) π d E ℓ)

end runtimes

/-! ## The template -/

section template

variable {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop}

/-- A signer that answers `none` without a call; it only names the scalar side of an equation. -/
def noAnswer : Answer (tmplSpec X Z S D M good) := fun _ _ ↦ QuantumComp₂.pure none

/-- **On the template the tagged layer is the scalar layer**, for every vector of signers and
every scalar signer. -/
theorem template_simMacro (sgs : Fin n → Answer (tmplSpec X Z S D M good))
    (sg : Answer (tmplSpec X Z S D M good)) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool)
    (E : QReg) {A : QReg} (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    Keyed.template id sgs (simMacro π d E ℓ) =
      Stopped.template id sg ((simCompiler π).translate (Parallel.callMacro d E ℓ)) :=
  template_compiledMacro id (simCompiler π) sgs sg d E ℓ

variable [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z]

/-- **Every grouping block is paired with the tagged lane-major layer**, at all hidden values and
every vector of signers. -/
theorem grouping_tpairs {π : Equiv.Perm (X × Z)} {m₀ : Finset S × M} {blk : Blocks X Z S M P}
    (hg : Grouping D good π m₀ blk) (v : (s : S) → D s)
    (sgs : Fin n → Answer (tmplSpec X Z S D M good)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    Pairs P m₀ (blk d E ℓ) (realizeT v (Keyed.template id sgs (simMacro π d E ℓ))) := by
  rw [template_simMacro sgs noAnswer π d E ℓ]
  exact hg.pairs v noAnswer d E ℓ

/-- The six synchronized sublayers are paired with the tagged lane-major layer. -/
theorem layerBlock_tpairs (π : Equiv.Perm (X × Z)) (m₀ : Finset S × M) (v : (s : S) → D s)
    (sgs : Fin n → Answer (tmplSpec X Z S D M good)) (d : Fin P → Bool) (E : QReg) {A : QReg}
    (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) :
    Pairs P m₀ (layerBlock S M π d E ℓ) (realizeT v (Keyed.template id sgs (simMacro π d E ℓ))) :=
  grouping_tpairs (layerBlock_grouping (D := D) (good := good) π m₀) v sgs d E ℓ

end template

end leanSphincs.QuantumGame.Multi.Qrpm

end
