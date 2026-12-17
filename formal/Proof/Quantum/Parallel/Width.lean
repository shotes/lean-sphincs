module

public import Proof.Quantum.Compat.Game
public import Proof.Quantum.Parallel.Route
public import Proof.Quantum.Width.Block

@[expose] public section

/-!
# One routed layer

`isoBlock` embeds a source register isometrically into the register of one target port next to a
workspace, makes exactly one call of that port, permutes the workspace locally and undoes the
embedding. If the embedding intertwines `σ` with the call and the workspace permutation, the block
implements `σ` exactly on arbitrary entangled inputs (`run₂_isoBlock`).

`laneBlock` is the case of a layer: the target port is a whole port vector of the parallel game,
and every lane of the source layer is routed separately (`Route.embedPi`), either into its own
wire of the single target call or, with the wire holding a dummy fixed by the port, into its own
workspace slot where it is answered locally. One source layer costs one target layer
(`laneBlock_cost`), whatever the pattern of active lanes, including superpositions of patterns and
repeated inputs, and including the empty layer.
-/

namespace leanSphincs.QuantumGame.Parallel.Width

open _root_.Quantum IPFunctor
open scoped Matrix

section iso

variable {J : Type} {R : J → QReg} {C W : QReg}

/-- Route `C` isometrically through one call of port `i`; the workspace `W` is permuted by `g`. -/
noncomputable def isoBlock (i : J) (V : Matrix (R i × W) C ℂ) (hV : Vᴴ * V = 1)
    (g : Equiv.Perm W) : Block R C :=
  (QComp.act (B := QReg.of (R i × W)) (Route.prepare V hV)).bind fun _ ↦
    (QuantumComp₂.query (A := QReg.of (R i × W)) i W (Equiv.refl _)).bind fun _ ↦
      (QComp.act (B := QReg.of (R i × W))
        (SubInstrument.relabel ((Equiv.refl (R i)).prodCongr g))).bind fun _ ↦
          QComp.act (Route.unprepare V hV)

/-- The block makes one call. -/
theorem isoBlock_cost (i : J) (V : Matrix (R i × W) C ℂ) (hV : Vᴴ * V = 1)
    (g : Equiv.Perm W) : QuantumComp.IsTotalQueryBound (isoBlock i V hV g) 1 :=
  ⟨Nat.zero_le _, fun _ ↦ ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _,
    fun _ ↦ trivial⟩⟩⟩⟩

/-- **Exact routing.** The block implements `σ` on arbitrary entangled inputs. -/
theorem run₂_isoBlock (act : Action R) (i : J) (V : Matrix (R i × W) C ℂ) (hV : Vᴴ * V = 1)
    (g : Equiv.Perm W) (σ : Equiv.Perm C)
    (h : basisMatrix ((act i).prodCongr g) * V = V * basisMatrix σ) :
    (unitaryOracle act).run₂ .instruments (isoBlock i V hV g) =
      (SubInstrument.relabel σ).frame Unit := by
  rw [isoBlock, QuantumRuntime.run₂_act_bind, ← Route.route_frame hV h Unit]
  congr 1
  funext u
  rw [QuantumRuntime.run₂_query_bind, Width.queryStep_unitaryOracle]
  simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  rw [SubInstrument.frame_relabel]
  show ((SubInstrument.relabel (((act i).prodCongr (Equiv.refl W)).prodCongr
    (Equiv.refl Unit))).bind fun _ ↦ (SubInstrument.relabel (((Equiv.refl (R i)).prodCongr
      g).prodCongr (Equiv.refl Unit))).bind fun _ ↦ (Route.unprepare V hV).frame Unit) = _
  rw [← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel]
  exact congrArg (fun e ↦ (SubInstrument.relabel e).bind fun _ ↦ (Route.unprepare V hV).frame Unit)
    (Equiv.ext fun _ ↦ rfl)

end iso

section lanes

variable {I J : Type} {Rs : I → QReg} {R : J → QReg} {P : ℕ} {N : Fin P → Type}
  [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)]

/-- The workspace of a routed layer: one optional local label per lane. -/
abbrev Work (N : Fin P → Type) [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)] : QReg :=
  QReg.of ((j : Fin P) → Option (N j))

/-- Route the source layer at port vector `bs` through one target layer at port vector `b`:
lane `j` is classified by `f j`, an inactive lane fills its wire with the dummy `d j` and is
answered locally by `g j`. -/
noncomputable def laneBlock (bs : Fin P → I) (b : Fin P → J)
    (f : ∀ j, Rs (bs j) → R (b j) ⊕ N j) (hf : ∀ j, Function.Injective (f j))
    (d : ∀ j, R (b j) → ℂ) (hd : ∀ j, ∑ t, star (d j t) * d j t = 1)
    (g : ∀ j, Equiv.Perm (N j)) : Block (reg P R) (reg P Rs bs) :=
  isoBlock (R := reg P R) (W := Work N) b (Route.embedPi f d) (Route.embedPi_isometry hf hd)
    (Equiv.piCongrRight fun j ↦ (g j).optionCongr)

/-- One source layer costs one target layer. -/
theorem laneBlock_cost (bs : Fin P → I) (b : Fin P → J)
    (f : ∀ j, Rs (bs j) → R (b j) ⊕ N j) (hf : ∀ j, Function.Injective (f j))
    (d : ∀ j, R (b j) → ℂ) (hd : ∀ j, ∑ t, star (d j t) * d j t = 1)
    (g : ∀ j, Equiv.Perm (N j)) :
    QuantumComp.IsTotalQueryBound (laneBlock bs b f hf d hd g) 1 :=
  isoBlock_cost ..

/-- **Exact layer routing.** If every port fixes its dummy and the source permutation `σ` acts on
each lane as the port on active labels and as `g j` on local labels, the routed layer is `σ`,
on arbitrary entangled inputs. -/
theorem run₂_laneBlock (act : Action R) (bs : Fin P → I) (b : Fin P → J)
    (f : ∀ j, Rs (bs j) → R (b j) ⊕ N j) (hf : ∀ j, Function.Injective (f j))
    (d : ∀ j, R (b j) → ℂ) (hd : ∀ j, ∑ t, star (d j t) * d j t = 1)
    (g : ∀ j, Equiv.Perm (N j)) (σ : Equiv.Perm (reg P Rs bs))
    (hπ : ∀ j t, d j (act (b j) t) = d j t)
    (hσ : ∀ s j, f j (σ s j) = Sum.map (act (b j)) (g j) (f j (s j))) :
    (unitaryOracle (Parallel.act P act)).run₂ .instruments (laneBlock bs b f hf d hd g) =
      (SubInstrument.relabel σ).frame Unit :=
  run₂_isoBlock (R := reg P R) (W := Work N) (Parallel.act P act) b _ _ _ σ
    (Route.basisMatrix_mul_embedPi (π := fun j ↦ act (b j)) hπ hσ)

end lanes

end leanSphincs.QuantumGame.Parallel.Width

end
