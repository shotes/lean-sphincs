module

public import Proof.Quantum.Compile.Basic
public import Proof.Quantum.Routing.Block

@[expose] public section

/-!
# One routed direct call

A source register `C` is split by an injective classification `f : C → R i ⊕ N` into points
answered by the real port `i` and points answered locally. The block embeds `C` isometrically
(`Quantum.Routing.prepare`): an active point goes to the port register with an empty workspace,
an inactive point is stored in the workspace while the port register holds the fixed dummy `d`.
It then makes exactly one direct call of port `i`, applies the local permutation `g` to the
workspace, and undoes the embedding. Nothing is measured and the workspace is returned clean.
If the port fixes `d` and `f` intertwines `σ` with the call on the active part and `g` on the
inactive part, the block implements `σ` exactly, on arbitrary entangled inputs.
-/

namespace leanSphincs.QuantumGame.Width

open Quantum Quantum.Routing IPFunctor

variable {J : Type} {R : J → QReg}

/-- The bijection a call on the whole register applies, for the trivial runtime register. -/
theorem queryStep_unitaryOracle (act : Action R) (i : J) (E : QReg) :
    (unitaryOracle act).queryStep (A := QReg.of (R i × E)) i E (Equiv.refl _) =
      SubInstrument.relabel (((act i).prodCongr (Equiv.refl E)).prodCongr (Equiv.refl Unit)) := by
  have hpure : (fun r : Unit ↦ SubInstrument.relabel
      (QuantumRuntime.queryEquivOut (R i) (unitaryOracle act).D E)
      |>.bind fun _ ↦ SubInstrument.pure r) =
      fun _ ↦ SubInstrument.relabel (QuantumRuntime.queryEquivOut (R i) (unitaryOracle act).D E) := by
    funext r
    cases r
    exact SubInstrument.bind_pure _
  rw [QuantumRuntime.queryStep]
  erw [hpure]
  change (SubInstrument.relabel _).bind (fun _ ↦
    (((SubInstrument.relabel (act i)).frame Unit).frame E).bind fun _ ↦ _) = _
  rw [SubInstrument.frame_relabel, SubInstrument.frame_relabel]
  show ((SubInstrument.relabel (QuantumRuntime.queryEquivIn (Equiv.refl (R i × E)) Unit)).bind
    fun _ ↦ (SubInstrument.relabel (((act i).prodCongr (Equiv.refl Unit)).prodCongr
      (Equiv.refl E))).bind fun _ ↦
        SubInstrument.relabel (QuantumRuntime.queryEquivOut (R i) Unit E)) = _
  rw [SubInstrument.relabel_bind_relabel, SubInstrument.relabel_bind_relabel]
  exact congrArg SubInstrument.relabel (Equiv.ext fun _ ↦ rfl)

variable {C : QReg} {N : Type} [Fintype N] [DecidableEq N]

/-- Route the register `C` through one direct call of port `i`; the workspace of inactive
points is permuted by `g`. -/
noncomputable def block (i : J) (f : C → R i ⊕ N) (hf : Function.Injective f) (d : R i → ℂ)
    (hd : ∑ t, star (d t) * d t = 1) (g : Equiv.Perm N) : Block R C :=
  (QComp.act (B := QReg.of (R i × Option N)) (prepare f d hf hd)).bind fun _ ↦
    (QuantumComp₂.query (A := QReg.of (R i × Option N)) i (QReg.of (Option N))
      (Equiv.refl _)).bind
      fun _ ↦ (QComp.act (B := QReg.of (R i × Option N))
        (SubInstrument.relabel ((Equiv.refl (R i)).prodCongr g.optionCongr))).bind fun _ ↦
          QComp.act (unprepare f d hf hd)

/-- The block makes one direct call. -/
theorem block_cost (i : J) (f : C → R i ⊕ N) (hf : Function.Injective f) (d : R i → ℂ)
    (hd : ∑ t, star (d t) * d t = 1) (g : Equiv.Perm N) :
    QuantumComp.IsTotalQueryBound (block i f hf d hd g) 1 :=
  ⟨Nat.zero_le _, fun _ ↦ ⟨le_rfl, fun _ ↦ ⟨Nat.zero_le _, fun _ ↦ ⟨Nat.zero_le _,
    fun _ ↦ trivial⟩⟩⟩⟩

/-- **Exact routing.** The block implements `σ` on arbitrary entangled inputs. -/
theorem run₂_block (act : Action R) (i : J) (f : C → R i ⊕ N) (hf : Function.Injective f)
    (d : R i → ℂ) (hd : ∑ t, star (d t) * d t = 1) (g : Equiv.Perm N) (σ : Equiv.Perm C)
    (hd' : ∀ t, d (act i t) = d t) (hσ : ∀ s, f (σ s) = Sum.map (act i) g (f s)) :
    (unitaryOracle act).run₂ .instruments (block i f hf d hd g) = (SubInstrument.relabel σ).frame Unit := by
  rw [block, QuantumRuntime.run₂_act_bind, ← route_frame hf hd hd' hσ Unit]
  congr 1
  funext u
  rw [QuantumRuntime.run₂_query_bind, queryStep_unitaryOracle]
  simp only [QuantumRuntime.run₂_act_bind, QuantumRuntime.run₂_act, SubInstrument.bind_pure]
  rw [SubInstrument.frame_relabel]
  show ((SubInstrument.relabel (((act i).prodCongr (Equiv.refl (Option N))).prodCongr
    (Equiv.refl Unit))).bind fun _ ↦ (SubInstrument.relabel (((Equiv.refl (R i)).prodCongr
      g.optionCongr).prodCongr (Equiv.refl Unit))).bind fun _ ↦ (unprepare f d hf hd).frame Unit) = _
  rw [← SubInstrument.bind_assoc, SubInstrument.relabel_bind_relabel]
  exact congrArg (fun e ↦ (SubInstrument.relabel e).bind fun _ ↦ (unprepare f d hf hd).frame Unit)
    (Equiv.ext fun _ ↦ rfl)

end leanSphincs.QuantumGame.Width
