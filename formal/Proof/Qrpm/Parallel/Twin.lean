module

public import Proof.Quantum.Parallel.TwinCut
public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.ShadowResidual

@[expose] public section

/-!
# The two directional amortized comparisons of the QRPM cut

`Amortized.twin_dir` instantiated on the scalar QRPM program (`WindowCut.user`) with the clear
family `WindowCut.clear` at the frozen labels, at the charges

* `twinDirect = 18` per direct call (each H cell carries at most eighteen incident labels),
* `twinSign p = 54 (L + numLayers 2^19)` per signing program (`ProgrammedCost`, eighteenfold),
* `twinSlack = 38` of retirement slack per first request (`L` windows, two exceptional structural
  bases, thirty-six alias bases),

and the scale `twinScale p = L u` with `u = 2^-160`. The potential `g`, the costs `κ` and their
growth, signer and retirement bounds are hypotheses. In both directions the uncut state carries
the potential; only the terminal comparison is reversed.

* `qrpm_twin`: the comparison for any terminal effect, in either direction.
* `qrpm_pruned`: the forward comparison from the entry state, `compressed → pruned`.
* `qrpm_residual`: the reverse comparison of the contact residual after the verifier.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm
open IPFunctor Paths Core GraphLabels Spec Private Stopped StaticWave StaticWave.GraphSigner
  QuantumBridge Security Concrete _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Parallel.Amortized StaticWave.Cut GraphRuntime.Staged
  GraphRuntime.Staged.Pruning
open scoped Classical ENNReal

/-- The direct charge of one call: at most eighteen incident labels per H cell. -/
abbrev twinDirect : ℕ := 18

/-- The retirement slack of a first request. -/
abbrev twinSlack : ℕ := 38

/-- The charge of one signing program: eighteen times its programmed reads. -/
abbrev twinSign (p : Profile) : ℕ :=
  letI := p.params
  54 * (limit p + numLayers * 2^19)

/-- The scale `δ = L u` of the potential. -/
noncomputable abbrev twinScale (p : Profile) : ℝ≥0∞ := (limit p : ℝ≥0∞) / 2^160

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M)
  (g : Memo → (Pruning.oracle p m₀).D → ℕ) (κ : Memo → (Machine p M).Port → ℕ)

/-- **The QRPM twin cut**, in either direction. With at most `k` direct calls and `r` signing
requests on every path the squared discrepancy grows by at most
`L u (Φ_t(ρ) + (18 k + r (38 + 54 (L + numLayers 2^19))) wt ρ)`, on the uncut `ρ`. -/
theorem qrpm_twin {A B : QReg} {α : Type} (dir : Dir)
    (Fe : α → SubState (B × (Pruning.oracle p m₀).D) → ℝ≥0∞)
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → dir.Cmp (Fe a ρ) (Fe a σ) ε)
    (growth : ∀ t, Prior.Growth (Pruning.oracle p m₀) (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl i))) ≤ twinDirect)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT (world p T y f) (issue π p P T us w m A))
        (portCharge (κ t)) (twinSign p))
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × (Pruning.oracle p m₀).D),
      avg (fun w ↦ diagMass (clear π p P y f M A m w)ᶜ ρ.matrix +
        twinScale p * load g (Function.update t m (some w)) ρ) ≤
        twinScale p * load g t ρ + twinScale p * (twinSlack * wt ρ))
    (x : QComp (QuantumGame.spec (wires id X Z)) A B α) {k r : ℕ}
    (hk : IFreeM.IsChargeBound x (charge direct) k)
    (hr : IFreeM.IsChargeBound x (charge signing) r) (t : Memo)
    (ρ σ : SubState (A × (Pruning.oracle p m₀).D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    dir.Cmp
      (Cut.award id (Pruning.oracle p m₀) (world p T y f) (issue π p P T us) (fun _ _ _ ↦ Set.univ) Fe
        x t ρ)
      (Cut.award id (Pruning.oracle p m₀) (world p T y f) (issue π p P T us) (clear π p P y f M) Fe
        x t σ)
      (ε + twinScale p * (load g t ρ +
        ((twinDirect * k + r * (twinSlack + twinSign p) : ℕ) : ℝ≥0∞) * wt ρ)) :=
  twin_dir id (Pruning.oracle p m₀) (world p T y f) (issue π p P T us) (clear π p P y f M) Fe g κ
    (twinScale p) dir hF growth hd hc hδ x hk (fun _ ↦ hr) t ρ σ h

variable {b : QuantumGame.Adversary Ports} {q : ℕ}

/-- **Compressed to pruned.** The eager compressed game exceeds the pruned game by the amortized
credit of the potential at the entry state; the compiled adversary makes `6 q` direct calls and
at most `p.limit` signing requests. -/
theorem qrpm_pruned (hb : QuantumGame.Bounded b q p.limit)
    (growth : ∀ t, Prior.Growth (Pruning.oracle p m₀) (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl i))) ≤ twinDirect)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT (world p T y f) (issue π p P T us w m A))
        (portCharge (κ t)) (twinSign p))
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × (Pruning.oracle p m₀).D),
      avg (fun w ↦ diagMass (clear π p P y f M A m w)ᶜ ρ.matrix +
        twinScale p * load g (Function.update t m (some w)) ρ) ≤
        twinScale p * load g t ρ + twinScale p * (twinSlack * wt ρ)) :
    avg (compressed π p P T y f us uv m₀ b) ^ (2⁻¹ : ℝ) ≤
      prunedAt π p P T y f us uv m₀ b ^ (2⁻¹ : ℝ) +
        (twinScale p * (load g (fun _ ↦ none) (entry π p P T y f m₀) +
          ((twinDirect * (6 * q) + p.limit * (twinSlack + twinSign p) : ℕ) : ℝ≥0∞) *
            wt (entry π p P T y f m₀))) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  have hb' := bounded_simulate π hb pk
  have hq : IFreeM.IsChargeBound (user π p P T y b) (charge direct) (6*q) :=
    charge_logSigns _ [] hb'.1
  have hsign : IFreeM.IsChargeBound (user π p P T y b) (charge signing) p.limit :=
    charge_logSigns _ [] hb'.2
  have he := avg_congr (fun R ↦ law_factor π p P T y f us uv m₀ b R)
  refine (Compare.root_mono he.le).trans ?_
  exact amortized_gen id (Pruning.oracle p m₀) (world p T y f) (issue π p P T us) (clear π p P y f M)
    g κ (twinScale p) (judge π p P T y f uv) Won MeasurableSpace.measurableSet_top growth hd hc hδ
    (user π p P T y b) hq (fun _ ↦ hsign) (entry π p P T y f m₀)

/-- **The reverse comparison for contact after the verifier.** The contact residual of the cut
game is bounded by that of the uncut game, with the same amortized credit on the uncut entry. -/
theorem qrpm_residual (hb : QuantumGame.Bounded b q p.limit)
    (growth : ∀ t, Prior.Growth (Pruning.oracle p m₀) (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl i))) ≤ twinDirect)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT (world p T y f) (issue π p P T us w m A))
        (portCharge (κ t)) (twinSign p))
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × (Pruning.oracle p m₀).D),
      avg (fun w ↦ diagMass (clear π p P y f M A m w)ᶜ ρ.matrix +
        twinScale p * load g (Function.update t m (some w)) ρ) ≤
        twinScale p * load g t ρ + twinScale p * (twinSlack * wt ρ)) :
    residual π p P T y f us uv m₀ b (clear π p P y f M) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) ≤
      residual π p P T y f us uv m₀ b (fun _ _ _ ↦ Set.univ) (entry π p P T y f m₀) ^ (2⁻¹ : ℝ) +
        (twinScale p * (load g (fun _ ↦ none) (entry π p P T y f m₀) +
          ((twinDirect * (6 * q) + p.limit * (twinSlack + twinSign p) : ℕ) : ℝ≥0∞) *
            wt (entry π p P T y f m₀))) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let pk := (P.toList ++ rootBytes p y) ++ (Surrogates.nodes p T).flatten
  have hb' := bounded_simulate π hb pk
  have hq : IFreeM.IsChargeBound (user π p P T y b) (charge direct) (6*q) :=
    charge_logSigns _ [] hb'.1
  have hsign : IFreeM.IsChargeBound (user π p P T y b) (charge signing) p.limit :=
    charge_logSigns _ [] hb'.2
  have hpay (o : Output) (ρ σ : SubState (U × Store p M)) (e : ℝ≥0∞) (hh : Twin ρ σ e) :
      contactPay π p P T y f uv m₀ o σ ^ (2⁻¹ : ℝ) ≤
      contactPay π p P T y f uv m₀ o ρ ^ (2⁻¹ : ℝ) + e ^ (2⁻¹ : ℝ) :=
    Cut.twin_final ((Pruning.oracle p m₀).run₂ .instruments (judge π p P T y f uv o))
      {x | x.2 ∈ contactJ (M := M) π p P T y f} hh
  have H := twin_rev id (Pruning.oracle p m₀) (world p T y f) (issue π p P T us) (clear π p P y f M)
    (contactPay π p P T y f uv m₀) g κ (twinScale p) hpay growth hd hc hδ (user π p P T y b) hq
    (fun _ ↦ hsign) (fun _ ↦ none) (entry π p P T y f m₀) (entry π p P T y f m₀) (.refl _)
  rwa [zero_add] at H

end leanSphincs.QuantumGame.Parallel.Qrpm
