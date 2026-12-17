module

public import Proof.Qrpm.Assembly.FixedSplitBound
public import Proof.Qrpm.Assembly.DeployTrialSign

@[expose] public section

/-!
# The static sector of the QRPM split is the sector of the honest trial registry

For the world's public data (`pubA p P T`, `pubD p P T y`) and a full triple `t = (h, k, k')`, with
`a = aOf k`, `b = bOf a k'`, `c = cOf a b h`:

* `regAll_eq_reg`: the combined registry of the stages is `DeployTrial.reg π p P T y t`
  (unconditionally: the trial `ξ` and caps read `k`, `k'` only at the trial rates and `ξ`);
* `sectorAt_eq_reg`: `sectorAt a b c = ecut (secSet3 _ (reg t) t) entry`;
* `wt_sectorAt_le`: under `StaticOK`, `wt (sectorAt a b c) ≤ Wfull a b`;
* `clearOff_regH_eq_reg`: under `StaticOK`, `clearOff (regH a b) = clearOff (reg t)`: the
  `H_msg` labels never have a trial rate as `k` cell, and (`¬DigK'`) never a trial `ξ` as `k'` cell;
* `sectorBound_of_reg`: the sector assumption `SectorBound` from a bound on the sectors of the
  honest trial registry by `Gv · wt + cr`, for any `Ok` implying `StaticOK`.
-/

open Finset
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

open StaticWave StaticWave.Triple StaticWave.GraphSigner _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped
  Private Paths Core GraphLabels Load Spec GraphRuntime.Staged GraphRuntime.Staged.Pruning
  QuantumBridge Security Security.GraphView Concrete leanSphincs.Quantum.Selection
open FixedTrial (trialRate trialXi trialCap mem_trials)

section prepared

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

theorem ecut_congr {E E' : Set (HwReg X Z (Finset (@Joint.Coord p.params) × M))}
    [DecidablePred (· ∈ E)] [DecidablePred (· ∈ E')] (h : E = E')
    (ρ : SubState (U × Store p M)) : Sector.ecut E ρ = Sector.ecut E' ρ := by
  subst h
  congr 1

/-- **The combined registry of the stages is the honest trial registry.** -/
theorem regAll_eq_reg (k k' : X → Z) (h : Z → X) :
    letI := p.params
    regAll (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') =
      DeployTrial.reg π p P T y (h, k, k') := by
  let _ := p.params
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · exact Finset.image_congr fun q hq ↦ trialCap_aOf _ _ π k k' hq
  · exact Finset.image_congr fun q hq ↦ trialXi_aOf _ _ π k hq

/-- **The `(a, b, c)` sector is the sector of the honest trial registry at `(h, k, k')`.** -/
theorem sectorAt_eq_reg (k k' : X → Z) (h : Z → X) :
    letI := p.params
    sectorAt π p P T y f m₀ (pubA p P T) (pubD p P T y) (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')
        (cOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
          (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') h) =
      Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (DeployTrial.reg π p P T y (h, k, k'))
        (h, k, k')) (entry π p P T y f m₀) := by
  let _ := p.params
  rw [sectorAt_eq, regAll_eq_reg π p P T y k k' h]
  refine ecut_congr p ?_ _
  have hR := regAll_eq_reg π p P T y k k' h
  ext s
  simp only [secSet3, SecEvent3, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun z hz ↦ ?_) (and_congr (forall₂_congr fun x hx ↦ ?_)
    (forall₂_congr fun x hx ↦ ?_))
  · rw [← hR] at hz
    rw [Sector.extendFn_of_mem _ hz]
    rfl
  · rw [← hR] at hx
    rw [Sector.extendFn_of_mem _ hx]
    rfl
  · rw [← hR] at hx
    rw [Sector.extendFn_of_mem _ hx]
    rfl

variable {π p P T y f} in
theorem staticOK_k' {k k' : X → Z} {h : Z → X} (hs : FixedTrial.StaticOK π p P T y f k k' h) :
    letI := p.params
    ¬FixedTrial.K'Hit (material p P T) π y f (pubA p P T) (pubD p P T y)
      (kOf (pubA p P T) (pubD p P T y) (aOf (pubA p P T) (pubD p P T y) k)) := by
  let _ := p.params
  rintro ⟨q, hq, r, he⟩
  exact hs.2.1 ⟨q, hq, r, (trialXi_aOf _ _ π k hq).symm.trans he⟩

variable {π p P T y f} in
theorem staticOK_h {k k' : X → Z} {h : Z → X} (hs : FixedTrial.StaticOK π p P T y f k k' h) :
    letI := p.params
    ¬FixedTrial.HHit (material p P T) π y f (pubA p P T) (pubD p P T y)
      (kOf (pubA p P T) (pubD p P T y) (aOf (pubA p P T) (pubD p P T y) k))
      (kOf' (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')) := by
  let _ := p.params
  rintro ⟨q, hq, r, he⟩
  exact hs.2.2.1 ⟨q, hq, r, (trialCap_aOf _ _ π k k' hq).symm.trans he⟩

/-- **The weight of a static sector.** -/
theorem wt_sectorAt_le {k k' : X → Z} {h : Z → X}
    (hs : FixedTrial.StaticOK π p P T y f k k' h) :
    letI := p.params
    Cut.wt (sectorAt π p P T y f m₀ (pubA p P T) (pubD p P T y)
        (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')
        (cOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
          (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') h)) ≤
      Wfull π p (pubA p P T) (pubD p P T y) (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') := by
  let _ := p.params
  exact wt_cut3_le π p P T y f m₀ _ _ _ _ hs.1 (staticOK_k' hs) (staticOK_h hs) _ _ _

/-- **Clean windows for the caps are clean windows for the honest trial registry**, under
`StaticOK`. -/
theorem labOff_regH_iff {k k' : X → Z} {h : Z → X} (hs : FixedTrial.StaticOK π p P T y f k k' h)
    (d : Lab) :
    letI := p.params
    LabOff π p P y f (regH (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')) d ↔
      LabOff π p P y f (DeployTrial.reg π p P T y (h, k, k')) d := by
  let _ := p.params
  have hR := regAll_eq_reg π p P T y k k' h
  have h1 : (DeployTrial.reg π p P T y (h, k, k')).1 =
      caps (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') := by
    rw [← hR]
  have h2 : (hmIn P.toList (rootBytes p y) d).1 ∉ (DeployTrial.reg π p P T y (h, k, k')).2.1 := by
    rw [← hR]
    intro hx
    obtain ⟨q, _, he⟩ := mem_image.1 hx
    exact FixedTrial.hmIn_fst_ne_trialRate _ _ q.1 q.2 Vector.length_toList
      (rootBytes_length p y) d he.symm
  have h3 : rateOut (keys f).1 π (hmIn P.toList (rootBytes p y) d) ∉
      (DeployTrial.reg π p P T y (h, k, k')).2.2 := by
    rw [← hR]
    intro hx
    obtain ⟨q, hq, he⟩ := mem_image.1 hx
    exact hs.2.2.2.2.2.2.1 ⟨q, hq, d, (trialXi_aOf _ _ π k hq).symm.trans he⟩
  unfold LabOff
  rw [h1]
  exact ⟨fun hl ↦ ⟨hl.1, h2, h3⟩, fun hl ↦ ⟨hl.1, notMem_empty _, notMem_empty _⟩⟩

/-- **The restricted clear families agree**, under `StaticOK`. -/
theorem clearOff_regH_eq_reg {k k' : X → Z} {h : Z → X}
    (hs : FixedTrial.StaticOK π p P T y f k k' h) :
    letI := p.params
    clearOff M π p P y f (regH (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')) =
      clearOff M π p P y f (DeployTrial.reg π p P T y (h, k, k')) := by
  let _ := p.params
  funext Q m w
  have hc : Clean π p P y f (regH (pubA p P T) (pubD p P T y) π
      (aOf (pubA p P T) (pubD p P T y) k)
      (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')) m w ↔
      Clean π p P y f (DeployTrial.reg π p P T y (h, k, k')) m w :=
    forall₂_congr fun d _ ↦ labOff_regH_iff π p P T y f hs d
  ext a
  exact and_congr hc Iff.rfl

/-- **The sector assumption from the honest trial registry.** For any `Ok` implying `StaticOK`, a
bound of the pruned game with clean windows of `reg t` from the sector of `reg t` at `t` by
`Gv · wt + cr` gives `SectorBound`. -/
theorem sectorBound_of_reg (Ok : (X → Z) → (X → Z) → (Z → X) → Prop)
    (hOk : ∀ k k' h, Ok k k' h → FixedTrial.StaticOK π p P T y f k k' h)
    (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) → SubState (U × Store p M) → ℝ≥0∞)
    (hreg : ∀ k k' h, Ok k k' h →
      prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (DeployTrial.reg π p P T y (h, k, k')))
          (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M)
            (DeployTrial.reg π p P T y (h, k, k')) (h, k, k')) (entry π p P T y f m₀)) ≤
        Gv k k' h * Cut.wt (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M)
            (DeployTrial.reg π p P T y (h, k, k')) (h, k, k')) (entry π p P T y f m₀)) +
          cr (clearOff M π p P y f (DeployTrial.reg π p P T y (h, k, k')))
            (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M)
              (DeployTrial.reg π p P T y (h, k, k')) (h, k, k')) (entry π p P T y f m₀))) :
    SectorBound π p P T y f us uv m₀ b (pubA p P T) (pubD p P T y) Ok Gv cr := by
  let _ := p.params
  intro k k' h ho
  have hs := hOk k k' h ho
  have hw := wt_sectorAt_le π p P T y f m₀ hs
  rw [sectorAt_eq_reg π p P T y f m₀ k k' h] at hw
  rw [clearOff_regH_eq_reg π p P T y f hs, sectorAt_eq_reg π p P T y f m₀ k k' h]
  exact (hreg k k' h ho).trans (add_le_add (mul_le_mul' le_rfl hw) le_rfl)

end prepared

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
