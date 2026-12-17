module

public import Proof.Quantum.Parallel.MeanGrowth
public import Proof.Quantum.StaticWave.Gentle

@[expose] public section

/-!
# The amortized window cut

The uncut eager play is compared with the pruned game, which projects onto a clear window at the
first request for each message. The projection error is orthogonal to the surviving difference,
so the **masses** of the errors add (`StaticWave.Cut.Twin`). They are paid by a potential: the
diagonal expectation of a grade `g t` that depends on the memo `t` of already requested messages.

* `twin_dir`: the shared comparison, polymorphic in five inputs: direct charge `dc`, signer charge
  `cs`, retirement slack `b₀`, remaining request budget `r` (required only when `b₀ + cs ≠ 0`)
  and the direction `Dir` of the terminal comparison. In both directions the uncut `ρ` carries the
  potential and supplies the discarded diagonal mass; the squared discrepancy credit is
  `ε + δ (Φ_t(ρ) + (dc q + r (b₀ + cs)) wt ρ)`. `twin_fwd` and `twin_rev` are its two directions,
  `amortized_gen` the forward window bound.
* `twin_cut`: with `q` direct calls left, the uncut award on `ρ` is at most the cut award on its
  twin `σ` plus `√(ε + δ (Φ_t(ρ) + q wt ρ))`. A direct call raises `Φ` by at most the weight
  (`mean_query`), a signing request on an already requested message does not raise it
  (`mean_run` at charge `0`), and the first request for a message pays its window mass by the
  decrease of `Φ` (hypothesis `hδ`).
* `play_award`, `pruned_award`: the eager play averaged over the completions of the memo and the
  pruned game are the two awards of the actual output effect.
* `amortized`: `√E play ≤ √pruned + √(δ (Φ(ρ) + q wt ρ))`, with no dependence on the number of
  signing requests.

`twin_cut` and `amortized` are the specializations at charges `(1, 0, 0)`.
-/

namespace leanSphincs.QuantumGame.Parallel.Amortized

open IPFunctor Matrix MeasureTheory Stopped Private StaticWave StaticWave.Cut _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

section twin

variable {J : Type} [Fintype J] {ρ σ : SubState J} {ε : ℝ≥0∞}

theorem twin_symm (h : Twin ρ σ ε) : Twin σ ρ ε := by
  obtain ⟨N, K', _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, K', inferInstance, inferInstance, D, L, K, hD, hσ, hρ,
    le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hε⟩
  rw [← neg_sub, leafW_neg]

/-- `Gentle.paired_sum` with a nonnegative credit on each branch. -/
theorem paired_credit {ι : Type} {Y : ι → Type} [∀ i, Fintype (Y i)] (d : DSubInstrument J ι Y)
    (h : Twin ρ σ ε) (C f g : ι → ℝ≥0∞)
    (hfg : ∀ i e, Twin (d.post ρ i) (d.post σ i) e →
      f i ^ (2⁻¹ : ℝ) ≤ g i ^ (2⁻¹ : ℝ) + (e + C i) ^ (2⁻¹ : ℝ)) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ (∑' i, g i) ^ (2⁻¹ : ℝ) + (ε + ∑' i, C i) ^ (2⁻¹ : ℝ) := by
  obtain ⟨e, he, ht⟩ := h.post d
  refine (rpow_inv_two_tsum_le_of_le_add (fun i ↦ hfg i (e i) (ht i))).trans
    (add_le_add le_rfl (Compare.root_mono ?_))
  rw [tsum_add]
  exact add_le_add he le_rfl

/-- The output effect of a common instrument, in the uncut-to-cut orientation. -/
theorem outcome_twin {ι : Type} [MeasurableSpace ι] {Y : ι → Type} [∀ i, Fintype (Y i)]
    (d : DSubInstrument J ι Y) {W : Set ι} (hW : MeasurableSet W) (h : Twin ρ σ ε) :
    d.outcomeMeasure ρ W ^ (2⁻¹ : ℝ) ≤ d.outcomeMeasure σ W ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ) := by
  obtain ⟨e, he, ht⟩ := h.post d
  rw [DSubInstrument.outcomeMeasure_apply _ _ hW, DSubInstrument.outcomeMeasure_apply _ _ hW]
  refine (rpow_inv_two_tsum_le_of_le_add fun i ↦ ?_).trans
    (add_le_add le_rfl (Compare.root_mono he))
  by_cases hi : i ∈ W
  · simp only [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    exact (twin_symm (ht i)).wt
  · simp [hi]

/-- The direction of a terminal comparison between the uncut and the cut side. -/
inductive Dir
  /-- The uncut award is bounded by the cut award. -/
  | fwd
  /-- The cut award is bounded by the uncut award. -/
  | rev

/-- `dir.Cmp u c e`: the amplitude comparison of the uncut value `u` and the cut value `c` with
squared discrepancy `e`, in direction `dir`. The discrepancy is always measured on the uncut
side. -/
def Dir.Cmp : Dir → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → Prop
  | .fwd, u, c, e => u ^ (2⁻¹ : ℝ) ≤ c ^ (2⁻¹ : ℝ) + e ^ (2⁻¹ : ℝ)
  | .rev, u, c, e => c ^ (2⁻¹ : ℝ) ≤ u ^ (2⁻¹ : ℝ) + e ^ (2⁻¹ : ℝ)

theorem Dir.Cmp.mono {dir : Dir} {u c e e' : ℝ≥0∞} (h : dir.Cmp u c e) (he : e ≤ e') :
    dir.Cmp u c e' := by
  cases dir
  · exact h.trans (add_le_add le_rfl (Compare.root_mono he))
  · exact h.trans (add_le_add le_rfl (Compare.root_mono he))

/-- `paired_credit` in either direction. -/
theorem Dir.paired (dir : Dir) {ι : Type} {Y : ι → Type} [∀ i, Fintype (Y i)]
    (d : DSubInstrument J ι Y) (h : Twin ρ σ ε) (C f g : ι → ℝ≥0∞)
    (hfg : ∀ i e, Twin (d.post ρ i) (d.post σ i) e → dir.Cmp (f i) (g i) (e + C i)) :
    dir.Cmp (∑' i, f i) (∑' i, g i) (ε + ∑' i, C i) := by
  cases dir
  · exact paired_credit d h C f g hfg
  · exact paired_credit d h C g f hfg

/-- An average of comparisons, in either direction. -/
theorem Dir.avg (dir : Dir) {Θ : Type} [Fintype Θ] [Nonempty Θ] (f g e : Θ → ℝ≥0∞)
    (h : ∀ w, dir.Cmp (f w) (g w) (e w)) : dir.Cmp (avg f) (avg g) (avg e) := by
  cases dir
  · exact Compare.avg_two f g e h
  · exact Compare.avg_two g f e h

/-- A credit paid by mean growth `c` and the trace of the branches. -/
theorem credit_le {ι : Type} {Y : ι → Type} [∀ i, Fintype (Y i)] (d : DSubInstrument J ι Y)
    (ρ : SubState J) (δ Lρ c q : ℝ≥0∞) (Lb : ι → ℝ≥0∞) (hm : ∑' b, Lb b ≤ Lρ + c * wt ρ) :
    ∑' b, δ * (Lb b + q * wt (d.post ρ b)) ≤ δ * (Lρ + (c + q) * wt ρ) := by
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
  calc δ * ((∑' b, Lb b) + q * ∑' b, wt (d.post ρ b)) ≤ δ * ((Lρ + c * wt ρ) + q * wt ρ) := by
        gcongr
        exact sumPost d ρ
    _ = δ * (Lρ + (c + q) * wt ρ) := by ring

end twin

theorem keep_univ {J : Type} [Fintype J] [DecidableEq J] (ρ : SubState J) :
    retain Set.univ ρ = ρ := by
  apply SubState.ext
  have he : setProj (Set.univ : Set J) = 1 := by
    ext i j
    simp [setProj, Matrix.diagonal_apply, Matrix.one_apply]
  change setProj Set.univ * ρ.matrix * (setProj Set.univ)ᴴ = _
  rw [he, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The potential: the diagonal expectation of the grade of the oracle register at memo `t`. -/
noncomputable def load {A E : Type} [Fintype A] [Fintype E] (g : Memo → E → ℕ) (t : Memo)
    (ρ : SubState (A × E)) : ℝ≥0∞ :=
  mean (fun a : A × E ↦ g t a.2) ρ.matrix

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (F : α → SubState (B × R.D) → ℝ≥0∞)
  (g : Memo → R.D → ℕ) (κ : Memo → (recHwSpec X Z S M).Port → ℕ) (δ : ℝ≥0∞)

/-- The request ledger: `cs + (dc (q') + r' (b₀ + cs)) + b₀ ≤ dc q + r (b₀ + cs)` after one
request, whenever the request is counted or both request costs vanish. -/
theorem request_ledger {dc cs b0 q r : ℕ} (hr : b0 + cs ≠ 0 → 1 ≤ r) :
    cs + (dc * q + (r - 1) * (b0 + cs)) + b0 ≤ dc * q + r * (b0 + cs) := by
  rcases Nat.eq_zero_or_pos (b0 + cs) with h0 | h0
  · rw [h0, Nat.mul_zero, Nat.mul_zero]
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (hr h0.ne')
    rw [Nat.add_sub_cancel, Nat.add_one_mul]
    omega

/-- **The amortized twin cut, in either direction.** The uncut side `ρ` always carries the
potential `Φ_t(ρ) = load g t ρ` and supplies the discarded diagonal mass; only the terminal
comparison `hF` is oriented by `dir`. A direct call raises every grade by at most `dc`, a signing
program by at most `cs`, and the first request for a message pays its window mass by the decrease
of the potential up to the slack `b₀ wt ρ`. With at most `q` direct calls and, when the request
costs `b₀ + cs` are nonzero, at most `r` signing requests on every path, the squared discrepancy
grows by at most `δ (Φ_t(ρ) + (dc q + r (b₀ + cs)) wt ρ)`. -/
theorem twin_dir (dir : Dir) {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → dir.Cmp (F a ρ) (F a σ) ε)
    (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (charge signing) r) (t : Memo)
    (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    dir.Cmp (award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ) (award ports R v sg G F x t σ)
      (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) := by
  let U₀ : ∀ A : QReg, Req → Word → Set (A × R.D) := fun _ _ _ ↦ Set.univ
  induction x using QuantumComp₂.inductionOn generalizing q r t ε with
  | pure A a => exact (hF a _ _ _ h).mono le_self_add
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq
    have hs' (b) : b0 + cs ≠ 0 → IFreeM.IsChargeBound (k b) (charge signing) r := fun h0 ↦ by
      have h1 := hs h0
      erw [IFreeM.isChargeBound_liftBind_iff] at h1
      exact h1.2 (ULift.up b)
    let u := (LocalSig.Interp.instruments o).frame R.D
    let Q : ℝ≥0∞ := ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞)
    refine (Dir.paired dir u h (fun b ↦ δ * (load g t (u.post ρ b) + Q * wt (u.post ρ b)))
      (fun b ↦ award ports R v sg U₀ F (k b) t (u.post ρ b))
      (fun b ↦ award ports R v sg G F (k b) t (u.post σ b))
      fun b e hb ↦ ih b F hF (hq.2 (ULift.up b)) (hs' b) t _ _ hb).mono (add_le_add le_rfl ?_)
    have hc := credit_le u ρ δ (load g t ρ) 0 Q (fun b ↦ load g t (u.post ρ b))
      (by rw [zero_mul, add_zero]; exact mean_frame _ ρ)
    rwa [zero_add] at hc
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq
    cases i with
    | direct i =>
      have hq' : 1 ≤ q := hq.1
      have hk (r : Unit) : IFreeM.IsChargeBound (k r) (charge direct) (q - 1) := hq.2 (ULift.up r)
      have hs' (b) : b0 + cs ≠ 0 → IFreeM.IsChargeBound (k b) (charge signing) r := fun h0 ↦ by
        have h1 := hs h0
        erw [IFreeM.isChargeBound_liftBind_iff] at h1
        exact h1.2 (ULift.up b)
      let u := R.queryStep (.inl (.inl (.inl (ports i)))) E e
      let Q : ℝ≥0∞ := ((dc * (q - 1) + r * (b0 + cs) : ℕ) : ℝ≥0∞)
      refine (Dir.paired dir u h (fun r ↦ δ * (load g t (u.post ρ r) + Q * wt (u.post ρ r)))
        (fun r ↦ award ports R v sg U₀ F (k r) t (u.post ρ r))
        (fun r ↦ award ports R v sg G F (k r) t (u.post σ r))
        fun b e hb ↦ ih b F hF (hk b) (hs' b) t _ _ hb).mono (add_le_add le_rfl ?_)
      have hc := credit_le u ρ δ (load g t ρ) dc Q (fun r ↦ load g t (u.post ρ r))
        (mean_query (growth t) _ (hd t i) E e ρ)
      refine hc.trans_eq ?_
      have e1 : (dc : ℝ≥0∞) + Q = ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq'
        simp only [Q, Nat.add_sub_cancel, ← Nat.cast_add]
        congr 1
        ring
      rw [e1]
    | sign m =>
      have hs' : b0 + cs ≠ 0 → 1 ≤ r ∧
          ∀ b, IFreeM.IsChargeBound (k b) (charge signing) (r - 1) := fun h0 ↦ by
        have h1 := hs h0
        erw [IFreeM.isChargeBound_liftBind_iff] at h1
        exact ⟨h1.1, fun b ↦ h1.2 (ULift.up b)⟩
      let Q : ℝ≥0∞ := ((dc * q + (r - 1) * (b0 + cs) : ℕ) : ℝ≥0∞)
      have hl : (cs : ℝ≥0∞) + Q + b0 ≤ ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) := by
        simp only [Q, ← Nat.cast_add]
        exact Nat.cast_le.mpr (request_ledger fun h0 ↦ (hs' h0).1)
      let pay (G' : ∀ A : QReg, Req → Word → Set (A × R.D)) (w : Word) (t' : Memo)
          (τ : SubState (A × R.D)) :=
        ∑' r, award ports R v sg G' F (k r) t' ((request R v sg m E e w).post τ r)
      have step (w : Word) (t' : Memo) (ht' : t' m = some w) (τ : SubState (A × R.D)) {η : ℝ≥0∞}
          (hτ : Twin ρ τ η) :
          dir.Cmp (pay U₀ w t' ρ) (pay G w t' τ)
            (η + δ * (load g t' ρ + (cs + Q) * wt ρ)) := by
        let u := request R v sg m E e w
        refine (Dir.paired dir u hτ (fun r ↦ δ * (load g t' (u.post ρ r) + Q * wt (u.post ρ r)))
          (fun r ↦ award ports R v sg U₀ F (k r) t' (u.post ρ r))
          (fun r ↦ award ports R v sg G F (k r) t' (u.post τ r))
          fun b e hb ↦ ih b F hF (hq.2 (ULift.up b)) (fun h0 ↦ (hs' h0).2 b) t' _ _ hb).mono
          (add_le_add le_rfl ?_)
        exact credit_le u ρ δ (load g t' ρ) cs Q (fun r ↦ load g t' (u.post ρ r))
          (mean_run (growth t') (cost_framed (sg w) v (κ t') E e (hc t' m w ht' A)) ρ)
      erw [award.eq_4 ports R v sg G F A t σ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg U₀ F A t ρ m E e (fun b ↦ k b.down)]
      cases hm : t m with
      | some w =>
        refine (step w t hm σ h).mono (add_le_add le_rfl ?_)
        gcongr
        exact le_self_add.trans hl
      | none =>
        simp only [U₀, keep_univ]
        refine (Dir.avg dir (fun w ↦ pay U₀ w (Function.update t m (some w)) ρ)
          (fun w ↦ pay G w (Function.update t m (some w)) (retain (G A m w) σ))
          (fun w ↦ ε + diagMass (G A m w)ᶜ ρ.matrix +
            δ * (load g (Function.update t m (some w)) ρ + (cs + Q) * wt ρ))
          (fun w ↦ step w _ (Function.update_self m (some w) t) _ (h.retain _))).mono ?_
        have he (w : Word) : ε + diagMass (G A m w)ᶜ ρ.matrix +
            δ * (load g (Function.update t m (some w)) ρ + (cs + Q) * wt ρ) =
            (diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) +
              (ε + δ * ((cs + Q) * wt ρ)) := by ring
        rw [avg_congr he, avg_add, avg_const]
        refine (add_le_add (hδ A t m hm ρ) le_rfl).trans ?_
        calc δ * load g t ρ + δ * (b0 * wt ρ) + (ε + δ * ((cs + Q) * wt ρ)) =
            ε + δ * (load g t ρ + ((cs : ℝ≥0∞) + Q + b0) * wt ρ) := by ring
          _ ≤ _ := by gcongr

/-- `twin_dir` in the uncut-to-cut direction. -/
theorem twin_fwd {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a ρ ^ (2⁻¹ : ℝ) ≤ F a σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (charge signing) r) (t : Memo)
    (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) +
        (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  twin_dir ports R v sg G F g κ δ .fwd hF growth hd hc hδ x hq hs t ρ σ h

/-- `twin_dir` in the cut-to-uncut direction. The reference potential stays on the uncut `ρ`. -/
theorem twin_rev {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a σ ^ (2⁻¹ : ℝ) ≤ F a ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (charge signing) r) (t : Memo)
    (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) +
        (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  twin_dir ports R v sg G F g κ δ .rev hF growth hd hc hδ x hq hs t ρ σ h

/-- **The amortized twin cut.** The grade may change with the memo. A direct call costs at most
one unit of every grade; a request for an already requested message costs nothing; the first
request for a message pays its window mass by the decrease of the potential. This is `twin_fwd`
at direct charge `1`, signer charge `0` and retirement slack `0`, with no request budget. -/
theorem twin_cut
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a ρ ^ (2⁻¹ : ℝ) ≤ F a σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ 1)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) 0)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ)
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q) (t : Memo) (ρ σ : SubState (A × R.D))
    {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) + (ε + δ * (load g t ρ + q * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have H := twin_fwd ports R v sg G F g κ δ (dc := 1) (cs := 0) (b0 := 0) (r := 0) hF growth hd hc
    (fun A t m hm ρ ↦ by rw [Nat.cast_zero, zero_mul, mul_zero, add_zero]; exact hδ A t m hm ρ)
    x hq (fun h0 ↦ absurd rfl h0) t ρ σ h
  rwa [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at H

variable (suffix : α → QComp (recHwSpec X Z S M) B C β) [MeasurableSpace β] (W : Set β)

/-- The actual output effect: the suffix run on the terminal state, at the winning outcomes. -/
noncomputable def effect (a : α) (τ : SubState (B × R.D)) : ℝ≥0∞ :=
  (R.run₂ .instruments (suffix a)).outcomeMeasure τ W

/-- The pruned game is the award of the actual output effect. -/
theorem pruned_award (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) (t : Memo)
    (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G x t ρ = award ports R v sg G (effect R suffix W) x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => rfl
  | primBind A B o k ih => exact tsum_congr fun b ↦ ih b _ t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact tsum_congr fun r ↦ ih r _ t _
    | sign m =>
      erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G (effect R suffix W) A t ρ m E e (fun b ↦ k b.down)]
      cases t m with
      | some w => exact tsum_congr fun r ↦ ih r _ t _
      | none => exact avg_congr fun w ↦ tsum_congr fun r ↦ ih r _ _ _

variable (hW : MeasurableSet W)
include hW

/-- **Lazy and eager play agree** at each history: the eager play averaged over all completions of
the memo is the uncut award of the actual output effect. -/
theorem play_award (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) (t : Memo)
    (ρ : SubState (A × R.D)) :
    avg (fun r ↦ (play ports R v sg suffix (memoFill t r) x).outcomeMeasure ρ W) =
      award ports R v sg (fun _ _ _ ↦ Set.univ) (effect R suffix W) x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a =>
    change avg (fun _ : Bases ↦ effect R suffix W a ρ) = _
    rw [avg_const]
    rfl
  | primBind A B o k ih =>
    simp only [play_prim ports R v sg suffix W hW]
    rw [avg_tsum]
    exact tsum_congr fun b ↦ ih b _ t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      simp only [play_query ports R v sg suffix W hW]
      rw [avg_tsum]
      exact tsum_congr fun r ↦ ih r _ t _
    | sign m =>
      simp only [play_sign ports R v sg suffix W hW]
      erw [award.eq_4 ports R v sg (fun _ _ _ ↦ Set.univ) (effect R suffix W) A t ρ m E e
        (fun b ↦ k b.down)]
      cases hm : t m with
      | some w =>
        have hw (r : Bases) : memoFill t r m = w := by simp [memoFill, hm]
        simp only [hw]
        rw [avg_tsum]
        exact tsum_congr fun r ↦ ih r _ t _
      | none =>
        refine (miss t m hm (fun a ↦ ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
          ((request R v sg m E e (a m)).post ρ r) W)).trans (avg_congr fun w ↦ ?_)
        simp only [memoFill_update_self, keep_univ]
        rw [avg_tsum]
        exact tsum_congr fun r ↦ ih r _ _ _

/-- **The amortized window bound, with charges.** The eager play from `ρ` exceeds the pruned game
by at most `√(δ (Φ(ρ) + (dc q + r (b₀ + cs)) wt ρ))` in amplitude (`twin_fwd` from `ρ` to
itself). -/
theorem amortized_gen {dc cs b0 : ℕ} (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (charge signing) r) (ρ : SubState (A × R.D)) :
    avg (fun r ↦ (play ports R v sg suffix r x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      pruned ports R v sg suffix W G x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
        (δ * (load g (fun _ ↦ none) ρ +
          ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have he : avg (fun r ↦ (play ports R v sg suffix r x).outcomeMeasure ρ W) =
      award ports R v sg (fun _ _ _ ↦ Set.univ) (effect R suffix W) x (fun _ ↦ none) ρ :=
    play_award ports R v sg suffix W hW x (fun _ ↦ none) ρ
  rw [he, pruned_award]
  have h := twin_fwd ports R v sg G (effect R suffix W) g κ δ
    (fun a _ _ _ hτ ↦ outcome_twin _ hW hτ) growth hd hc hδ x hq hs (fun _ ↦ none) ρ ρ
    (Twin.refl ρ)
  rwa [zero_add] at h

/-- **The amortized window bound.** For an adversary with at most `q` direct calls on every path,
the eager play from `ρ` exceeds the pruned game by at most `√(δ (Φ(ρ) + q wt ρ))` in amplitude,
whatever the number of signing requests. This is `amortized_gen` at charges `(1, 0, 0)`. -/
theorem amortized (growth : ∀ t, Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ 1)
    (hc : ∀ t m w, t m = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w m A)) (portCharge (κ t)) 0)
    (hδ : ∀ (A : QReg) t m, t m = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A m w)ᶜ ρ.matrix + δ * load g (Function.update t m (some w)) ρ) ≤
        δ * load g t ρ)
    (x : QComp (QuantumGame.spec (wires ports X Z)) A B α) {q : ℕ}
    (hq : IFreeM.IsChargeBound x (charge direct) q) (ρ : SubState (A × R.D)) :
    avg (fun r ↦ (play ports R v sg suffix r x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      pruned ports R v sg suffix W G x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
        (δ * (load g (fun _ ↦ none) ρ + q * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have h := amortized_gen ports R v sg G g κ δ suffix W hW (dc := 1) (cs := 0) (b0 := 0) (r := 0)
    growth hd hc
    (fun A t m hm ρ ↦ by rw [Nat.cast_zero, zero_mul, mul_zero, add_zero]; exact hδ A t m hm ρ)
    x hq (fun h0 ↦ absurd rfl h0) ρ
  rwa [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h

end leanSphincs.QuantumGame.Parallel.Amortized
