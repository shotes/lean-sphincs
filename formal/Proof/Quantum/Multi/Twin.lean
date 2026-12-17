module

public import Proof.Quantum.Parallel.TwinCut
public import Proof.Quantum.Multi.Award

@[expose] public section

/-!
# The keyed amortized twin cut

The uncut eager play of a tagged scalar expansion is compared with the pruned game, which
projects onto a clear window at the first request of each key `(u, m)`. The potential is the
diagonal expectation of a grade `g t` depending on the memo `t` of the keys already requested
(`load`). The induction runs over the commands of the tagged expansion, not over users or
widths: a direct call raises the potential by at most its charge, a signing block by at most
its charge, and the first request of a key pays its discarded diagonal mass by the decrease of
the potential.

* `twin_dir`, `twin_fwd`, `twin_rev`: the comparison with charges `(dc, cs, b₀)`, in either
  direction. The squared discrepancy credit is `ε + δ (Φ_t(ρ) + (dc q + r (b₀ + cs)) wt ρ)`.
* `twin_cut`: the specialization at charges `(1, 0, 0)`, with no signing budget.
* `play_award`: the uniform average of the eager play is the unprojected award.
* `amortized_gen`, `amortized`: `√E play ≤ √pruned + √(δ (Φ(ρ) + q wt ρ))` at charges
  `(1, 0, 0)`, with no dependence on the number of users or signing requests.
-/

namespace leanSphincs.QuantumGame.Multi.Keyed

open IPFunctor Matrix MeasureTheory Private StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open Stopped (Answer framed wires cost_framed)
open StaticWave.Cut (retain Twin Twin.refl wt)
open Parallel.Amortized (Dir mean mean_query mean_run mean_frame credit_le request_ledger
  outcome_twin keep_univ)
open scoped ENNReal

/-- The potential: the diagonal expectation of the grade of the oracle register at memo `t`. -/
noncomputable def load {K A E : Type} [Fintype A] [Fintype E] (g : Memo K → E → ℕ) (t : Memo K)
    (ρ : SubState (A × E)) : ℝ≥0∞ :=
  mean (fun a : A × E ↦ g t a.2) ρ.matrix

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Key n → Word → Set (A × R.D))
  (F : α → SubState (B × R.D) → ℝ≥0∞)
  (g : Memo (Key n) → R.D → ℕ) (κ : Memo (Key n) → (recHwSpec X Z S M).Port → ℕ) (δ : ℝ≥0∞)

/-- **The keyed amortized twin cut, in either direction.** The uncut side `ρ` carries the
potential `Φ_t(ρ) = load g t ρ` and supplies the discarded diagonal mass; only the terminal
comparison `hF` is oriented by `dir`. With at most `q` direct calls and, when the request costs
`b₀ + cs` are nonzero, at most `r` signing requests in total on every path, the squared
discrepancy grows by at most `δ (Φ_t(ρ) + (dc q + r (b₀ + cs)) wt ρ)`. -/
theorem twin_dir (dir : Dir) {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → dir.Cmp (F a ρ) (F a σ) ε)
    (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    dir.Cmp (award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ) (award ports R v sg G F x t σ)
      (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) := by
  let U₀ : ∀ A : QReg, Key n → Word → Set (A × R.D) := fun _ _ _ ↦ Set.univ
  induction x using QuantumComp₂.inductionOn generalizing q r t ε with
  | pure A a => exact (hF a _ _ _ h).mono le_self_add
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hq
    have hs' (b) : b0 + cs ≠ 0 → IFreeM.IsChargeBound (k b) (Multi.charge Multi.signing) r :=
      fun h0 ↦ by
        have h1 := hs h0
        erw [IFreeM.isChargeBound_liftBind_iff] at h1
        exact h1.2 (ULift.up b)
    let u := (LocalSig.Interp.instruments o).frame R.D
    let Q : ℝ≥0∞ := ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞)
    refine (dir.paired u h (fun b ↦ δ * (load g t (u.post ρ b) + Q * wt (u.post ρ b)))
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
      have hk (r : Unit) : IFreeM.IsChargeBound (k r) (Multi.charge Multi.direct) (q - 1) :=
        hq.2 (ULift.up r)
      have hs' (b) : b0 + cs ≠ 0 → IFreeM.IsChargeBound (k b) (Multi.charge Multi.signing) r :=
        fun h0 ↦ by
          have h1 := hs h0
          erw [IFreeM.isChargeBound_liftBind_iff] at h1
          exact h1.2 (ULift.up b)
      let u := R.queryStep (.inl (.inl (.inl (ports i)))) E e
      let Q : ℝ≥0∞ := ((dc * (q - 1) + r * (b0 + cs) : ℕ) : ℝ≥0∞)
      refine (dir.paired u h (fun r ↦ δ * (load g t (u.post ρ r) + Q * wt (u.post ρ r)))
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
    | sign u m =>
      have hs' : b0 + cs ≠ 0 → 1 ≤ r ∧
          ∀ b, IFreeM.IsChargeBound (k b) (Multi.charge Multi.signing) (r - 1) := fun h0 ↦ by
        have h1 := hs h0
        erw [IFreeM.isChargeBound_liftBind_iff] at h1
        exact ⟨h1.1, fun b ↦ h1.2 (ULift.up b)⟩
      let Q : ℝ≥0∞ := ((dc * q + (r - 1) * (b0 + cs) : ℕ) : ℝ≥0∞)
      have hl : (cs : ℝ≥0∞) + Q + b0 ≤ ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) := by
        simp only [Q, ← Nat.cast_add]
        exact Nat.cast_le.mpr (request_ledger fun h0 ↦ (hs' h0).1)
      let pay (G' : ∀ A : QReg, Key n → Word → Set (A × R.D)) (w : Word) (t' : Memo (Key n))
          (τ : SubState (A × R.D)) :=
        ∑' r, award ports R v sg G' F (k r) t' ((request R v sg u m E e w).post τ r)
      have step (w : Word) (t' : Memo (Key n)) (ht' : t' (u, m) = some w)
          (τ : SubState (A × R.D)) {η : ℝ≥0∞} (hτ : Twin ρ τ η) :
          dir.Cmp (pay U₀ w t' ρ) (pay G w t' τ)
            (η + δ * (load g t' ρ + (cs + Q) * wt ρ)) := by
        let d := request R v sg u m E e w
        refine (dir.paired d hτ (fun r ↦ δ * (load g t' (d.post ρ r) + Q * wt (d.post ρ r)))
          (fun r ↦ award ports R v sg U₀ F (k r) t' (d.post ρ r))
          (fun r ↦ award ports R v sg G F (k r) t' (d.post τ r))
          fun b e hb ↦ ih b F hF (hq.2 (ULift.up b)) (fun h0 ↦ (hs' h0).2 b) t' _ _ hb).mono
          (add_le_add le_rfl ?_)
        exact credit_le d ρ δ (load g t' ρ) cs Q (fun r ↦ load g t' (d.post ρ r))
          (mean_run (growth t') (cost_framed (sg w u) v (κ t') E e (hc t' u m w ht' A)) ρ)
      erw [award.eq_4 ports R v sg G F A t σ u m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg U₀ F A t ρ u m E e (fun b ↦ k b.down)]
      cases hm : t (u, m) with
      | some w =>
        refine (step w t hm σ h).mono (add_le_add le_rfl ?_)
        gcongr
        exact le_self_add.trans hl
      | none =>
        simp only [U₀, keep_univ]
        refine (dir.avg (fun w ↦ pay U₀ w (Function.update t (u, m) (some w)) ρ)
          (fun w ↦ pay G w (Function.update t (u, m) (some w)) (retain (G A (u, m) w) σ))
          (fun w ↦ ε + diagMass (G A (u, m) w)ᶜ ρ.matrix +
            δ * (load g (Function.update t (u, m) (some w)) ρ + (cs + Q) * wt ρ))
          (fun w ↦ step w _ (Function.update_self (u, m) (some w) t) _ (h.retain _))).mono ?_
        have he (w : Word) : ε + diagMass (G A (u, m) w)ᶜ ρ.matrix +
            δ * (load g (Function.update t (u, m) (some w)) ρ + (cs + Q) * wt ρ) =
            (diagMass (G A (u, m) w)ᶜ ρ.matrix +
              δ * load g (Function.update t (u, m) (some w)) ρ) +
              (ε + δ * ((cs + Q) * wt ρ)) := by ring
        rw [avg_congr he, avg_add, avg_const]
        refine (add_le_add (hδ A t (u, m) hm ρ) le_rfl).trans ?_
        calc δ * load g t ρ + δ * (b0 * wt ρ) + (ε + δ * ((cs + Q) * wt ρ)) =
            ε + δ * (load g t ρ + ((cs : ℝ≥0∞) + Q + b0) * wt ρ) := by ring
          _ ≤ _ := by gcongr

/-- `twin_dir` in the uncut-to-cut direction. -/
theorem twin_fwd {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a ρ ^ (2⁻¹ : ℝ) ≤ F a σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) +
        (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  twin_dir ports R v sg G F g κ δ .fwd hF growth hd hc hδ x hq hs t ρ σ h

/-- `twin_dir` in the cut-to-uncut direction. The reference potential stays on the uncut `ρ`. -/
theorem twin_rev {dc cs b0 : ℕ}
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a σ ^ (2⁻¹ : ℝ) ≤ F a ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (t : Memo (Key n)) (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) +
        (ε + δ * (load g t ρ + ((dc * q + r * (b0 + cs) : ℕ) : ℝ≥0∞) * wt ρ)) ^ (2⁻¹ : ℝ) :=
  twin_dir ports R v sg G F g κ δ .rev hF growth hd hc hδ x hq hs t ρ σ h

/-- **The keyed amortized twin cut.** A direct call costs at most one unit of every grade, a
signing block of an already requested key costs nothing, and the first request of a key pays
its window mass by the decrease of the potential. This is `twin_fwd` at charges `(1, 0, 0)`,
with no signing budget. -/
theorem twin_cut
    (hF : ∀ a ρ σ ε, Twin ρ σ ε → F a ρ ^ (2⁻¹ : ℝ) ≤ F a σ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ))
    (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ 1)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) 0)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q) (t : Memo (Key n))
    (ρ σ : SubState (A × R.D)) {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    award ports R v sg (fun _ _ _ ↦ Set.univ) F x t ρ ^ (2⁻¹ : ℝ) ≤
      award ports R v sg G F x t σ ^ (2⁻¹ : ℝ) + (ε + δ * (load g t ρ + q * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have H := twin_fwd ports R v sg G F g κ δ (dc := 1) (cs := 0) (b0 := 0) (r := 0) hF growth hd hc
    (fun A t k hk ρ ↦ by rw [Nat.cast_zero, zero_mul, mul_zero, add_zero]; exact hδ A t k hk ρ)
    x hq (fun h0 ↦ absurd rfl h0) t ρ σ h
  rwa [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at H

variable (suffix : α → QComp (recHwSpec X Z S M) B C β) [MeasurableSpace β] (W : Set β)
  (hW : MeasurableSet W)
include hW

/-- **Lazy and eager play agree** at each history: the eager play averaged over all completions
of the keyed memo is the unprojected award of the actual output effect. -/
theorem play_award (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Memo (Key n))
    (ρ : SubState (A × R.D)) :
    avg (fun r ↦ (play ports R v sg suffix (memoFill t r) x).outcomeMeasure ρ W) =
      award ports R v sg (fun _ _ _ ↦ Set.univ) (effect R suffix W) x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a =>
    change avg (fun _ : Key n → Word ↦ effect R suffix W a ρ) = _
    rw [avg_const]
    rfl
  | primBind A B o k ih =>
    simp only [play_prim ports R v sg suffix W hW]
    rw [Cut.avg_tsum]
    exact tsum_congr fun b ↦ ih b _ t _
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      simp only [play_query ports R v sg suffix W hW]
      rw [Cut.avg_tsum]
      exact tsum_congr fun r ↦ ih r _ t _
    | sign u m =>
      simp only [play_sign ports R v sg suffix W hW]
      erw [award.eq_4 ports R v sg (fun _ _ _ ↦ Set.univ) (effect R suffix W) A t ρ u m E e
        (fun b ↦ k b.down)]
      cases hm : t (u, m) with
      | some w =>
        simp only [memoFill_hit hm]
        rw [Cut.avg_tsum]
        exact tsum_congr fun r ↦ ih r _ t _
      | none =>
        refine (miss t (u, m) hm (fun a ↦ ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
          ((request R v sg u m E e (a (u, m))).post ρ r) W)).trans (avg_congr fun w ↦ ?_)
        simp only [memoFill_update_self, keep_univ]
        rw [Cut.avg_tsum]
        exact tsum_congr fun r ↦ ih r _ _ _

/-- **The keyed amortized window bound, with charges.** The eager play from `ρ` exceeds the
pruned game by at most `√(δ (Φ(ρ) + (dc q + r (b₀ + cs)) wt ρ))` in amplitude. -/
theorem amortized_gen {dc cs b0 : ℕ} (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ dc)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) cs)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ + δ * (b0 * wt ρ))
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q r : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q)
    (hs : b0 + cs ≠ 0 → IFreeM.IsChargeBound x (Multi.charge Multi.signing) r)
    (ρ : SubState (A × R.D)) :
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

/-- **The keyed amortized window bound.** With at most `q` direct calls on every path the eager
play from `ρ` exceeds the pruned game by at most `√(δ (Φ(ρ) + q wt ρ))` in amplitude, whatever
the number of users and signing requests. This is `amortized_gen` at charges `(1, 0, 0)`. -/
theorem amortized (growth : ∀ t, Stopped.Prior.Growth R (g t) (κ t))
    (hd : ∀ t i, κ t (.inl (.inl (.inl (ports i)))) ≤ 1)
    (hc : ∀ t u m w, t (u, m) = some w → ∀ A,
      IFreeM.IsChargeBound (realizeT v (sg w u m A)) (portCharge (κ t)) 0)
    (hδ : ∀ (A : QReg) t k, t k = none → ∀ ρ : SubState (A × R.D),
      avg (fun w ↦ diagMass (G A k w)ᶜ ρ.matrix + δ * load g (Function.update t k (some w)) ρ) ≤
        δ * load g t ρ)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) {q : ℕ}
    (hq : IFreeM.IsChargeBound x (Multi.charge Multi.direct) q) (ρ : SubState (A × R.D)) :
    avg (fun r ↦ (play ports R v sg suffix r x).outcomeMeasure ρ W) ^ (2⁻¹ : ℝ) ≤
      pruned ports R v sg suffix W G x (fun _ ↦ none) ρ ^ (2⁻¹ : ℝ) +
        (δ * (load g (fun _ ↦ none) ρ + q * wt ρ)) ^ (2⁻¹ : ℝ) := by
  have h := amortized_gen ports R v sg G g κ δ suffix W hW (dc := 1) (cs := 0) (b0 := 0) (r := 0)
    growth hd hc
    (fun A t k hk ρ ↦ by rw [Nat.cast_zero, zero_mul, mul_zero, add_zero]; exact hδ A t k hk ρ)
    x hq (fun h0 ↦ absurd rfl h0) ρ
  rwa [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at h

end leanSphincs.QuantumGame.Multi.Keyed
