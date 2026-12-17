module

public import Proof.Qrpm.Assembly.FixedSplitStages
public import Proof.Qrpm.Assembly.FixedSplitBoundClear
public import Proof.Qrpm.Assembly.FixedTrialStatic

@[expose] public section

/-!
# The static sector bound of the QRPM pruned game

The three-stage sector split (`FixedSplitStages`) of `Pruning.prunedAt`: `k` at the trial rates
(table `a`), `k'` at the trial `ξ` (table `b`), `h` at the trial caps (table `c`), aggregated into
uniform averages over the full `k`, `k'`, `h`.

**The sector assumption** (`SectorBound`): for every full `(k, k', h)` with `Ok k k' h`, the pruned
game with the clear family restricted to clean windows (`clearOff (regH a b)`) from the sector
`sectorAt a b c` of its restrictions is at most `Gv k k' h` times the sector's upper weight
`Wfull a b` plus a residual `cr` of that sector. `Gv` needs no congruence: every completion of a
sector bounds it (`tsum_le_avg_add`).

**The residual** `cr` (a function of the clear family and the substate) is only assumed to
disintegrate over the registry cuts avoided by the path, for clear families invariant off the
registry (`CrSplits`), and to decrease from `clear` to `clearOff` (`hmono`).

**Aggregation** (`level3`, `level2`, `level1`, `prunedAt_le_avg`): in a sector failing one of the
conditions needed for the next stage (a frozen overlap, an unclean `k'` window, more than `2^55`
exceptional labels), the pruned game is at most its weight, bounded by the stage's upper weight via
the zero-charge setup, and paid by `flag ¬Ok = 1` on every completion. Before the `h` split the
clear family is restricted to clean windows for a global surcharge `ε = 2^55 · limit p / 2^160`
times the weight (`prunedWith_clear_le`). The exceptional labels are bounded by a cardinal,
deterministically (`StaticOK`'s hit field, from `HCapLoad18`), not by a moment tail.

**With `StaticOK`** (`prunedAt_le_static`):
`prunedAt ≤ avg k, avg k', avg h, (flag ¬StaticOK + Gv) + 2^55 · limit p / 2^160 + cr clear entry`,
and `limit p ≤ 2^20`, so the surcharge is at most `2^-85` (`prunedAt_le_static'`).
-/

open Finset
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

/-! ## Averages over restrictions -/

section decomp

variable {D V : Type} [Fintype D] [DecidableEq D] [Fintype V] [Nonempty V]

/-- **A sum over the tables on `R` against averages over full tables.** If every full table `k`
bounds the term of its restriction by `|V|⁻¹ ^ #R · F k` plus a residual of the restriction, the sum
is at most `avg F` plus the summed residual. -/
theorem tsum_le_avg_add (R : Finset D) (S T' : (↥R → V) → ℝ≥0∞) (F : (D → V) → ℝ≥0∞)
    (h : ∀ k : D → V, S (fun x ↦ k x.1) ≤
      (Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card * F k + T' (fun x ↦ k x.1)) :
    ∑' a, S a ≤ avg F + ∑' a, T' a := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ R) (fun _ : D ↦ V)
  have hres (a : ↥R → V) (g : {x // x ∉ R} → V) : (fun x : ↥R ↦ e.symm (a, g) x.1) = a := by
    funext x
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left x.2]
  have hS (a : ↥R → V) : S a ≤ (Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card *
      avg (fun g : {x // x ∉ R} → V ↦ F (e.symm (a, g))) + T' a := by
    have hg (g : {x // x ∉ R} → V) := h (e.symm (a, g))
    simp only [hres] at hg
    calc S a = avg (fun _ : {x // x ∉ R} → V ↦ S a) := (avg_const _).symm
      _ ≤ avg (fun g ↦ (Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card * F (e.symm (a, g)) + T' a) :=
          avg_mono hg
      _ = _ := by rw [avg_add, avg_mul, avg_const]
  have hc : (Fintype.card (↥R → V) : ℝ≥0∞)⁻¹ = (Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, ENNReal.inv_pow]
  have hF : avg F = ∑' a, (Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card *
      avg (fun g : {x // x ∉ R} → V ↦ F (e.symm (a, g))) := by
    rw [← avg_equiv e.symm F, avg_prod, tsum_fintype]
    change (Fintype.card (↥R → V) : ℝ≥0∞)⁻¹ * ∑ a, avg (fun g ↦ F (e.symm (a, g))) = _
    rw [hc, Finset.mul_sum]
  calc ∑' a, S a ≤ ∑' a, ((Fintype.card V : ℝ≥0∞)⁻¹ ^ R.card *
        avg (fun g : {x // x ∉ R} → V ↦ F (e.symm (a, g))) + T' a) := tsum_le_tsum hS
    _ = _ := by rw [tsum_add, hF]

end decomp

/-! ## Tables on registries with empty parts -/

section empty

open StaticWave.Triple

/-- The table on the empty set. -/
def nilFn {W V : Type} : ↥(∅ : Finset W) → V := fun x ↦ absurd x.2 (Finset.notMem_empty _)

theorem tsum_empty_fun {W V : Type} (g : (↥(∅ : Finset W) → V) → ℝ≥0∞) : ∑' t, g t = g nilFn :=
  tsum_eq_single nilFn fun _t ht ↦ absurd (funext fun x ↦ absurd x.2 (Finset.notMem_empty _)) ht

variable {X Z : Type}

theorem tsum_regTab_k (R : Finset X) (g : RegTab ((∅, R, ∅) : Registry X Z) → ℝ≥0∞) :
    ∑' t, g t = ∑' a : ↥R → Z, g (nilFn, a, nilFn) := by
  rw [show (∑' t, g t) = ∑' t₁, ∑' t₂, g (t₁, t₂) from
    tsum_prod (f := fun t₁ t₂ ↦ g (t₁, t₂)), tsum_empty_fun]
  exact (tsum_prod (f := fun a t₃ ↦ g (nilFn, a, t₃))).trans
    (tsum_congr fun a ↦ tsum_empty_fun _)

theorem tsum_regTab_k' (R : Finset X) (g : RegTab ((∅, ∅, R) : Registry X Z) → ℝ≥0∞) :
    ∑' t, g t = ∑' b : ↥R → Z, g (nilFn, nilFn, b) := by
  rw [show (∑' t, g t) = ∑' t₁, ∑' t₂, g (t₁, t₂) from
    tsum_prod (f := fun t₁ t₂ ↦ g (t₁, t₂)), tsum_empty_fun]
  rw [show (∑' t₂, g (nilFn, t₂)) = ∑' t₂, ∑' t₃, g (nilFn, t₂, t₃) from
    tsum_prod (f := fun t₂ t₃ ↦ g (nilFn, t₂, t₃)), tsum_empty_fun]

theorem tsum_regTab_h (C : Finset Z) (g : RegTab ((C, ∅, ∅) : Registry X Z) → ℝ≥0∞) :
    ∑' t, g t = ∑' c : ↥C → X, g (c, nilFn, nilFn) := by
  rw [show (∑' t, g t) = ∑' t₁, ∑' t₂, g (t₁, t₂) from
    tsum_prod (f := fun t₁ t₂ ↦ g (t₁, t₂))]
  refine tsum_congr fun c ↦ ?_
  rw [show (∑' t₂, g (c, t₂)) = ∑' t₂, ∑' t₃, g (c, t₂, t₃) from
    tsum_prod (f := fun t₂ t₃ ↦ g (c, t₂, t₃)), tsum_empty_fun, tsum_empty_fun]

end empty

open StaticWave StaticWave.Triple StaticWave.GraphSigner _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped
  Private Paths Core GraphLabels Load Spec GraphRuntime.Staged GraphRuntime.Staged.Pruning
  QuantumBridge Security Security.GraphView Concrete leanSphincs.Quantum.Selection
open FixedTrial (trialRate trialXi trialCap mem_trials)

/-! ## Restrictions of full tables -/

section restrict

variable [Params] (A : PublicParameter) (data : PublicData) (π : Equiv.Perm (X × Z))

/-- The restriction of `k` to the trial rates. -/
def aOf (k : X → Z) : ↥(rates A data) → Z := fun x ↦ k x.1

/-- The restriction of `k'` to the trial `ξ` of the `k` sector `a`. -/
def bOf (a : ↥(rates A data) → Z) (k' : X → Z) : ↥(xis A data π a) → Z := fun x ↦ k' x.1

/-- The restriction of `h` to the trial caps of the `(k, k')` sector `(a, b)`. -/
def cOf (a : ↥(rates A data) → Z) (b : ↥(xis A data π a) → Z) (h : Z → X) :
    ↥(caps A data π a b) → X := fun z ↦ h z.1

theorem kOf_aOf (k : X → Z) {x : X} (hx : x ∈ rates A data) : kOf A data (aOf A data k) x = k x :=
  Sector.extendFn_of_mem _ hx

theorem trialXi_aOf (k : X → Z) {q : OtsKey × ℕ} (hq : q ∈ FixedTrial.trials) :
    trialXi A data π (kOf A data (aOf A data k)) q.1 q.2 = trialXi A data π k q.1 q.2 :=
  FixedTrial.trialXi_congr π (kOf_aOf A data k (trialRate_mem_rates hq))

theorem trialCap_aOf (k k' : X → Z) {q : OtsKey × ℕ} (hq : q ∈ FixedTrial.trials) :
    trialCap A data π (kOf A data (aOf A data k))
      (kOf' A data π (aOf A data k) (bOf A data π (aOf A data k) k')) q.1 q.2 =
      trialCap A data π k k' q.1 q.2 := by
  have hm : trialXi A data π k q.1 q.2 ∈ xis A data π (aOf A data k) := by
    rw [← trialXi_aOf A data π k hq]
    exact trialXi_mem_xis _ hq
  exact FixedTrial.trialCap_congr π (kOf_aOf A data k (trialRate_mem_rates hq))
    (Sector.extendFn_of_mem _ hm)

end restrict

/-! ## The stage cuts and their weights -/

section cuts

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)
  (A : @PublicParameter p.params) (data : @PublicData p.params)

/-- **(I)** The `k` cut of the table `a` on the rates. -/
noncomputable def cutK (a : ↥(@rates p.params A data) → Z) (ρ : SubState (U × Store p M)) :
    SubState (U × Store p M) :=
  letI := p.params
  Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK A data)
    (extend3 (regK A data) (nilFn, a, nilFn))) ρ

/-- **(II)** The `k'` cut of the table `b` on the `ξ` of `a`. -/
noncomputable def cutK' (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (ρ : SubState (U × Store p M)) : SubState (U × Store p M) :=
  letI := p.params
  Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regK' A data π a)
    (extend3 (regK' A data π a) (nilFn, nilFn, b'))) ρ

/-- **(III)** The `h` cut of the table `c` on the caps of `(a, b)`. -/
noncomputable def cutH (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (c : ↥(@caps p.params A data π a b') → X) (ρ : SubState (U × Store p M)) :
    SubState (U × Store p M) :=
  letI := p.params
  Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regH A data π a b')
    (extend3 (regH A data π a b') (c, nilFn, nilFn))) ρ

/-- **The `(a, b, c)` sector of the entry.** -/
noncomputable def sectorAt (a : ↥(@rates p.params A data) → Z)
    (b' : ↥(@xis p.params A data π a) → Z) (c : ↥(@caps p.params A data π a b') → X) :
    SubState (U × Store p M) :=
  cutH π p A data a b' c (cutK' π p A data a b' (cutK p A data a (entry π p P T y f m₀)))

/-- The upper weight of an `(a, b)` sector, for one table on the caps. -/
noncomputable def Wfull (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z) :
    ℝ≥0∞ :=
  (Fintype.card X : ℝ≥0∞)⁻¹ ^ (@caps p.params A data π a b').card *
    ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@rates p.params A data).card *
      (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@xis p.params A data π a).card)

/-- `sectorAt` is the sector of the combined registry. -/
theorem sectorAt_eq (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (c : ↥(@caps p.params A data π a b') → X) :
    letI := p.params
    sectorAt π p P T y f m₀ A data a b' c =
      Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) (regAll A data π a b')
        (Sector.extendFn _ c, Sector.extendFn _ a, Sector.extendFn _ b'))
        (entry π p P T y f m₀) := by
  let _ := p.params
  exact cut3_eq π p A data a b' _ _ _ _

theorem prunedWith_le_wt (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (ρ : SubState (U × Store p M)) :
    prunedWith π p P T y f us uv m₀ b G ρ ≤ Cut.wt ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  unfold prunedWith
  exact (Cut.pruned_payoff id (oracle p m₀) (world p T y f) (issue π p P T us)
    (judge π p P T y f uv) Won G MeasurableSpace.measurableSet_top (user π p P T y b)
    (fun _ ↦ none)).le ρ

theorem wt_le_one {A : Type} [Fintype A] (ρ : SubState A) : Cut.wt ρ ≤ 1 :=
  ENNReal.ofReal_le_one.2 ρ.trace_re_le_one

theorem decNoBot_cut2 (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z) :
    TotalDB.DecNoBot (cutK' π p A data a b' (cutK p A data a (entry π p P T y f m₀))).matrix :=
  decNoBot_cut3 _ (decNoBot_cut3 _ (decNoBot_entry π p P T y f m₀))

theorem wt_cutK_le (hK : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (a : ↥(@rates p.params A data) → Z) :
    Cut.wt (cutK p A data a (entry π p P T y f m₀)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@rates p.params A data).card := by
  let _ := p.params
  refine (wt_entry_le π p P T y f m₀ (regK A data) (pathOff_regK hK) _).trans_eq ?_
  simp only [Finset.card_empty, pow_zero, one_mul, mul_one]

theorem cut2_eq (a : ↥(@rates p.params A data) → Z) (b' : ↥(@xis p.params A data π a) → Z)
    (ρ : SubState (U × Store p M)) :
    letI := p.params
    cutK' π p A data a b' (cutK p A data a ρ) =
      Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M)
        ((∅, rates A data, xis A data π a) : Registry X Z)
        (Sector.extendFn ∅ nilFn, Sector.extendFn _ a, Sector.extendFn _ b')) ρ := by
  let _ := p.params
  unfold cutK' cutK
  rw [ecut_ecut (secSet3 _ (regK' A data π a) (extend3 (regK' A data π a) (nilFn, nilFn, b')))
    (secSet3 _ (regK A data) (extend3 (regK A data) (nilFn, a, nilFn)))
    (secSet3 (Finset (@Joint.Coord p.params) × M)
      ((∅, rates A data, xis A data π a) : Registry X Z)
      (Sector.extendFn ∅ nilFn, Sector.extendFn _ a, Sector.extendFn _ b')) fun s ↦ ?_]
  simp only [secSet3, SecEvent3, extend3, Set.mem_ofPred_eq, notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, and_true]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩

theorem wt_cut2_le (hK : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (a : ↥(@rates p.params A data) → Z)
    (hK' : letI := p.params; ¬FixedTrial.K'Hit (material p P T) π y f A data (kOf A data a))
    (b' : ↥(@xis p.params A data π a) → Z) :
    Cut.wt (cutK' π p A data a b' (cutK p A data a (entry π p P T y f m₀))) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@rates p.params A data).card *
        (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@xis p.params A data π a).card := by
  let _ := p.params
  rw [cut2_eq]
  have hp : PathOff ((∅, rates A data, xis A data π a) : Registry X Z) (material p P T) π y f :=
    fun r ↦ ⟨notMem_empty _, (pathOff_regK (π := π) (f := f) hK r).2.1,
      (pathOff_regK' (π := π) (f := f) a hK' r).2.2⟩
  refine (wt_entry_le π p P T y f m₀ _ hp _).trans_eq ?_
  simp only [Finset.card_empty, pow_zero, one_mul]

end cuts

/-! ## The aggregation -/

section levels

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)
  (A : @PublicParameter p.params) (data : @PublicData p.params)

/-- **The residual disintegrates** over every registry cut avoided by the path, for clear families
invariant off the registry. -/
def CrSplits (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) →
    SubState (U × Store p M) → ℝ≥0∞) : Prop :=
  ∀ (B : Registry X Z) (G : ∀ Q : QReg, Req → Word → Set (Q × Store p M)),
    (letI := p.params; PathOff B (material p P T) π y f) → (∀ Q m w, Invariant B (G Q m w)) →
    ∀ ρ : SubState (U × Store p M), TotalDB.DecNoBot ρ.matrix →
      ∑' t : RegTab B, cr G (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) B
        (extend3 B t)) ρ) ≤ cr G ρ

/-- **The sector assumption**: for every full `(k, k', h)` with `Ok`, the pruned game with clean
windows only from the sector of its restrictions is at most `Gv k k' h` times the sector's upper
weight, plus the residual of the sector. -/
def SectorBound (Ok : (X → Z) → (X → Z) → (Z → X) → Prop) (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) → SubState (U × Store p M) → ℝ≥0∞) :
    Prop :=
  letI := p.params
  ∀ k k' h, Ok k k' h →
    prunedWith π p P T y f us uv m₀ b
        (clearOff M π p P y f (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k')))
        (sectorAt π p P T y f m₀ A data (aOf A data k) (bOf A data π (aOf A data k) k')
          (cOf A data π (aOf A data k) (bOf A data π (aOf A data k) k') h)) ≤
      Gv k k' h * Wfull π p A data (aOf A data k) (bOf A data π (aOf A data k) k') +
        cr (clearOff M π p P y f (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k')))
          (sectorAt π p P T y f m₀ A data (aOf A data k) (bOf A data π (aOf A data k) k')
            (cOf A data π (aOf A data k) (bOf A data π (aOf A data k) k') h))

/-- At most `2^55` labels have a frozen cell on `B`. -/
def ExcBound (B : Registry X Z) : Prop :=
  ∃ E : Finset Lab, (∀ d, ¬LabOff π p P y f B d → d ∈ E) ∧ E.card ≤ 2 ^ 55

variable (Ok : (X → Z) → (X → Z) → (Z → X) → Prop) (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
  (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) → SubState (U × Store p M) → ℝ≥0∞)

theorem one_le_avg_of_bad {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℝ≥0∞) (h : ∀ i, 1 ≤ g i) :
    1 ≤ avg g :=
  (avg_const (T := ι) 1).symm.le.trans (avg_mono h)

theorem one_le_flag_add {Q : Prop} (hQ : ¬Q) (x ε : ℝ≥0∞) : 1 ≤ flag (¬Q) + x + ε := by
  rw [flag_true hQ, add_assoc]
  exact le_self_add

/-- **Level III**: an `(a, b)` sector without frozen overlaps and with at most `2^55` exceptional
labels. -/
theorem level3 (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b A data Ok Gv cr) (k k' : X → Z)
    (hK : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (hK' : letI := p.params;
      ¬FixedTrial.K'Hit (material p P T) π y f A data (kOf A data (aOf A data k)))
    (hH : letI := p.params; ¬FixedTrial.HHit (material p P T) π y f A data
      (kOf A data (aOf A data k)) (kOf' A data π (aOf A data k) (bOf A data π (aOf A data k) k')))
    (hexc : letI := p.params; ExcBound π p P y f
      (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k'))) :
    letI := p.params
    prunedWith π p P T y f us uv m₀ b (clear π p P y f M)
        (cutK' π p A data (aOf A data k) (bOf A data π (aOf A data k) k')
          (cutK p A data (aOf A data k) (entry π p P T y f m₀))) ≤
      ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@rates p.params A data).card *
        (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@xis p.params A data π (aOf A data k)).card) *
        avg (fun h ↦ flag (¬Ok k k' h) + Gv k k' h + 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)) +
      cr (clear π p P y f M)
        (cutK' π p A data (aOf A data k) (bOf A data π (aOf A data k) k')
          (cutK p A data (aOf A data k) (entry π p P T y f m₀))) := by
  let _ := p.params
  set a := aOf A data k with ha
  set b' := bOf A data π a k' with hb
  set ρ := cutK' π p A data a b' (cutK p A data a (entry π p P T y f m₀)) with hρdef
  set ε : ℝ≥0∞ := 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)
  set W2 : ℝ≥0∞ := (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (rates A data).card *
    (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (xis A data π a).card
  have hρ : TotalDB.DecNoBot ρ.matrix := decNoBot_cut2 π p P T y f m₀ A data a b'
  have hsplit : prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (regH A data π a b')) ρ =
      ∑' c, prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (regH A data π a b'))
        (cutH π p A data a b' c ρ) := by
    rw [split_h π p P T y f us uv m₀ b A data a b' hH _
      (clearOff_regH_invariant π p P y f A data a b') ρ hρ]
    exact tsum_regTab_h _ _
  have hcrH : ∑' c, cr (clearOff M π p P y f (regH A data π a b')) (cutH π p A data a b' c ρ) ≤
      cr (clearOff M π p P y f (regH A data π a b')) ρ := by
    have := hcr (regH A data π a b') (clearOff M π p P y f (regH A data π a b'))
      (pathOff_regH a b' hH) (clearOff_invariant π p P y f _) ρ hρ
    rwa [tsum_regTab_h] at this
  have hsec : ∑' c, prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (regH A data π a b'))
        (cutH π p A data a b' c ρ) ≤
      avg (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h)) +
        ∑' c, cr (clearOff M π p P y f (regH A data π a b')) (cutH π p A data a b' c ρ) := by
    refine tsum_le_avg_add (caps A data π a b')
      (fun c ↦ prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (regH A data π a b'))
        (cutH π p A data a b' c ρ))
      (fun c ↦ cr (clearOff M π p P y f (regH A data π a b')) (cutH π p A data a b' c ρ))
      (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h)) fun h ↦ ?_
    have hW : Wfull π p A data a b' = (Fintype.card X : ℝ≥0∞)⁻¹ ^ (caps A data π a b').card * W2 :=
      rfl
    by_cases hok : Ok k k' h
    · refine (hG k k' h hok).trans (add_le_add ?_ le_rfl)
      rw [hW, mul_comm (Gv k k' h), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self)
    · refine le_add_right ((prunedWith_le_wt π p P T y f us uv m₀ b _ _).trans ?_)
      refine (wt_cut3_le π p P T y f m₀ A data a b' hK hK' hH _ _ _).trans ?_
      rw [flag_true hok]
      exact mul_le_mul' le_rfl (le_mul_of_one_le_right' (le_self_add : (1 : ℝ≥0∞) ≤ 1 + Gv k k' h))
  calc prunedWith π p P T y f us uv m₀ b (clear π p P y f M) ρ
      ≤ prunedWith π p P T y f us uv m₀ b (clearOff M π p P y f (regH A data π a b')) ρ +
          ε * Cut.wt ρ :=
        prunedWith_clear_le π p P T y f us uv m₀ b _ hexc.choose hexc.choose_spec.1
          hexc.choose_spec.2 ρ
    _ ≤ (avg (fun h ↦ W2 * (flag (¬Ok k k' h) + Gv k k' h)) + cr (clear π p P y f M) ρ) +
          ε * W2 := by
        refine add_le_add ?_ (mul_le_mul' le_rfl (wt_cut2_le π p P T y f m₀ A data hK a hK' b'))
        rw [hsplit]
        exact hsec.trans (add_le_add le_rfl (hcrH.trans (hmono _ ρ)))
    _ = W2 * avg (fun h ↦ flag (¬Ok k k' h) + Gv k k' h + ε) + cr (clear π p P y f M) ρ := by
        rw [avg_mul, avg_add (fun h ↦ flag (¬Ok k k' h) + Gv k k' h) (fun _ ↦ ε), avg_const]
        ring

/-- **Level II**: a `k` sector without frozen `k'` overlap and with clean `k'` windows. -/
theorem level2 (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b A data Ok Gv cr) (k : X → Z)
    (hK : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (hK' : letI := p.params;
      ¬FixedTrial.K'Hit (material p P T) π y f A data (kOf A data (aOf A data k)))
    (hclean : letI := p.params; ∀ m w, Clean π p P y f (regK' A data π (aOf A data k)) m w)
    (hbad3 : ∀ k', (letI := p.params; FixedTrial.HHit (material p P T) π y f A data
      (kOf A data (aOf A data k)) (kOf' A data π (aOf A data k) (bOf A data π (aOf A data k) k')) ∨
      ¬ExcBound π p P y f
        (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k'))) →
      ∀ h, ¬Ok k k' h) :
    letI := p.params
    prunedWith π p P T y f us uv m₀ b (clear π p P y f M)
        (cutK p A data (aOf A data k) (entry π p P T y f m₀)) ≤
      (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (@rates p.params A data).card *
        avg (fun k' ↦ avg fun h ↦
          flag (¬Ok k k' h) + Gv k k' h + 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)) +
      cr (clear π p P y f M) (cutK p A data (aOf A data k) (entry π p P T y f m₀)) := by
  let _ := p.params
  set a := aOf A data k with ha
  set ρ := cutK p A data a (entry π p P T y f m₀) with hρdef
  set ε : ℝ≥0∞ := 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)
  have hρ : TotalDB.DecNoBot ρ.matrix := decNoBot_cut3 _ (decNoBot_entry π p P T y f m₀)
  have hsplit : prunedWith π p P T y f us uv m₀ b (clear π p P y f M) ρ =
      ∑' b', prunedWith π p P T y f us uv m₀ b (clear π p P y f M) (cutK' π p A data a b' ρ) := by
    rw [split_k' π p P T y f us uv m₀ b A data a hK' hclean ρ hρ]
    exact tsum_regTab_k' _ _
  have hcrK : ∑' b', cr (clear π p P y f M) (cutK' π p A data a b' ρ) ≤
      cr (clear π p P y f M) ρ := by
    have := hcr (regK' A data π a) (clear π p P y f M) (pathOff_regK' a hK')
      (fun _ m w ↦ clear_invariant π p P y f _ (hclean m w)) ρ hρ
    rwa [tsum_regTab_k'] at this
  rw [hsplit]
  refine (tsum_le_avg_add (xis A data π a)
    (fun b' ↦ prunedWith π p P T y f us uv m₀ b (clear π p P y f M) (cutK' π p A data a b' ρ))
    (fun b' ↦ cr (clear π p P y f M) (cutK' π p A data a b' ρ))
    (fun k' ↦ (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (rates A data).card *
      avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + ε) fun k' ↦ ?_).trans ?_
  · by_cases hbad : FixedTrial.HHit (material p P T) π y f A data
        (kOf A data a) (kOf' A data π a (bOf A data π a k')) ∨
        ¬ExcBound π p P y f (regH A data π a (bOf A data π a k'))
    · refine le_add_right ((prunedWith_le_wt π p P T y f us uv m₀ b _ _).trans
        ((wt_cut2_le π p P T y f m₀ A data hK a hK' _).trans ?_))
      have h1 : 1 ≤ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + ε :=
        one_le_avg_of_bad _ fun h ↦ one_le_flag_add (hbad3 k' hbad h) _ _
      calc (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (rates A data).card *
            (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (xis A data π a).card =
          (Fintype.card Z : ℝ≥0∞)⁻¹ ^ (xis A data π a).card *
            ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ (rates A data).card * 1) := by ring
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)
    · rw [not_or, not_not] at hbad
      refine (level3 π p P T y f us uv m₀ b A data Ok Gv cr hcr hmono hG k k' hK hK' hbad.1
        hbad.2).trans (add_le_add (le_of_eq ?_) le_rfl)
      ring
  · rw [avg_mul]
    exact add_le_add le_rfl hcrK

/-- **Level I**: the pruned game, if no frozen `k` row is a trial rate. -/
theorem level1 (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b A data Ok Gv cr)
    (hK : letI := p.params; ¬FixedTrial.KHit (material p P T) y A data)
    (hbad2 : ∀ k, (letI := p.params;
      FixedTrial.K'Hit (material p P T) π y f A data (kOf A data (aOf A data k)) ∨
        ¬∀ m w, Clean π p P y f (regK' A data π (aOf A data k)) m w) → ∀ k' h, ¬Ok k k' h)
    (hbad3 : ∀ k k', (letI := p.params; FixedTrial.HHit (material p P T) π y f A data
      (kOf A data (aOf A data k)) (kOf' A data π (aOf A data k) (bOf A data π (aOf A data k) k')) ∨
      ¬ExcBound π p P y f
        (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k'))) →
      ∀ h, ¬Ok k k' h) :
    prunedAt π p P T y f us uv m₀ b ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦
        flag (¬Ok k k' h) + Gv k k' h + 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)) +
      cr (clear π p P y f M) (entry π p P T y f m₀) := by
  let _ := p.params
  set ε : ℝ≥0∞ := 2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹)
  have hcrK : ∑' a, cr (clear π p P y f M) (cutK p A data a (entry π p P T y f m₀)) ≤
      cr (clear π p P y f M) (entry π p P T y f m₀) := by
    have := hcr (regK A data) (clear π p P y f M) (pathOff_regK hK)
      (fun _ m w ↦ clear_invariant π p P y f _ (clean_regK π p P y f A data m w)) _
      (decNoBot_entry π p P T y f m₀)
    rwa [tsum_regTab_k] at this
  rw [split_k π p P T y f us uv m₀ b A data hK, tsum_regTab_k]
  refine (tsum_le_avg_add (rates A data)
    (fun a ↦ prunedWith π p P T y f us uv m₀ b (clear π p P y f M)
      (cutK p A data a (entry π p P T y f m₀)))
    (fun a ↦ cr (clear π p P y f M) (cutK p A data a (entry π p P T y f m₀)))
    (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h + ε) fun k ↦ ?_).trans
    (add_le_add le_rfl hcrK)
  by_cases hbad : FixedTrial.K'Hit (material p P T) π y f A data (kOf A data (aOf A data k)) ∨
      ¬∀ m w, Clean π p P y f (regK' A data π (aOf A data k)) m w
  · refine le_add_right ((prunedWith_le_wt π p P T y f us uv m₀ b _ _).trans
      ((wt_cutK_le π p P T y f m₀ A data hK _).trans ?_))
    exact le_mul_of_one_le_right' (one_le_avg_of_bad _ fun k' ↦ one_le_avg_of_bad _ fun h ↦
      one_le_flag_add (hbad2 k hbad k' h) _ _)
  · rw [not_or, not_not] at hbad
    exact level2 π p P T y f us uv m₀ b A data Ok Gv cr hcr hmono hG k hK hbad.1 hbad.2 (hbad3 k)

theorem avg3_add_const {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (g : α → β → γ → ℝ≥0∞) (ε : ℝ≥0∞) :
    avg (fun x ↦ avg fun y ↦ avg fun z ↦ g x y z + ε) =
      avg (fun x ↦ avg fun y ↦ avg fun z ↦ g x y z) + ε := by
  simp only [avg_add, avg_const]

/-- **The aggregated bound** for any static predicate `Ok` failing on the sectors excluded by the
stages. -/
theorem prunedAt_le_avg (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b A data Ok Gv cr)
    (hbad1 : (letI := p.params; FixedTrial.KHit (material p P T) y A data) →
      ∀ k k' h, ¬Ok k k' h)
    (hbad2 : ∀ k, (letI := p.params;
      FixedTrial.K'Hit (material p P T) π y f A data (kOf A data (aOf A data k)) ∨
        ¬∀ m w, Clean π p P y f (regK' A data π (aOf A data k)) m w) → ∀ k' h, ¬Ok k k' h)
    (hbad3 : ∀ k k', (letI := p.params; FixedTrial.HHit (material p P T) π y f A data
      (kOf A data (aOf A data k)) (kOf' A data π (aOf A data k) (bOf A data π (aOf A data k) k')) ∨
      ¬ExcBound π p P y f
        (regH A data π (aOf A data k) (bOf A data π (aOf A data k) k'))) →
      ∀ h, ¬Ok k k' h) :
    prunedAt π p P T y f us uv m₀ b ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h) +
        2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹) +
        cr (clear π p P y f M) (entry π p P T y f m₀) := by
  let _ := p.params
  by_cases hK : FixedTrial.KHit (material p P T) y A data
  · refine le_add_right (le_add_right ?_)
    rw [prunedAt_eq]
    refine (prunedWith_le_wt π p P T y f us uv m₀ b _ _).trans ((wt_le_one _).trans ?_)
    exact one_le_avg_of_bad _ fun k ↦ one_le_avg_of_bad _ fun k' ↦ one_le_avg_of_bad _ fun h ↦ by
      rw [flag_true (hbad1 hK k k' h)]
      exact le_self_add
  · refine (level1 π p P T y f us uv m₀ b A data Ok Gv cr hcr hmono hG hK hbad2 hbad3).trans
      (le_of_eq ?_)
    rw [avg3_add_const]

end levels

/-! ## The static package -/

section static

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- The public parameter of the material. -/
noncomputable abbrev pubA : @PublicParameter p.params :=
  letI := p.params
  (material p P T).P

/-- The graph data of the material at `y`. -/
noncomputable abbrev pubD : @PublicData p.params :=
  letI := p.params
  GraphView.publicData (lab (material p P T) y)

theorem not_clean_digK' (k : X → Z)
    (h : letI := p.params;
      ¬∀ m w, Clean π p P y f (regK' (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)) m w) :
    letI := p.params
    FixedTrial.DigK' (pubA p P T) (pubD p P T y) π k P.toList (rootBytes p y) (keys f).1 := by
  let _ := p.params
  simp only [not_forall] at h
  obtain ⟨m, w, hw⟩ := h
  unfold Clean at hw
  simp only [not_forall] at hw
  obtain ⟨d, _, hn⟩ := hw
  have hx : rateOut (keys f).1 π (hmIn P.toList (rootBytes p y) d) ∈
      xis (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) := by
    by_contra hx
    exact hn ⟨notMem_empty _, notMem_empty _, hx⟩
  obtain ⟨q, hq, he⟩ := mem_image.1 hx
  exact ⟨q, hq, d, (trialXi_aOf _ _ π k hq).symm.trans he⟩

theorem labOff_hits (k k' : X → Z) (d : Lab)
    (hn : letI := p.params; ¬LabOff π p P y f (regH (pubA p P T) (pubD p P T y) π
      (aOf (pubA p P T) (pubD p P T y) k)
      (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k')) d) :
    letI := p.params
    ∃ q ∈ FixedTrial.trials, capCell (keys f).1 (keys f).2 π (hmIn P.toList (rootBytes p y) d) =
      trialCap (pubA p P T) (pubD p P T y) π k k' q.1 q.2 := by
  let _ := p.params
  have hc : capCell (keys f).1 (keys f).2 π (hmIn P.toList (rootBytes p y) d) ∈
      caps (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k)
        (bOf (pubA p P T) (pubD p P T y) π (aOf (pubA p P T) (pubD p P T y) k) k') := by
    by_contra hc
    exact hn ⟨hc, notMem_empty _, notMem_empty _⟩
  obtain ⟨q, hq, he⟩ := mem_image.1 hc
  exact ⟨q, hq, he.symm.trans (trialCap_aOf _ _ π k k' hq)⟩

/-- **The static sector bound of the QRPM pruned game.** Given the sector assumption at any
`Ok` implying `StaticOK`, and the residual disintegrating over the stage cuts and decreasing to clean windows,
`prunedAt ≤ avg k, avg k', avg h, (flag ¬Ok + Gv) + 2^55 · limit p / 2^160 + cr clear entry`. -/
theorem prunedAt_le_static (Ok : (X → Z) → (X → Z) → (Z → X) → Prop)
    (hOk : ∀ k k' h, Ok k k' h → FixedTrial.StaticOK π p P T y f k k' h)
    (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) → SubState (U × Store p M) → ℝ≥0∞)
    (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b (pubA p P T) (pubD p P T y) Ok Gv cr) :
    prunedAt π p P T y f us uv m₀ b ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h) +
        2 ^ 55 * (Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹) +
        cr (clear π p P y f M) (entry π p P T y f m₀) := by
  let _ := p.params
  refine prunedAt_le_avg π p P T y f us uv m₀ b (pubA p P T) (pubD p P T y)
    Ok Gv cr hcr hmono hG (fun hK k k' h ho ↦ (hOk k k' h ho).1 hK)
    (fun k hk k' h ho ↦ ?_) (fun k k' hk h ho ↦ ?_)
  · have hs := hOk k k' h ho
    rcases hk with hk | hk
    · obtain ⟨q, hq, r, he⟩ := hk
      exact hs.2.1 ⟨q, hq, r, (trialXi_aOf _ _ π k hq).symm.trans he⟩
    · exact hs.2.2.2.2.2.2.1 (not_clean_digK' π p P T y f k hk)
  · have hs := hOk k k' h ho
    rcases hk with hk | hk
    · obtain ⟨q, hq, r, he⟩ := hk
      exact hs.2.2.1 ⟨q, hq, r, (trialCap_aOf _ _ π k k' hq).symm.trans he⟩
    · have h8 := hs.2.2.2.2.2.2.2
      refine hk ⟨_, fun d hn ↦ ?_, h8⟩
      simpa [FixedTrial.hits] using labOff_hits π p P T y f k k' d hn

/-- With `limit p ≤ 2^20`: the surcharge is at most `2^55 · 2^20 / 2^160 = 2^-85`. -/
theorem prunedAt_le_static' (Ok : (X → Z) → (X → Z) → (Z → X) → Prop)
    (hOk : ∀ k k' h, Ok k k' h → FixedTrial.StaticOK π p P T y f k k' h)
    (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (cr : (∀ Q : QReg, Req → Word → Set (Q × Store p M)) → SubState (U × Store p M) → ℝ≥0∞)
    (hcr : CrSplits π p P T y f cr)
    (hmono : ∀ (B : Registry X Z) ρ, cr (clearOff M π p P y f B) ρ ≤ cr (clear π p P y f M) ρ)
    (hG : SectorBound π p P T y f us uv m₀ b (pubA p P T) (pubD p P T y) Ok Gv cr) :
    prunedAt π p P T y f us uv m₀ b ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok k k' h) + Gv k k' h) +
        2 ^ 55 * ((2 : ℝ≥0∞) ^ 20 * ((2 : ℝ≥0∞) ^ 160)⁻¹) +
        cr (clear π p P y f M) (entry π p P T y f m₀) := by
  refine (prunedAt_le_static π p P T y f us uv m₀ b Ok hOk Gv cr hcr hmono hG).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl))) le_rfl)
  have : Stopped.limit p ≤ 2 ^ 20 := by cases p <;> simp [Stopped.limit]
  exact_mod_cast this

end static

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
