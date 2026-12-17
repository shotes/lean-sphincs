module

public import Proof.Qrpm.Assembly.ScanTarget
public import Proof.Qrpm.Assembly.TrialCross
public import Proof.Qrpm.Assembly.ShadowLedger
public import Proof.Qrpm.Assembly.ShadowWorld
public import Proof.Qrpm.Assembly.RoomGrade
public import Proof.Qrpm.Assembly.SkeletonStart
public import Proof.Quantum.Read.CellK

@[expose] public section

/-!
# The `k` and `k'` crossings of the shadow ledger event

A fresh read of a `k` (resp. `k'`) cell `x` brings into an event `E` from outside it, summed over
all its outcomes, at most `c / |Z|` of the weight, where `c` bounds the number of values of the
cell that put a supported state into `E` (`tsum_diag_qK_le`, `tsum_diag_qK'_le`). This is the
exact read Kraus family against an arbitrary workspace: the mass of `E` after the read depends on
the reduced state on the register only (`diagMass_fst_eq`, `traceRight_amplify_conj`), and on the
register the flip cost of the cell read (`flipCost_readK_le`) is the count over `|Z|`.

For the shadow ledger event `Book.bad` the count is the excluded set `exclK` / `exclK'` of
`ScanTarget` (`card_filter_updK_le`, `card_filter_updK'_le`), below `capK`, `capK'` at
`dbGrade F ≤ 2^80` (the initial hardwire) and live grade `≤ 2^72`: hence `Trial.CrossK` and
`Trial.CrossK'` with `η = 2^-240` (`crossK_bad`, `crossK'_bad`, and the `Prepared` forms).
-/

namespace leanSphincs.QuantumGame.Qrpm.ScanTarget

open Matrix StaticWave StaticWave.Cut _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Live QuantumBridge
  Trial
open scoped Kronecker ENNReal ComplexOrder

/-- A filter of `univ` grows with its predicate, with every instance taken from the filters. -/
theorem card_filter_le_of_imp {γ : Type} {_ : Fintype γ} {P Q : γ → Prop} {_ : DecidablePred P}
    {_ : DecidablePred Q} (h : ∀ a, P a → Q a) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact h a ha

/-! ## Diagonal masses through partial traces -/

theorem diagMass_fst_eq {α W : Type} [Fintype α] [Fintype W] (S : Set α)
    {ρ : Matrix (α × W) (α × W) ℂ} (hρ : ρ.PosSemidef) :
    diagMass {a : α × W | a.1 ∈ S} ρ = diagMass S (MatrixMap.traceRight α W ρ) := by
  unfold diagMass
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha, MatrixMap.traceRight_apply, Complex.re_sum,
      ENNReal.ofReal_sum_of_nonneg fun e _ ↦
        (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (a, e)))).1]
    exact Finset.sum_congr rfl fun e _ ↦
      Set.indicator_of_mem (show (a, e) ∈ {b : α × W | b.1 ∈ S} from ha) _
  · rw [Set.indicator_of_notMem ha]
    exact Finset.sum_eq_zero fun e _ ↦
      Set.indicator_of_notMem (show (a, e) ∉ {b : α × W | b.1 ∈ S} from ha) _

theorem traceRight_amplify_conj {α W : Type} [Fintype α] [DecidableEq α] [Fintype W]
    [DecidableEq W] (K : Matrix α α ℂ) (τ : Matrix (α × W) (α × W) ℂ) :
    MatrixMap.traceRight α W ((MatrixMap.conj K).amplify W τ) =
      MatrixMap.conj K (MatrixMap.traceRight α W τ) := by
  have h := LinearMap.congr_fun (MatrixMap.traceRight_comp_amplify (R := W) (MatrixMap.conj K)) τ
  rwa [LinearMap.comp_apply, LinearMap.comp_apply] at h

section potential

variable {X₀ Z₀ N M₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype M₀] [DecidableEq M₀] [Fintype N] [DecidableEq N]

theorem one_kronecker_hwProjector_eq (C : Set (HwReg X₀ Z₀ M₀)) [DecidablePred (· ∈ C)] :
    (1 : Matrix N N ℂ) ⊗ₖ hwProjector C = setProj {a : N × HwReg X₀ Z₀ M₀ | a.2 ∈ C} := by
  rw [hwProjector, one_kronecker_labelProjector, labelProjector, setProj]
  congr 1
  funext a
  by_cases h : a.2 ∈ C <;> simp [h]

theorem potential_hwProjector_eq (C : Set (HwReg X₀ Z₀ M₀)) [DecidablePred (· ∈ C)]
    (τ : Matrix (N × HwReg X₀ Z₀ M₀) (N × HwReg X₀ Z₀ M₀) ℂ) :
    QuantumRuntime.potential (hwProjector C) τ =
      ENNReal.ofReal (setProj {a : N × HwReg X₀ Z₀ M₀ | a.2 ∈ C} * τ).trace.re := by
  rw [QuantumRuntime.potential, MatrixMap.amplifyLeft_conj, one_kronecker_hwProjector_eq,
    MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self]

end potential

/-! ## Fresh `k` and `k'` reads against an arbitrary workspace -/

section reads

variable {X₀ Z₀ S M : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀]
  [Nonempty X₀] [Nonempty Z₀] (m₀ : Finset S × M) {A : QReg}

local notation "St" => Live.State X₀ Z₀ S M

/-- The input of a read, relabelled as the port register beside the held register. -/
noncomputable def inMat (c : HwRead X₀ Z₀ (Finset S × M)) (σ : SubState (A × St)) :
    Matrix ((Unit × St) × A) ((Unit × St) × A) ℂ :=
  (SubInstrument.relabel (queryEquivIn (rsplit c A) St)).branch () σ.matrix

/-- The reduced register state of the input of a read. -/
noncomputable def redIn (c : HwRead X₀ Z₀ (Finset S × M)) (σ : SubState (A × St)) :
    Matrix (Unit × St) (Unit × St) ℂ :=
  MatrixMap.traceRight (Unit × St) A (inMat c σ)

theorem posSemidef_inMat (c : HwRead X₀ Z₀ (Finset S × M)) (σ : SubState (A × St)) :
    (inMat c σ).PosSemidef :=
  (SubInstrument.relabel (queryEquivIn (rsplit c A) St)).posSemidef_branch_apply () σ.posSemidef

theorem posSemidef_redIn (c : HwRead X₀ Z₀ (Finset S × M)) (σ : SubState (A × St)) :
    (redIn c σ).PosSemidef :=
  (posSemidef_inMat c σ).traceRight

theorem trace_redIn (c : HwRead X₀ Z₀ (Finset S × M)) (σ : SubState (A × St)) :
    (redIn c σ).trace = σ.matrix.trace :=
  (MatrixMap.trace_traceRight _).trans (SubInstrument.trace_relabel_branch_apply _ _)

theorem supp_redIn (c : HwRead X₀ Z₀ (Finset S × M)) {R : Set St} {σ : SubState (A × St)}
    (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    QuerySupportedOn (fun q : Unit × St ↦ q.2) R (redIn c σ) := by
  have h₁ : QuerySupportedOn (fun a : (Unit × St) × A ↦ a.1.2) R (inMat c σ) :=
    (hσ.branch_relabel (queryEquivIn (rsplit c A) St)).imp
      (q' := fun a : (Unit × St) × A ↦ a.1.2) (S' := R) fun a ha ↦ by
        obtain ⟨_, rfl⟩ := (queryEquivIn (rsplit c A) St).surjective a
        rwa [Function.comp_apply, Equiv.symm_apply_apply] at ha
  intro a b hab
  rw [redIn, MatrixMap.traceRight_apply] at hab
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  exact h₁ _ _ he

open scoped Classical in
/-- **The mass of an event after a read is the potential of the reduced state after it.** -/
theorem diag_qpost_eq (c : HwRead X₀ Z₀ (Finset S × M)) (E : Set St) (σ : SubState (A × St))
    (r : c.Result) :
    diagMass {a | a.2 ∈ E} (qpost m₀ c σ r).matrix =
      QuantumRuntime.potential (hwProjector E) (MatrixMap.conj (hwReadKraus c r) (redIn c σ)) := by
  have hK := Live.posSemidef_amplify_conj (E := A) (hwReadKraus c r) (posSemidef_inMat c σ)
  have hc : (MatrixMap.conj (hwReadKraus c r) (redIn c σ)).PosSemidef := by
    rw [MatrixMap.conj_apply]
    exact (posSemidef_redIn c σ).mul_mul_conjTranspose_same _
  rw [potential_hwProjector_eq, ofReal_trace_setProj_mul _ hc, redIn, ← traceRight_amplify_conj,
    ← diagMass_fst_eq _ hK, qpost_matrix, diag_relabel]
  rfl

open scoped Classical in
/-- An event off the support of the reduced state has potential `0`. -/
theorem potential_redIn_eq_zero (c : HwRead X₀ Z₀ (Finset S × M)) {E R : Set St}
    (hRE : ∀ s ∈ R, s ∉ E) {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    QuantumRuntime.potential (hwProjector E) (redIn c σ) = 0 := by
  rw [potential_hwProjector_eq, ofReal_trace_setProj_mul _ (posSemidef_redIn c σ)]
  unfold diagMass
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  by_cases hq : q ∈ {a : Unit × St | a.2 ∈ E}
  · rw [Set.indicator_of_mem hq]
    by_cases h0 : redIn c σ q q = 0
    · simp [h0]
    · exact absurd hq (hRE _ (supp_redIn c hσ q q h0).1)
  · exact Set.indicator_of_notMem hq _

open scoped Classical in
theorem trace_readPs_redIn_eq_zero (c : HwRead X₀ Z₀ (Finset S × M)) {R : Set St}
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    (readPs (· ∈ R) * redIn c σ).trace = 0 := by
  rw [readPs, Matrix.trace]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [Matrix.diag_apply, diagonal_mul]
  by_cases h0 : redIn c σ q q = 0
  · rw [h0, mul_zero]
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd (supp_redIn c hσ q q h0).1 h), zero_mul]

open scoped Classical in
/-- The count term of a cell read on the support: at most `c / |Z|` of the weight. -/
theorem ofReal_count_le (c₀ : HwRead X₀ Z₀ (Finset S × M)) {R E : Set St} (c : ℕ)
    (σ : SubState (A × St)) :
    ENNReal.ofReal (∑ q, if q.2 ∈ R ∧ q.2 ∉ E then
        ((fun _ ↦ c : St → ℕ) q.2 : ℝ) / Fintype.card Z₀ * (redIn c₀ σ q q).re else 0) ≤
      (c : ℝ≥0∞) / Fintype.card Z₀ * wt σ := by
  have hN : (0 : ℝ) < Fintype.card Z₀ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : (∑ q, if q.2 ∈ R ∧ q.2 ∉ E then
      ((fun _ ↦ c : St → ℕ) q.2 : ℝ) / Fintype.card Z₀ * (redIn c₀ σ q q).re else 0) ≤
      (c : ℝ) / Fintype.card Z₀ * (redIn c₀ σ).trace.re := by
    rw [Matrix.trace, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le)
        (Complex.nonneg_iff.1 ((posSemidef_redIn c₀ σ).diag_nonneg (i := q))).1
  refine (ENNReal.ofReal_le_ofReal hsum).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _) hN.le), ENNReal.ofReal_div_of_pos hN,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, trace_redIn]
  rfl

open scoped Classical in
/-- **A fresh `k` read enters `E` with at most `c / |Z|` of the weight**, against any workspace,
when on the support `R` (fresh at `x`, off `E`) at most `c` values of the cell enter `E`. -/
theorem tsum_diag_readK_le (E : Set St) (x : X₀) (u : Finset S × M → Option Z₀ → Finset S × M)
    (hu : ∀ m o, u m o = m) (R : Set St) (c : ℕ)
    (hR : ∀ s ∈ R, Fresh false x s) (hRE : ∀ s ∈ R, s ∉ E)
    (hcnt : ∀ s ∈ R, (Finset.univ.filter fun b : Z₀ ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈ E).card ≤ c)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ E} (qpost m₀ (.readK x u) σ r).matrix ≤
      (c : ℝ≥0∞) / Fintype.card Z₀ * wt σ := by
  have hF := flipCost_readK_le x E u hu (· ∈ R) (fun _ ↦ c)
    (fun s hs ↦ by simpa [Fresh] using hR s hs) (fun s hs _ ↦ by convert hcnt s hs)
    (fun s _ hs hE ↦ absurd hE (hRE s hs)) (posSemidef_redIn (.readK x u) σ)
  calc ∑' r, diagMass {a | a.2 ∈ E} (qpost m₀ (.readK x u) σ r).matrix
      = ∑' r, QuantumRuntime.potential (hwProjector E)
          (MatrixMap.conj (hwReadKraus (.readK x u) r) (redIn (.readK x u) σ)) :=
        tsum_congr fun r ↦ diag_qpost_eq m₀ (.readK x u) E σ r
    _ ≤ QuantumRuntime.potential (hwProjector E) (redIn (.readK x u) σ) +
          flipCost E (hwReadKraus (.readK x u)) (readPs (· ∈ R)) (redIn (.readK x u) σ) :=
        potential_hwReadKraus_le E (fun _ ↦ readPs (· ∈ R)) (fun _ ↦ (readPs_proj _).1)
          (fun _ ↦ (readPs_proj _).2) (.readK x u) _ (posSemidef_redIn _ σ)
    _ ≤ _ := by
        rw [potential_redIn_eq_zero _ hRE hσ, zero_add]
        refine hF.trans ?_
        simp only [trace_readPs_redIn_eq_zero _ hσ, Complex.zero_re, ENNReal.ofReal_zero,
          mul_zero, add_zero, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)]
        exact ofReal_count_le _ c σ

open scoped Classical in
/-- **A fresh `k'` read enters `E` with at most `c / |Z|` of the weight.** -/
theorem tsum_diag_readK'_le (E : Set St) (x : X₀) (u : Finset S × M → Option Z₀ → Finset S × M)
    (hu : ∀ m o, u m o = m) (R : Set St) (c : ℕ)
    (hR : ∀ s ∈ R, Fresh true x s) (hRE : ∀ s ∈ R, s ∉ E)
    (hcnt : ∀ s ∈ R, (Finset.univ.filter fun b : Z₀ ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈ E).card ≤ c)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ E} (qpost m₀ (.readK' x u) σ r).matrix ≤
      (c : ℝ≥0∞) / Fintype.card Z₀ * wt σ := by
  have hF := flipCost_readK'_le x E u hu (· ∈ R) (fun _ ↦ c)
    (fun s hs ↦ by simpa [Fresh] using hR s hs) (fun s hs _ ↦ by convert hcnt s hs)
    (fun s _ hs hE ↦ absurd hE (hRE s hs)) (posSemidef_redIn (.readK' x u) σ)
  calc ∑' r, diagMass {a | a.2 ∈ E} (qpost m₀ (.readK' x u) σ r).matrix
      = ∑' r, QuantumRuntime.potential (hwProjector E)
          (MatrixMap.conj (hwReadKraus (.readK' x u) r) (redIn (.readK' x u) σ)) :=
        tsum_congr fun r ↦ diag_qpost_eq m₀ (.readK' x u) E σ r
    _ ≤ QuantumRuntime.potential (hwProjector E) (redIn (.readK' x u) σ) +
          flipCost E (hwReadKraus (.readK' x u)) (readPs (· ∈ R)) (redIn (.readK' x u) σ) :=
        potential_hwReadKraus_le E (fun _ ↦ readPs (· ∈ R)) (fun _ ↦ (readPs_proj _).1)
          (fun _ ↦ (readPs_proj _).2) (.readK' x u) _ (posSemidef_redIn _ σ)
    _ ≤ _ := by
        rw [potential_redIn_eq_zero _ hRE hσ, zero_add]
        refine hF.trans ?_
        simp only [trace_readPs_redIn_eq_zero _ hσ, Complex.zero_re, ENNReal.ofReal_zero,
          mul_zero, add_zero, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)]
        exact ofReal_count_le _ c σ

end reads

section keccak

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) {A : QReg}

local notation "St" => Live.State X Z S M

open scoped Classical in
/-- `tsum_diag_readK_le` for the `k` read of a digest call. -/
theorem tsum_diag_qK_le (E : Set St) (x : X) (R : Set St) (c : ℕ)
    (hR : ∀ s ∈ R, Fresh false x s) (hRE : ∀ s ∈ R, s ∉ E)
    (hcnt : ∀ s ∈ R, (Finset.univ.filter fun b : Z ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈ E).card ≤ c)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ E} (qK m₀ x σ r).matrix ≤ (c : ℝ≥0∞) / Fintype.card Z * wt σ :=
  tsum_diag_readK_le m₀ E x (fun m o ↦ (m.1, Core.keepR m.2 o)) (fun _ _ ↦ rfl) R c hR hRE hcnt hσ

open scoped Classical in
/-- `tsum_diag_readK'_le` for the `k'` read of a digest call. -/
theorem tsum_diag_qK'_le (E : Set St) (x : X) (R : Set St) (c : ℕ)
    (hR : ∀ s ∈ R, Fresh true x s) (hRE : ∀ s ∈ R, s ∉ E)
    (hcnt : ∀ s ∈ R, (Finset.univ.filter fun b : Z ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈ E).card ≤ c)
    {σ : SubState (A × St)} (hσ : QuerySupportedOn Prod.snd R σ.matrix) :
    ∑' r, diagMass {a | a.2 ∈ E} (qK' m₀ x σ r).matrix ≤ (c : ℝ≥0∞) / Fintype.card Z * wt σ :=
  tsum_diag_readK'_le m₀ E x (fun m o ↦ (m.1, Core.keepR m.2 o)) (fun _ _ ↦ rfl) R c hR hRE hcnt hσ

end keccak

/-! ## The counts of the shadow event -/

/-- The `k` count cap at union sizes `2^80 + 2^72`. -/
def capK : ℕ :=
  2 * ((2 ^ 80 + 2 ^ 72 + 1) * ((2 ^ 80 + 2 ^ 72 + 1) * (2 ^ 80 + 2 ^ 72) + 2 * (2 ^ 80 + 2 ^ 72)) *
    18)

/-- The `k'` count cap at union sizes `2^80 + 2^72`. -/
def capK' : ℕ :=
  2 * ((2 ^ 80 + 2 ^ 72 + 1) + (2 ^ 80 + 2 ^ 72) *
    ((2 ^ 80 + 2 ^ 72 + 1) * (2 ^ 80 + 2 ^ 72) + (2 ^ 80 + 2 ^ 72) + 1) * 18 +
      (2 ^ 80 + 2 ^ 72) * (2 ^ 80 + 2 ^ 72) * 18 + (2 ^ 80 + 2 ^ 72))

open Shadow
open _root_.Quantum.Qrom (Bits)

variable [Params] {M : Type} {π : Equiv.Perm (KeccakRate × KeccakCapacity)} {N : ℕ}
  {F : Hw KeccakRate KeccakCapacity} {str : List KeccakRate → Option (Bits 160)}
  {cov : List KeccakRate → Bool} {d : Multiset Security.ForsPrice.View}

theorem capK_frac : (capK : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 240 : ℝ≥0∞)⁻¹ :=
  frac_le_of_card_le le_rfl (by unfold capK; decide +kernel)

theorem capK'_frac : (capK' : ℝ≥0∞) / Fintype.card KeccakCapacity ≤ (2 ^ 240 : ℝ≥0∞)⁻¹ :=
  frac_le_of_card_le le_rfl (by unfold capK'; decide +kernel)

open scoped Classical in
/-- **The `k` count of the shadow event** at `dbGrade F ≤ 2^80`, `dbGrade D ≤ 2^72`. -/
theorem card_filter_updK_le (hπ : PermGood π 18) {s : HwReg KeccakRate KeccakCapacity M}
    (hs : s ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : s.1.2.1 x = none) (hFg : dbGrade F ≤ 2 ^ 80) (hDg : dbGrade s.1 ≤ 2 ^ 72) :
    (Finset.univ.filter fun b : KeccakCapacity ↦
      ((s.1.1, Function.update s.1.2.1 x (some b), s.1.2.2), s.2.1, s.2.2) ∈
        shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d).card ≤ capK := by
  obtain ⟨D, W, m⟩ := s
  have hc := card_exclK_le hπ (D := D) (W := W) (m := m) hs hx (t := 2 ^ 80 + 2 ^ 72)
    ((size_union_k_le F D).trans (add_le_add hFg hDg))
    ((size_union_k'_le F D).trans (add_le_add hFg hDg))
  refine (card_filter_le_of_imp
    (Q := fun y ↦ KeyBad π N F str cov d (union F (D.1, Function.update D.2.1 x (some y), D.2.2))) fun b hb ↦ ?_).trans hc
  exact mem_shadowBad_iff_keyBad.1 hb

open scoped Classical in
/-- **The `k'` count of the shadow event** at `dbGrade F ≤ 2^80`, `dbGrade D ≤ 2^72`. -/
theorem card_filter_updK'_le (hπ : PermGood π 18) {s : HwReg KeccakRate KeccakCapacity M}
    (hs : s ∉ shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d) {x : KeccakRate}
    (hx : s.1.2.2 x = none) (hFg : dbGrade F ≤ 2 ^ 80) (hDg : dbGrade s.1 ≤ 2 ^ 72) :
    (Finset.univ.filter fun b : KeccakCapacity ↦
      ((s.1.1, s.1.2.1, Function.update s.1.2.2 x (some b)), s.2.1, s.2.2) ∈
        shadowBad π N F (fun _ _ ↦ str) (fun _ _ ↦ cov) d).card ≤ capK' := by
  obtain ⟨D, W, m⟩ := s
  have hc := card_exclK'_le hπ (D := D) (W := W) (m := m) hs hx (t := 2 ^ 80 + 2 ^ 72)
    ((size_union_h_le F D).trans (add_le_add hFg hDg))
    ((size_union_k_le F D).trans (add_le_add hFg hDg))
    ((size_union_k'_le F D).trans (add_le_add hFg hDg))
  refine (card_filter_le_of_imp
    (Q := fun y ↦ KeyBad π N F str cov d (union F (D.1, D.2.1, Function.update D.2.2 x (some y)))) fun b hb ↦ ?_).trans hc
  exact mem_shadowBad_iff_keyBad.1 hb

end leanSphincs.QuantumGame.Qrpm.ScanTarget

/-! ## `CrossK` and `CrossK'` for the shadow ledger event -/

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security Security.GraphView Concrete
  Paths Core GraphLabels _root_.Quantum _root_.Quantum.Sponge leanSphincs.Quantum.Selection
  Qrom.Assembly.Commit Live Trial ScanTarget
open GraphRuntime.Staged.Pruning (Prepared)
open scoped Classical ENNReal

variable {M : Type} [Fintype M] [DecidableEq M] {π : Equiv.Perm (X × Z)} {p : Profile} {P : Word}
  {T : Table} {y : @Round p.params → X} {f : JointKey} {t : SpongeKeys X Z}
  {j : @Journal p.params} {d : Multiset (@Security.ForsPrice.View p.params)}

/-- **The `k` read of every digest call crosses into the ledger event with mass at most `2^-240`**
of the weight, at actual grade `Tg ≤ 2^72`. -/
theorem crossK_bad (hπ : PermGood π 18) (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    (s : X × Z) {Tg : ℕ} (hTg : Tg ≤ 2 ^ 72) :
    letI := p.params
    CrossK (A := A) m₀ π p (material p P T) y f s Tg (2 ^ 240 : ℝ≥0∞)⁻¹
      (bad (M := M) π p P T y f t j d) := by
  let _ := p.params
  intro σ hf hE hg
  refine (tsum_diag_qK_le m₀ _ s.1
    {u | Fresh false s.1 u ∧ u ∉ bad (M := M) π p P T y f t j d ∧
      GraphRuntime.Staged.Pruning.grade π (material p P T) y f u ≤ Tg} capK
    (fun u hu ↦ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right capK_frac zero_le)
  · have hx : u.1.2.1 s.1 = none := by
      have h := hu.1
      simp only [Fresh, Bool.false_eq_true, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK_le hπ hu.2.1 hx
      (SkeletonMixed.dbGrade_start_profile p (material p P T) y π f t.2.1 t.2.2 t.1)
      ((Room.live_le_grade p (material p P T) π y f u).trans (hu.2.2.trans hTg))
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

/-- **The `k'` read of every digest call crosses into the ledger event with mass at most
`2^-240`** of the weight, on guards inside the fresh `k'` cell, at actual grade `Tg ≤ 2^72`. -/
theorem crossK'_bad (hπ : PermGood π 18) (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    (G₁ : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Set (Live.State X Z (@Joint.Coord p.params) M))
    (hG : ∀ s r₁, G₁ s r₁ ⊆ {u | Fresh true (wv π s r₁).1 u}) (s : X × Z) {Tg : ℕ}
    (hTg : Tg ≤ 2 ^ 72) :
    letI := p.params
    CrossK' (A := A) m₀ π p (material p P T) y f G₁ s Tg (2 ^ 240 : ℝ≥0∞)⁻¹
      (bad (M := M) π p P T y f t j d) := by
  let _ := p.params
  intro r₁ σ hf hE hg
  refine (tsum_diag_qK'_le m₀ _ (wv π s r₁).1
    {u | u ∈ G₁ s r₁ ∧ u ∉ bad (M := M) π p P T y f t j d ∧
      GraphRuntime.Staged.Pruning.grade π (material p P T) y f u ≤ Tg} capK'
    (fun u hu ↦ hG s r₁ hu.1) (fun u hu ↦ hu.2.1) (fun u hu ↦ ?_) ?_).trans
    (mul_le_mul_of_nonneg_right capK'_frac zero_le)
  · have hx : u.1.2.2 (wv π s r₁).1 = none := by
      have h := hG s r₁ hu.1
      simp only [Set.mem_ofPred_eq, Fresh, ↓reduceIte] at h
      exact h.1
    exact card_filter_updK'_le hπ hu.2.1 hx
      (SkeletonMixed.dbGrade_start_profile p (material p P T) y π f t.2.1 t.2.2 t.1)
      ((Room.live_le_grade p (material p P T) π y f u).trans (hu.2.2.trans hTg))
  · intro a b hab
    exact ⟨⟨(hf a b hab).1, (hE a b hab).1, (hg a b hab).1⟩,
      ⟨(hf a b hab).2, (hE a b hab).2, (hg a b hab).2⟩⟩

/-- `crossK_bad` in a prepared world. -/
theorem crossK_bad_prepared (hp : Prepared π p P T y f t)
    (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg} (s : X × Z) {Tg : ℕ}
    (hTg : Tg ≤ 2 ^ 72) :
    letI := p.params
    CrossK (A := A) m₀ π p (material p P T) y f s Tg (2 ^ 240 : ℝ≥0∞)⁻¹
      (bad (M := M) π p P T y f t j d) :=
  crossK_bad hp.perm m₀ s hTg

/-- `crossK'_bad` in a prepared world. -/
theorem crossK'_bad_prepared (hp : Prepared π p P T y f t)
    (m₀ : Finset (@Joint.Coord p.params) × M) {A : QReg}
    (G₁ : X × Z → Option Z × (Finset (@Joint.Coord p.params) × M) →
      Set (Live.State X Z (@Joint.Coord p.params) M))
    (hG : ∀ s r₁, G₁ s r₁ ⊆ {u | Fresh true (wv π s r₁).1 u}) (s : X × Z) {Tg : ℕ}
    (hTg : Tg ≤ 2 ^ 72) :
    letI := p.params
    CrossK' (A := A) m₀ π p (material p P T) y f G₁ s Tg (2 ^ 240 : ℝ≥0∞)⁻¹
      (bad (M := M) π p P T y f t j d) :=
  crossK'_bad hp.perm m₀ G₁ hG s hTg

end leanSphincs.QuantumGame.Qrpm.Book

end
