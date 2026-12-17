module

public import Proof.Qrpm.Assembly.LiveRows
public import Proof.Qrpm.Assembly.EventFresh

@[expose] public section

/-!
# Room for the backward induction: the actual grade on static and live projections

The actual grade of `runtimeR` is `Pruning.grade π mat y f` (`FullPrior.fullGrade` at the three
structural address sets of the path). It bounds the database grades the QRPM event and the live
projections read:

* `dbGrade_live_le`, `live_le_grade`: the live triple, `dbGrade s.1 ≤ grade s`.
* `dbGrade_static_le`, `static_le_grade`: the hardwired triple, `dbGrade s.2.1 ≤ grade s + 2^76`
  (each structural set has at most `2^76` rounds, `round_count`); `size_static_le_grade`: all
  three hardwired databases together, `≤ grade s + 3 · 2^76`; `sum_le_grade`: both triples,
  `dbGrade s.1 + dbGrade s.2.1 ≤ grade s + 2^76`.
* `room_of_grade`: grade at most `G` with `G + 2^76 ≤ 2^79` puts each triple below `2^79` and both
  below `2^80`.
* `supported_live`, `supported_static` (and the actual `supported_live_grade`,
  `supported_static_grade`): the same on the support of an operator on any register.
* Laws of the actual grade: `init_grade` (grade `0` at entry), `growth_grade` (the port charge
  `cost`: `1` per sponge or read call, `0` per record port), `growth_grade_one` (every port at most
  one), `query_grade` (any register `A`, any port, support `t` gives `t + 1` on every branch),
  `direct_cost` (a compiled sponge call costs exactly `1`).
* Budgets: `request_budget` (the six direct calls per query and the signing reads, as in
  `pruned_at_bound`), `budget_room` (with `q ≤ 2^65` and `2^52` rows of static key projection,
  `≤ 2^72`), `budget_static` (then the hardwired triple is below `2^77`).
* `qrpmRate_le_wide`: the QRPM fresh rate at up to `2^80` entries,
  `≤ 2^-160 + price d + 2 · 2^-265`, from `qrpmRate_le_cube`; `qrpmRate_le_room`: at `2^79`
  hardwired cells and `2^79` database entries.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  FullPrior

/-! ## Projections of the full grade -/

section generic

variable {X₀ Z₀ N : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Z₀] [DecidableEq Z₀]
  (Hh : Finset Z₀) (Hk Hk' : Finset X₀)

/-- A database has at most its cells off `H` plus `#H` cells. -/
theorem size_le_dbGrade_add {A Y : Type} [Fintype A] [DecidableEq A] (H : Finset A)
    (D : Database A Y) : D.size ≤ Stopped.Grades.dbGrade H D + #H := by
  rw [← Stopped.Grades.card_supp]
  exact card_le_card_sdiff_add_card

/-- The largest database of a triple is at most all of its cells. -/
theorem dbGrade_le_regGrade (D : DbReg X₀ Z₀) : dbGrade D ≤ regGrade D := by
  have h₁ := dbGrade_empty_eq D.1
  have h₂ := dbGrade_empty_eq D.2.1
  have h₃ := dbGrade_empty_eq D.2.2
  simp only [dbGrade, regGrade, max_le_iff]
  exact ⟨by omega, by omega, by omega⟩

/-- The largest hardwired database is at most the hardwired grade plus the largest excluded set. -/
theorem dbGrade_hw_le (W : Hw X₀ Z₀) {n : ℕ} (hh : #Hh ≤ n) (hk : #Hk ≤ n) (hk' : #Hk' ≤ n) :
    dbGrade W ≤ hwGrade Hh Hk Hk' W + n := by
  have h₁ := size_le_dbGrade_add Hh W.1
  have h₂ := size_le_dbGrade_add Hk W.2.1
  have h₃ := size_le_dbGrade_add Hk' W.2.2
  simp only [dbGrade, hwGrade, max_le_iff]
  exact ⟨by omega, by omega, by omega⟩

/-- All hardwired cells: the hardwired grade plus the three excluded sets. -/
theorem size_hw_le (W : Hw X₀ Z₀) :
    W.1.size + W.2.1.size + W.2.2.size ≤ hwGrade Hh Hk Hk' W + (#Hh + #Hk + #Hk') := by
  have h₁ := size_le_dbGrade_add Hh W.1
  have h₂ := size_le_dbGrade_add Hk W.2.1
  have h₃ := size_le_dbGrade_add Hk' W.2.2
  unfold hwGrade
  omega

theorem dbGrade_live_le (s : HwReg X₀ Z₀ N) : dbGrade s.1 ≤ fullGrade Hh Hk Hk' s :=
  (dbGrade_le_regGrade s.1).trans (Nat.le_add_right _ _)

theorem dbGrade_static_le (s : HwReg X₀ Z₀ N) {n : ℕ} (hh : #Hh ≤ n) (hk : #Hk ≤ n)
    (hk' : #Hk' ≤ n) : dbGrade s.2.1 ≤ fullGrade Hh Hk Hk' s + n :=
  (dbGrade_hw_le Hh Hk Hk' s.2.1 hh hk hk').trans
    (Nat.add_le_add_right (Nat.le_add_left _ _) _)

theorem size_static_le (s : HwReg X₀ Z₀ N) :
    s.2.1.1.size + s.2.1.2.1.size + s.2.1.2.2.size ≤
      fullGrade Hh Hk Hk' s + (#Hh + #Hk + #Hk') :=
  (size_hw_le Hh Hk Hk' s.2.1).trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

theorem dbGrade_sum_le (s : HwReg X₀ Z₀ N) {n : ℕ} (hh : #Hh ≤ n) (hk : #Hk ≤ n)
    (hk' : #Hk' ≤ n) : dbGrade s.1 + dbGrade s.2.1 ≤ fullGrade Hh Hk Hk' s + n := by
  have h₁ := dbGrade_le_regGrade s.1
  have h₂ := dbGrade_hw_le Hh Hk Hk' s.2.1 hh hk hk'
  unfold fullGrade
  omega

variable {A : Type} {σ : Matrix (A × HwReg X₀ Z₀ N) (A × HwReg X₀ Z₀ N) ℂ} {t : ℕ}

/-- The live triple on the support. -/
theorem supported_live
    (h : QuerySupportedOn (fun a ↦ fullGrade Hh Hk Hk' a.2) (Set.Iic t) σ) :
    QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic t) σ :=
  h.imp fun a ha ↦ (dbGrade_live_le Hh Hk Hk' a.2).trans ha

/-- The hardwired triple on the support, up to the largest excluded set. -/
theorem supported_static {n : ℕ} (hh : #Hh ≤ n) (hk : #Hk ≤ n) (hk' : #Hk' ≤ n)
    (h : QuerySupportedOn (fun a ↦ fullGrade Hh Hk Hk' a.2) (Set.Iic t) σ) :
    QuerySupportedOn (fun a ↦ dbGrade a.2.2.1) (Set.Iic (t + n)) σ :=
  h.imp fun a ha ↦ (dbGrade_static_le Hh Hk Hk' a.2 hh hk hk').trans (Nat.add_le_add_right ha n)

/-- The diagonal form of a support bound. -/
theorem diag_of_supported {B Λ : Type} {q : B → Λ} {S : Set Λ} {τ : Matrix B B ℂ}
    (h : QuerySupportedOn q S τ) : ∀ a, τ a a ≠ 0 → q a ∈ S :=
  fun a ha ↦ (h a a ha).1

/-! ## Growth of the full grade -/

variable {S M : Type} [DecidableEq S]

theorem progCost_le_one (c : HwProg X₀ Z₀) : progCost Hh Hk Hk' c ≤ 1 := by
  cases c <;> exact Qrom.Assembly.PriorGrade.cellCost_le_one _ _

/-- Every port of `runtimeR` costs at most one. -/
theorem fullCost_le_one (c : (recHwSpec X₀ Z₀ S M).Port) : fullCost Hh Hk Hk' c ≤ 1 := by
  rcases c with (_ | c) | _
  · exact le_rfl
  · exact progCost_le_one Hh Hk Hk' c
  · exact Nat.zero_le _

/-- A compiled sponge call costs one. -/
theorem fullCost_sponge (i : SpongePort) :
    fullCost Hh Hk Hk' (S := S) (M := M) (.inl (.inl (.inl i))) = 1 := rfl

/-- A read call costs one. -/
theorem fullCost_read (c : HwRead X₀ Z₀ (Finset S × M)) :
    fullCost Hh Hk Hk' (S := S) (M := M) (.inl (.inl (.inr c))) = 1 := rfl

/-- A growth law survives a pointwise larger charge. -/
theorem growth_mono {T : QuantumOracleSpec.{0, 0}} {R : QuantumRuntime T} {g : R.D → ℕ}
    {c c' : T.Port → ℕ} (h : Stopped.Prior.Growth R g c) (hc : ∀ i, c i ≤ c' i) :
    Stopped.Prior.Growth R g c' :=
  fun i r t σ hs ↦ (h i r t σ hs).mono (Set.Iic_subset_Iic.mpr (Nat.add_le_add_left (hc i) t))

variable [Fintype S] [Fintype M] [DecidableEq M] [AddCommGroup X₀] [AddCommGroup Z₀] [Nonempty X₀]
  [Nonempty Z₀]

/-- **Every port raises the full grade by at most one.** -/
theorem growth_one (m₀ : Finset S × M) :
    Stopped.Prior.Growth (runtimeR (X := X₀) (Z := Z₀) m₀) (fullGrade Hh Hk Hk') (fun _ ↦ 1) :=
  growth_mono (growth Hh Hk Hk' m₀) (fullCost_le_one Hh Hk Hk')

/-- **One query on any register**: support `t` gives `t + 1` on every branch. -/
theorem query_one (m₀ : Finset S × M) {B : QReg} (i : (recHwSpec X₀ Z₀ S M).Port) (E : QReg)
    (ℓ : B ≃ (recHwSpec X₀ Z₀ S M).In i × E) (r : (recHwSpec X₀ Z₀ S M).Result i)
    {ρ : Matrix (B × HwReg X₀ Z₀ (Finset S × M)) (B × HwReg X₀ Z₀ (Finset S × M)) ℂ}
    (hs : QuerySupportedOn (fun a ↦ fullGrade Hh Hk Hk' a.2) (Set.Iic t) ρ) :
    QuerySupportedOn (fun a ↦ fullGrade Hh Hk Hk' a.2) (Set.Iic (t + 1))
      (((runtimeR m₀).queryStep i E ℓ).branch r ρ) :=
  (growth_one Hh Hk Hk' m₀).query i E ℓ r hs

end generic

/-! ## The actual grade -/

section actual

open Spec Private Stopped StaticWave QuantumBridge Paths Core Load GraphLabels
  GraphRuntime.Staged.Pruning

variable (p : Profile) (mat : @Mat p.params) (π : Equiv.Perm (X × Z))
  (y : @Paths.Round p.params → X) (f : JointKey)

theorem card_hwH_le : letI := p.params; #(hwH mat π (keys f).1 (keys f).2 y) ≤ 2^76 := by
  let _ := p.params
  exact card_image_le.trans (card_univ.trans_le (round_count p))

theorem card_hwK_le : letI := p.params; #(hwK mat y) ≤ 2^76 := by
  let _ := p.params
  exact card_image_le.trans (card_univ.trans_le (round_count p))

theorem card_hwK'_le : letI := p.params; #(hwK' mat π (keys f).1 (keys f).2 y) ≤ 2^76 := by
  let _ := p.params
  exact card_image_le.trans (card_univ.trans_le (round_count p))

variable {N : Type}

/-- **The live triple**: `dbGrade s.1 ≤ grade s`. -/
theorem live_le_grade (s : HwReg X Z N) :
    letI := p.params; dbGrade s.1 ≤ grade π mat y f s := by
  exact dbGrade_live_le _ _ _ s

/-- **The hardwired triple**: `dbGrade s.2.1 ≤ grade s + 2^76`. -/
theorem static_le_grade (s : HwReg X Z N) :
    letI := p.params; dbGrade s.2.1 ≤ grade π mat y f s + 2^76 := by
  exact dbGrade_static_le _ _ _ s (card_hwH_le p mat π y f) (card_hwK_le p mat y)
    (card_hwK'_le p mat π y f)

/-- **All hardwired cells**: at most `grade s + 3 · 2^76`. -/
theorem size_static_le_grade (s : HwReg X Z N) :
    letI := p.params;
    s.2.1.1.size + s.2.1.2.1.size + s.2.1.2.2.size ≤ grade π mat y f s + 3 * 2^76 := by
  refine (size_static_le _ _ _ s).trans (Nat.add_le_add_left ?_ _)
  have h₁ := card_hwH_le p mat π y f
  have h₂ := card_hwK_le p mat y
  have h₃ := card_hwK'_le p mat π y f
  omega

/-- **Both triples**: `dbGrade s.1 + dbGrade s.2.1 ≤ grade s + 2^76`. -/
theorem sum_le_grade (s : HwReg X Z N) :
    letI := p.params; dbGrade s.1 + dbGrade s.2.1 ≤ grade π mat y f s + 2^76 := by
  exact dbGrade_sum_le _ _ _ s (card_hwH_le p mat π y f) (card_hwK_le p mat y)
    (card_hwK'_le p mat π y f)

/-- **The room of a grade bound**: at grade at most `G` with `G + 2^76 ≤ 2^79`, each triple has at
most `2^79` cells per database and both together at most `2^80`. -/
theorem room_of_grade (s : HwReg X Z N) {G : ℕ} (hG : G + 2^76 ≤ 2^79)
    (hs : letI := p.params; grade π mat y f s ≤ G) :
    dbGrade s.1 ≤ 2^79 ∧ dbGrade s.2.1 ≤ 2^79 ∧ dbGrade s.1 + dbGrade s.2.1 ≤ 2^80 := by
  have h₁ := live_le_grade p mat π y f s
  have h₂ := static_le_grade p mat π y f s
  have h₃ := sum_le_grade p mat π y f s
  refine ⟨by omega, by omega, by omega⟩

variable {A : Type} {σ : Matrix (A × HwReg X Z N) (A × HwReg X Z N) ℂ} {t : ℕ}

theorem supported_live_grade
    (h : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic t) σ :=
  h.imp fun a ha ↦ (live_le_grade p mat π y f a.2).trans ha

theorem supported_static_grade
    (h : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) σ) :
    QuerySupportedOn (fun a ↦ dbGrade a.2.2.1) (Set.Iic (t + 2^76)) σ :=
  h.imp fun a ha ↦ (static_le_grade p mat π y f a.2).trans (Nat.add_le_add_right ha _)

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-- **Entry**: the initial register has actual grade `0`, next to any workspace. -/
theorem init_grade (m₀ : Finset S × M) {B : Type} [Fintype B] [DecidableEq B]
    (τ : Matrix B B ℂ) :
    letI := p.params;
    QuerySupportedOn (fun a : B × HwReg X Z (Finset S × M) ↦ grade π mat y f a.2) (Set.Iic 0)
      (Matrix.kronecker τ (runtimeR (X := X) (Z := Z) m₀).init.matrix) := by
  exact supportedOn_init _ _ _ m₀ τ

/-- **The actual grade grows by the port charge** (`cost`: one per sponge or read call, the cell
charge per program call, nothing per record port). -/
theorem growth_grade (m₀ : Finset S × M) :
    letI := p.params;
    Stopped.Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (grade π mat y f)
      (fullCost (hwH mat π (keys f).1 (keys f).2 y) (hwK mat y)
        (hwK' mat π (keys f).1 (keys f).2 y)) := by
  exact growth _ _ _ m₀

/-- **Every port raises the actual grade by at most one.** -/
theorem growth_grade_one (m₀ : Finset S × M) :
    letI := p.params;
    Stopped.Prior.Growth (runtimeR (X := X) (Z := Z) m₀) (grade π mat y f) (fun _ ↦ 1) := by
  exact growth_one _ _ _ m₀

/-- **Direct**: a compiled sponge call of the actual charge costs exactly one. -/
theorem direct_cost (M : Type) (i : SpongePort) :
    letI := p.params; GraphRuntime.Staged.Pruning.cost π mat y f M (.inl (.inl (.inl i))) = 1 :=
  rfl

/-- **One internal query on any register `A`**: support `t` of the actual grade gives `t + 1` on
every branch, for every port (in particular the reads `readK`, `readK'` of the live projections). -/
theorem query_grade (m₀ : Finset S × M) {B : QReg} (i : (recHwSpec X Z S M).Port) (E : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E) (r : (recHwSpec X Z S M).Result i)
    {ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ}
    (hs : letI := p.params; QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic t) ρ) :
    letI := p.params;
    QuerySupportedOn (fun a ↦ grade π mat y f a.2) (Set.Iic (t + 1))
      (((runtimeR m₀).queryStep i E ℓ).branch r ρ) := by
  exact (growth_grade_one p mat π y f m₀).query i E ℓ r hs

/-! ## Budgets -/

/-- The budget of an actual run: `6` direct calls per query and the signing reads of `p.limit`
requests, as in `pruned_at_bound`. -/
theorem request_budget (q : ℕ) :
    letI := p.params;
    0 + 1 * (6 * q) + (3 * (limit p + numLayers * 2^19)) * p.limit ≤ 6 * q + GraphCost.graphReads p := by
  rw [Nat.zero_add, one_mul, GraphCost.graphReads, Nat.mul_assoc 3 _ p.limit,
    Nat.mul_comm _ p.limit]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.le_add_right _ 920)) _

/-- **Room**: `q ≤ 2^65` queries, the graph reads and `2^52` rows of static key projection stay
below `2^72`. -/
theorem budget_room {q : ℕ} (hq : q ≤ 2^65) : 6 * q + GraphCost.graphReads p + 2^52 ≤ 2^72 := by
  have := GraphCost.graphReads_add_le p
  omega

/-- At grade at most `2^72` the hardwired triple stays below `2^77` and the live one below
`2^72`. -/
theorem budget_static (s : HwReg X Z N) (hs : letI := p.params; grade π mat y f s ≤ 2^72) :
    dbGrade s.1 ≤ 2^72 ∧ dbGrade s.2.1 ≤ 2^77 := by
  have h₁ := live_le_grade p mat π y f s
  have h₂ := static_le_grade p mat π y f s
  exact ⟨by omega, by omega⟩

end actual

/-! ## The QRPM fresh rate at up to `2^80` entries -/

section rate

open Event

/-- At most `2^80` entries the capacity rate `54 (T + 1)³ / 2^512` is below `2^-265`. -/
theorem cube_div_le_wide {T : ℕ} (hT : T ≤ 2 ^ 80) :
    ((3 * 18 * (T + 1) ^ 3 : ℕ) : ℝ≥0∞) / 2 ^ 512 ≤ (2 ^ 265 : ℝ≥0∞)⁻¹ := by
  have cap : 3 * 18 * (T + 1) ^ 3 * 2 ^ 265 ≤ 2 ^ 512 * 1 := by
    calc 3 * 18 * (T + 1) ^ 3 * 2 ^ 265
        ≤ 3 * 18 * (2 ^ 80 + 1) ^ 3 * 2 ^ 265 := by gcongr
      _ ≤ 2 ^ 247 * 2 ^ 265 := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ 512 * 1 := by rw [mul_one, ← pow_add]
  have h := natCast_div_le_natCast_div (n := 3 * 18 * (T + 1) ^ 3) (m := 2 ^ 512) (p := 1)
    (q := 2 ^ 265) (by positivity) cap
  have e1 : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 512 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 265 : ℕ) : ℝ≥0∞) = 2 ^ 265 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rwa [e1, e2, Nat.cast_one, one_div] at h

variable [Params]

/-- **The fresh rate at up to `2^80` entries**: `qrpmRate T d ≤ 2^-160 + price d + 2 · 2^-265`. -/
theorem qrpmRate_le_wide {T : ℕ} (hT : T ≤ 2 ^ 80) (d : Multiset Security.ForsPrice.View) :
    qrpmRate T d ≤ (2 ^ 160 : ℝ≥0∞)⁻¹ + Security.ForsPrice.price d + 2 * (2 ^ 265 : ℝ≥0∞)⁻¹ :=
  (qrpmRate_le_cube T d).trans (by gcongr; exact cube_div_le_wide hT)

/-- **The fresh rate of the room**: at most `2^79` hardwired cells and `2^79` database entries. -/
theorem qrpmRate_le_room {Nh T : ℕ} (hN : Nh ≤ 2 ^ 79) (hT : T ≤ 2 ^ 79)
    (d : Multiset Security.ForsPrice.View) :
    qrpmRate (Nh + T) d ≤
      (2 ^ 160 : ℝ≥0∞)⁻¹ + Security.ForsPrice.price d + 2 * (2 ^ 265 : ℝ≥0∞)⁻¹ :=
  qrpmRate_le_wide (by omega) d

end rate

end leanSphincs.QuantumGame.Qrpm.Room

end
